(** * The numerical representation is used solely in the reference adapter. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Internal.TapeModel AlgebraicScope AlgebraicSyntax.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).
Module Encoding.
Module O := TapeModel.
Definition erase_D (x : D) : O.D := O.mkD (d_val x).
Definition read_D (x : O.D) : D := mkD (O.d_val x).
Lemma read_erase_D x : read_D (erase_D x) = x.
Proof. destruct x; reflexivity. Qed.
Lemma erase_read_D x : erase_D (read_D x) = x.
Proof. destruct x; reflexivity. Qed.
Definition stage_atom (s : StageExpr) : O.Coord :=
  match base s with
  | Ordinal n => O.c_ord n (offset s)
  | StageVar (FVar x) => O.c_fstg (erase_D x) (offset s)
  | StageVar (BVar i) => O.c_bstg i (offset s)
  end.
Definition erase_coord (c : Coord) : O.Coord :=
  match c with
  | StageCoord Atom s => stage_atom s
  | StageCoord Universe s => O.c_univ (stage_atom s)
  | TermCoord (FVar x) => O.c_ftm (erase_D x)
  | TermCoord (BVar i) => O.c_btm i
  end.
Definition read_stage (h : O.Coord) : StageExpr :=
  mkStage
    (match O.co_axis h with
     | 0 => Ordinal (Z.to_nat (O.co_index h))
     | 1 => StageVar (FVar (mkD (O.co_index h)))
     | _ => StageVar (BVar (Z.to_nat (O.co_index h)))
     end) (O.co_offset h).
Definition read_coord (h : O.Coord) : Coord :=
  match O.co_sort h with
  | 2 => TermCoord
      (if Nat.eqb (O.co_axis h) 3
       then FVar (mkD (O.co_index h)) else BVar (Z.to_nat (O.co_index h)))
  | 1 => StageCoord Universe (read_stage h)
  | _ => StageCoord Atom (read_stage h)
  end.

(** Auxiliary tags for the internal encoding, not part of the native scope API. *)
Definition limit_flag (s : Shape) : bool :=
  match s with Positive (Stg l) _ => l | _ => false end.
Definition signed_binder_delta (s : Shape) (a : Axis) : Z :=
  match s with
  | Seal _ => 0%Z
  | Positive b _ => Z.of_nat (bit (axis_eqb (binder_axis b) a))
  | Negative b => (- Z.of_nat (bit (axis_eqb b a)))%Z
  end.
Definition role_num (r : Role) : nat := match r with Lambda => 1 | Pi => 2 end.
Definition erase_header {T} (s : Shape) (xs : list T) : O.Cell T :=
  O.mkCell (role_num (role s))
    (bit (keep (shape_action s) (Free Stage)))
    (bit (keep (shape_action s) (Local Stage)))
    (bit (keep (shape_action s) (Free Term)))
    (bit (keep (shape_action s) (Local Term)))
    (signed_binder_delta s Stage) (signed_binder_delta s Term) (bit (limit_flag s)) xs.
Definition read_shape {T} (c : O.Cell T) : Shape :=
  if O.is_seal_b c then
    Seal (if Nat.eqb (O.c_k1 c) 0 then None
          else Some (Nat.eqb (O.c_k2 c) 1, Nat.eqb (O.c_k3 c) 1))
  else if O.is_neg_b c then
    Negative (if Z.eqb (O.c_ds c) (-1)%Z then Stage else Term)
  else
    Positive (if Z.eqb (O.c_ds c) 1%Z
              then Stg (Nat.eqb (O.c_lim c) 1) else Trm)
             (if Nat.eqb (O.c_role c) 2 then Pi else Lambda).

Fixpoint erase (t : tm) : O.tm :=
  let fix go_args (xs : list tm) : list O.tm :=
    match xs with [] => [] | x :: rest => erase x :: go_args rest end in
  let fix go_cells (cs : list (Cell tm)) : list (O.Cell O.tm) :=
    match cs with [] => [] | c :: rest =>
      erase_header (shape c) (go_args (args c)) :: go_cells rest end in
  match t with Node cs hd => O.Node (go_cells cs) (erase_coord hd) end.

(** Total structural reader; a public checked import below rejects malformed
    arithmetic values. The reader is not a bijection on invalid old syntax. *)
Fixpoint read (t : O.tm) : tm :=
  let fix go_args (xs : list O.tm) : list tm :=
    match xs with [] => [] | x :: rest => read x :: go_args rest end in
  let fix go_cells (cs : list (O.Cell O.tm)) : list (Cell tm) :=
    match cs with [] => [] | c :: rest =>
      mkCell (read_shape c) (go_args (O.c_args c)) :: go_cells rest end in
  match t with O.Node cs hd => Node (go_cells cs) (read_coord hd) end.

Lemma erase_prepend c t :
    erase (c |>> t) = (O.prepend_cell (erase_header (shape c) (map erase (args c))) (erase t)).
Proof.
  destruct t; reflexivity.
Qed.
Lemma read_prepend c t :
    read (O.prepend_cell c t) = (mkCell (read_shape c) (map read (O.c_args c)) |>> read t).
Proof.
  destruct t; reflexivity.
Qed.

End Encoding.
