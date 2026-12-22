(** * Algebraic syntax. The arithmetic tape is retained as a reference
    representation. No packed codes or independent header flags are stored. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import CoreSpec AlgebraicScope.
Import ListNotations.

Module Algebraic.
Module O := CoreSpec.

Inductive Ref := FVar (x : O.D) | BVar (i : nat).
Inductive StageBase := Ordinal (tier : nat) | StageVar (v : Ref).
Record StageExpr := mkStage { base : StageBase; offset : nat }.
Inductive StageUse := Atom | Universe.
Inductive Coord := StageCoord (u : StageUse) (s : StageExpr) | TermCoord (v : Ref).

Record Cell (T : Type) := mkCell { shape : Shape; args : list T }.
Arguments mkCell {T}.
Arguments shape {T}.
Arguments args {T}.
Unset Elimination Schemes.
Inductive tm : Type := Node (cells : list (Cell tm)) (head : Coord).
Set Elimination Schemes.

Definition with_args {T} (xs : list T) (c : Cell T) : Cell T :=
  mkCell (shape c) xs.
Definition prepend (c : Cell tm) (t : tm) : tm :=
  match t with Node cs hd => Node (c :: cs) hd end.
Infix "|>>" := prepend (at level 60, right associativity).
Definition same_header {T U} (c : Cell T) (d : Cell U) : Prop :=
  shape c = shape d.
Lemma with_args_header {T} (c : Cell T) xs : same_header c (with_args xs c).
Proof. reflexivity. Qed.

Definition stage_atom (s : StageExpr) : O.Coord :=
  match base s with
  | Ordinal n => O.c_ord n (offset s)
  | StageVar (FVar x) => O.c_fstg x (offset s)
  | StageVar (BVar i) => O.c_bstg i (offset s)
  end.
Definition erase_coord (c : Coord) : O.Coord :=
  match c with
  | StageCoord Atom s => stage_atom s
  | StageCoord Universe s => O.c_univ (stage_atom s)
  | TermCoord (FVar x) => O.c_ftm x
  | TermCoord (BVar i) => O.c_btm i
  end.
Definition read_stage (h : O.Coord) : StageExpr :=
  mkStage
    (match O.co_axis h with
     | 0 => Ordinal (Z.to_nat (O.co_index h))
     | 1 => StageVar (FVar (O.mkD (O.co_index h)))
     | _ => StageVar (BVar (Z.to_nat (O.co_index h)))
     end) (O.co_offset h).
Definition read_coord (h : O.Coord) : Coord :=
  match O.co_sort h with
  | 2 => TermCoord
      (if Nat.eqb (O.co_axis h) 3
       then FVar (O.mkD (O.co_index h)) else BVar (Z.to_nat (O.co_index h)))
  | 1 => StageCoord Universe (read_stage h)
  | _ => StageCoord Atom (read_stage h)
  end.

Definition role_num (r : Role) : nat := match r with Lambda => 1 | Pi => 2 end.
Definition erase_header {T} (s : Shape) (xs : list T) : O.Cell T :=
  O.mkCell (role_num (role s))
    (bit (keep (shape_action s) (Free Stage)))
    (bit (keep (shape_action s) (Local Stage)))
    (bit (keep (shape_action s) (Free Term)))
    (bit (keep (shape_action s) (Local Term)))
    (charge s Stage) (charge s Term) (bit (limit_flag s)) xs.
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

Section TapeInduction.
  Variable P : tm -> Prop.
  Hypothesis Hleaf : forall hd, P (Node [] hd).
  Hypothesis Hcons : forall c m, Forall P (args c) -> P m -> P (c |>> m).
  Fixpoint tape_ind (t : tm) : P t :=
    let fix go_args (xs : list tm) : Forall P xs :=
      match xs with [] => Forall_nil P
      | x :: rest => Forall_cons x (tape_ind x) (go_args rest) end in
    let fix go_cells (cs : list (Cell tm)) (hd : Coord) : P (Node cs hd) :=
      match cs with [] => Hleaf hd
      | c :: rest => Hcons c (Node rest hd) (go_args (args c)) (go_cells rest hd)
      end in
    match t with Node cs hd => go_cells cs hd end.
End TapeInduction.

Fixpoint structuralb (t : tm) : bool :=
  let fix go_args (xs : list tm) : bool :=
    match xs with [] => true | x :: rest => structuralb x && go_args rest end in
  let fix go_cells (cs : list (Cell tm)) : bool :=
    match cs with [] => true
    | c :: rest => arity_ok (shape c) (length (args c)) &&
                   go_args (args c) && go_cells rest
    end in
  match t with Node cs _ => go_cells cs end.
Lemma structuralb_prepend c t :
    structuralb (c |>> t) =
    (arity_ok (shape c) (length (args c)) && forallb structuralb (args c) && structuralb t).
Proof. destruct t; reflexivity. Qed.

Definition stage (s : StageExpr) : tm := Node [] (StageCoord Atom s).
Definition univ (s : StageExpr) : tm := Node [] (StageCoord Universe s).
Definition var (v : Ref) : tm := Node [] (TermCoord v).
Definition cell_stage r lim up lows : Cell tm :=
  mkCell (Positive (Stg lim) r) (map stage (up :: lows)).
Definition cell_term r A : Cell tm := mkCell (Positive Trm r) [A].
Definition cell_apply a P : Cell tm := mkCell (Negative a) [P].
Definition cell_seal m : Cell tm := mkCell (Seal m) [].

End Algebraic.
