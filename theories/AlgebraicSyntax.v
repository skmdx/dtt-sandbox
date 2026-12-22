(** * Standalone algebraic syntax and affine coordinates. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicScope.
Import ListNotations.

Module Algebraic.
Record D := mkD { d_val : Z }.
Definition d0 : D := mkD 0%Z.
Definition d_shift (x : D) (k : Z) : D := mkD (d_val x + k)%Z.
Definition d_diff (y x : D) : Z := (d_val y - d_val x)%Z.
Definition d_lt (x y : D) : Prop := (0 < d_diff y x)%Z.
Definition d_le (x y : D) : Prop := (0 <= d_diff y x)%Z.
Definition d_eqb (x y : D) : bool := Z.eqb (d_diff x y) 0%Z.

Inductive Ref := FVar (x : D) | BVar (i : nat).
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

(** A cell algebra receives its original cell and continuation as well as
    their recursively computed results. Function-valued results allow it
    to choose the state in which a subtree is used, or to skip it. *)
Fixpoint tape_para {R : Type} (leaf : Coord -> R)
    (cell : Cell tm -> list R -> tm -> R -> R) (t : tm) : R :=
  let fix go_args (xs : list tm) : list R :=
    match xs with [] => [] | u::us => tape_para leaf cell u :: go_args us end in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : R :=
    match cs with
    | [] => leaf hd
    | c::rest => cell c (go_args (args c)) (Node rest hd) (go_cells rest hd)
    end in
  match t with Node cs hd => go_cells cs hd end.

Lemma tape_para_prepend {R} (leaf : Coord -> R)
    (cell : Cell tm -> list R -> tm -> R -> R) c m :
  tape_para leaf cell (c |>> m) =
  cell c (map (tape_para leaf cell) (args c)) m (tape_para leaf cell m).
Proof.
  destruct m; cbn [prepend tape_para].
  assert (E : (fix go_args (xs : list tm) : list R :=
      match xs with [] => [] | u::us => tape_para leaf cell u :: go_args us end)
      (args c) = map (tape_para leaf cell) (args c)).
  { induction (args c); cbn; congruence. }
  now rewrite E.
Qed.

Lemma forallb_map_para {A B} (f : B -> bool) (g : A -> B) xs :
  forallb f (map g xs)=forallb (fun x => f (g x)) xs.
Proof. induction xs; simpl; [reflexivity|now rewrite IHxs]. Qed.

Definition structuralb (t : tm) : bool :=
  tape_para (fun _ => true)
    (fun c rs _ r =>
      arity_ok (shape c) (length (args c)) && forallb (fun x => x) rs && r) t.
Lemma structuralb_prepend c t :
    structuralb (c |>> t) =
    (arity_ok (shape c) (length (args c)) && forallb structuralb (args c) && structuralb t).
Proof. unfold structuralb at 1; rewrite tape_para_prepend; cbn beta; now rewrite forallb_map_para. Qed.

Definition stage (s : StageExpr) : tm := Node [] (StageCoord Atom s).
Definition univ (s : StageExpr) : tm := Node [] (StageCoord Universe s).
Definition var (v : Ref) : tm := Node [] (TermCoord v).
Definition cell_stage r lim up lows : Cell tm :=
  mkCell (Positive (Stg lim) r) (map stage (up :: lows)).
Definition cell_term r A : Cell tm := mkCell (Positive Trm r) [A].
Definition cell_apply a P : Cell tm := mkCell (Negative a) [P].
Definition cell_seal m : Cell tm := mkCell (Seal m) [].

Record Layer (A : Type) := mkLayer {
  free_decls : list (D * A);
  next_free : D;
  local_decls : list A
}.
Arguments mkLayer {A}.
Arguments free_decls {A}.
Arguments next_free {A}.
Arguments local_decls {A}.
Record StageDecl := mkDecl {
  limiting : bool;
  upper : StageExpr;
  lowers : list StageExpr
}.
Record Context := mkContext {
  stages : Layer StageDecl;
  terms : Layer tm
}.

Inductive Domain := StageDomain (d : StageDecl) | TermDomain (A : tm).

End Algebraic.
