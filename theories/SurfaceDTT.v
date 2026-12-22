(** * Conventional explicitly annotated dependent type theory.
    Independent source syntax: local variables are zero-based de Bruijn
    indices, Pi and Lam bind both their bodies (not the annotations),
    and Type n is a finite Russell universe. No tape is imported here. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.
Module Surface.
Inductive Expr :=
| Var (i : nat)
| TypeAt (n : nat)
| Lam (A M : Expr)
| Pi (A B : Expr)
| App (F P : Expr).

Fixpoint lift (amount cutoff : nat) (t : Expr) : Expr :=
  match t with
  | Var i => Var (if Nat.leb cutoff i then i + amount else i)
  | TypeAt i => TypeAt i
  | Lam A M => Lam (lift amount cutoff A) (lift amount (S cutoff) M)
  | Pi A B => Pi (lift amount cutoff A) (lift amount (S cutoff) B)
  | App F P => App (lift amount cutoff F) (lift amount cutoff P)
  end.

Fixpoint sub (p : Expr) (cutoff : nat) (t : Expr) : Expr :=
  match t with
  | Var i =>
      if Nat.ltb i cutoff then Var i
      else if Nat.eqb i cutoff then lift cutoff 0 p
      else Var (i-1)
  | TypeAt i => TypeAt i
  | Lam A M => Lam (sub p cutoff A) (sub p (S cutoff) M)
  | Pi A B => Pi (sub p cutoff A) (sub p (S cutoff) B)
  | App F P => App (sub p cutoff F) (sub p cutoff P)
  end.

Fixpoint scopedb (n : nat) (t : Expr) : bool :=
  match t with
  | Var i => Nat.ltb i n
  | TypeAt _ => true
  | Lam A M | Pi A M => scopedb n A && scopedb (S n) M
  | App F P => scopedb n F && scopedb n P
  end.
Definition Scoped n t := scopedb n t = true.

(** Ordinary, non-chaining parallel beta reduction in a source context of
    depth n. A beta step contracts only an application whose original
    function is a lambda, even when the subterms develop in parallel. *)
Inductive Parallel : nat -> Expr -> Expr -> Prop :=
| pr_var n i : i < n -> Parallel n (Var i) (Var i)
| pr_type n i : Parallel n (TypeAt i) (TypeAt i)
| pr_lam n A A' M M' :
    Parallel n A A' -> Parallel (S n) M M' ->
    Parallel n (Lam A M) (Lam A' M')
| pr_pi n A A' B B' :
    Parallel n A A' -> Parallel (S n) B B' ->
    Parallel n (Pi A B) (Pi A' B')
| pr_app n F F' P P' :
    Parallel n F F' -> Parallel n P P' ->
    Parallel n (App F P) (App F' P')
| pr_beta n A A' M M' P P' :
    Parallel n A A' -> Parallel (S n) M M' -> Parallel n P P' ->
    Parallel n (App (Lam A M) P) (sub P' 0 M').

Lemma parallel_source n M N : Parallel n M N -> Scoped n M.
Proof.
  induction 1; unfold Scoped in *; simpl; try rewrite ?andb_true_iff in *; auto.
  now apply Nat.ltb_lt.
Qed.

Lemma parallel_refl n t : Scoped n t -> Parallel n t t.
Proof.
  revert n; induction t; intros n0 H; unfold Scoped in H; simpl in H.
  - apply pr_var, Nat.ltb_lt; exact H.
  - apply pr_type.
  - apply andb_true_iff in H as [HA HM]; constructor; auto.
  - apply andb_true_iff in H as [HA HM]; constructor; auto.
  - apply andb_true_iff in H as [HF HP]; constructor; auto.
Qed.

Inductive Steps (n : nat) : Expr -> Expr -> Prop :=
| steps_refl t : Steps n t t
| steps_step t u v : Parallel n t u -> Steps n u v -> Steps n t v.

Definition Conv n M N :=
  Scoped n M /\ Scoped n N /\
  exists w, Scoped n w /\ Steps n M w /\ Steps n N w.
Definition Cumul n A B :=
  Conv n A B \/
  exists i j, Conv n A (TypeAt i) /\ i <= j /\ Conv n (TypeAt j) B.

(** Context entries are newest first, each typed in the older suffix. *)
Definition Context := list Expr.
Fixpoint lookup (G : Context) (i : nat) : option Expr :=
  match G with
  | [] => None
  | A :: rest => option_map (lift 1 0)
      (match i with 0 => Some A | S j => lookup rest j end)
  end.

Lemma lift_same_cutoff t : forall a b k,
  lift a k (lift b k t) = lift (b+a) k t.
Proof.
  induction t; intros a b k; simpl; try solve [f_equal; eauto].
  destruct (Nat.leb k i) eqn:E.
  - assert (E' : Nat.leb k (i+b) = true) by (apply Nat.leb_le in E; apply Nat.leb_le; lia).
    simpl; rewrite E'; f_equal; lia.
  - simpl; now rewrite E.
Qed.
Theorem lookup_nth G i :
  lookup G i = option_map (lift (S i) 0) (nth_error G i).
Proof.
  revert i; induction G as [|A G IH]; intros [|i]; simpl; try reflexivity.
  rewrite IH; destruct (nth_error G i); simpl; [rewrite lift_same_cutoff; f_equal; f_equal; lia|reflexivity].
Qed.

Inductive WfCtx : Context -> Prop :=
| ctx_nil : WfCtx []
| ctx_cons G A i : HasType G A (TypeAt i) -> WfCtx (A :: G)
with HasType : Context -> Expr -> Expr -> Prop :=
| ty_var G i A : WfCtx G -> lookup G i = Some A -> HasType G (Var i) A
| ty_type G i j : WfCtx G -> i < j -> HasType G (TypeAt i) (TypeAt j)
| ty_lam G A M B i j :
    HasType G A (TypeAt i) ->
    HasType (A :: G) B (TypeAt j) ->
    HasType (A :: G) M B ->
    HasType G (Lam A M) (Pi A B)
| ty_pi G A B i j :
    HasType G A (TypeAt i) ->
    HasType (A :: G) B (TypeAt j) ->
    HasType G (Pi A B) (TypeAt (Nat.max i j))
| ty_app G F P A B :
    HasType G F (Pi A B) -> HasType G P A -> HasType G (App F P) (sub P 0 B)
| ty_cumul G M A B i :
    HasType G M A -> Cumul (length G) A B -> HasType G B (TypeAt i) ->
    HasType G M B.
Scheme wfctx_ind := Induction for WfCtx Sort Prop
  with ht_ind := Induction for HasType Sort Prop.
Combined Scheme typing_ind from wfctx_ind, ht_ind.

(** Typed eta is separate from the beta-only conversion used by typing,
    just as in the target calculus. A frame selects one congruence position. *)
Inductive BinderRole := LambdaRole | PiRole.
Definition bind_expr (r : BinderRole) (A M : Expr) : Expr :=
  match r with LambdaRole => Lam A M | PiRole => Pi A M end.
Inductive Frame :=
| BindBody (r : BinderRole) (A : Expr)
| BindDomain (r : BinderRole) (M : Expr)
| AppFun (P : Expr)
| AppArg (F : Expr).
Definition fill (f : Frame) (x : Expr) : Expr :=
  match f with
  | BindBody r A => bind_expr r A x
  | BindDomain r M => bind_expr r x M
  | AppFun P => App x P
  | AppArg F => App F x
  end.
Definition frame_context (f : Frame) (G : Context) : Context :=
  match f with BindBody _ A => A :: G | _ => G end.
Definition eta_expand (A M : Expr) : Expr := Lam A (App (lift 1 0 M) (Var 0)).
Inductive DefEq : Context -> Expr -> Expr -> Expr -> Prop :=
| eq_conv G M N T :
    HasType G M T -> HasType G N T -> Conv (length G) M N -> DefEq G M N T
| eq_trans G M N P T :
    DefEq G M N T -> DefEq G N P T -> DefEq G M P T
| eq_cumul G M N A B i :
    DefEq G M N A -> Cumul (length G) A B -> HasType G B (TypeAt i) -> DefEq G M N B
| eq_eta_dir G A M B (forward : bool) :
    HasType G M (Pi A B) ->
    DefEq G (if forward then eta_expand A M else M)
      (if forward then M else eta_expand A M) (Pi A B)
| eq_frame G f M N T U :
    HasType G (fill f M) T -> HasType G (fill f N) T ->
    DefEq (frame_context f G) M N U ->
    DefEq G (fill f M) (fill f N) T.

(** Let is ordinary annotated lambda/application sugar. *)
Definition let_in A P M := App (Lam A M) P.

End Surface.
