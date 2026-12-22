From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceElaboration AlgebraicKernel.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.

Inductive TyShape := UnivShape | PiShape.
Definition tyshape (k : TyShape) (t : tm) : Prop :=
  match k,t with
  | UnivShape, Node [] (StageCoord Universe _) => True
  | PiShape, Node (c::_) _ => shape c = Positive Trm Pi
  | _,_ => False
  end.

Lemma step_shape k x y : K.Step x y -> tyshape k x -> tyshape k y.
Proof.
  intros H; destruct H as [hd|sh xs ys m m' out Ha Hs Hp Hm Hr].
  - auto.
  - destruct m as [cs hd]; destruct k; cbn [tyshape prepend]; [contradiction|].
    intro E; cbn [shape] in E; subst sh.
    destruct Hr as [->|[[He _]|[a [p [p' [b' [He _]]]]]]].
    + destruct m'; reflexivity.
    + discriminate.
    + discriminate.
Qed.
Lemma steps_shape k x y : K.Steps x y -> tyshape k x -> tyshape k y.
Proof. induction 1; auto; eauto using step_shape. Qed.
Lemma steps_trans x y z : K.Steps x y -> K.Steps y z -> K.Steps x z.
Proof. induction 1; auto; eauto using K.steps_next. Qed.
Lemma shape_exclusive x : tyshape UnivShape x -> tyshape PiShape x -> False.
Proof. destruct x as [[|c cs] hd]; simpl; tauto. Qed.
Definition reaches_shape (k : TyShape) (x : tm) : Prop :=
  exists y, K.Steps x y /\ tyshape k y.

Definition KernelConfluence :=
  forall t u v, K.Steps t u -> K.Steps t v -> structuralb t = true ->
  exists w, K.Steps u w /\ K.Steps v w /\ structuralb w = true.
Section Canonical.
Variable confluent : KernelConfluence.

Lemma reaches_conv k x y :
  structuralb x = true -> reaches_shape k x -> K.Conv x y -> reaches_shape k y.
Proof.
  intros Hs [v [Hx Hv]] [_ [_ [u [_ [Hxu Hyu]]]]].
  destruct (confluent x v u Hx Hxu Hs) as [w [Hvw [Huw _]]].
  exists w; split; eauto using steps_trans, steps_shape.
Qed.
Lemma reaches_exclusive x :
  structuralb x = true -> reaches_shape UnivShape x -> reaches_shape PiShape x -> False.
Proof.
  intros Hs [u [Hxu Hu]] [v [Hxv Hv]].
  destruct (confluent x u v Hxu Hxv Hs) as [w [Huw [Hvw _]]].
  apply (shape_exclusive w); eauto using steps_shape.
Qed.
Lemma reaches_cumul n k A B :
  reaches_shape k (elaborate A) -> S.Cumul n A B ->
  reaches_shape k (elaborate B).
Proof.
  intros H [Hc|[i [j [Hc [Hij Hd]]]]].
  - eapply reaches_conv; eauto using elaborate_structural, elaborate_conversion.
  - destruct k.
    + eapply reaches_conv with (x := elaborate (S.TypeAt j)); eauto using elaborate_structural, elaborate_conversion.
      exists (elaborate (S.TypeAt j)); split; [constructor|exact I].
    + exfalso.
      eapply reaches_exclusive with (x := elaborate (S.TypeAt i)).
      * apply elaborate_structural.
      * exists (elaborate (S.TypeAt i)); split; [constructor|exact I].
      * eapply reaches_conv; eauto using elaborate_structural, elaborate_conversion.
Qed.

Lemma intro_type_shape G M T (H : S.HasType G M T) :
  match M with
  | S.TypeAt _ | S.Pi _ _ => reaches_shape UnivShape (elaborate T)
  | S.Lam _ _ => reaches_shape PiShape (elaborate T)
  | _ => True
  end.
Proof.
  induction H; cbn -[elaborate reaches_shape]; try exact I.
  - exists (elaborate (S.TypeAt j)); split; [constructor|exact I].
  - exists (elaborate (S.Pi A B)); split; [constructor|].
    simpl elaborate; destruct (elaborate B); reflexivity.
  - exists (elaborate (S.TypeAt (Nat.max i j))); split; [constructor|exact I].
  - destruct M; cbn -[elaborate reaches_shape] in *; try exact I; eapply reaches_cumul; eauto.
Qed.

Inductive Normal : S.Expr -> Prop :=
| nf_var i : Normal (S.Var i)
| nf_type i : Normal (S.TypeAt i)
| nf_lam A M : Normal A -> Normal M -> Normal (S.Lam A M)
| nf_pi A B : Normal A -> Normal B -> Normal (S.Pi A B)
| nf_app F P : Normal F -> Normal P -> (forall A M, F <> S.Lam A M) -> Normal (S.App F P).

Definition Canonical (M : S.Expr) : Prop :=
  match M with S.TypeAt _ | S.Lam _ _ | S.Pi _ _ => True | _ => False end.

Lemma reaches_intro_pi A B : reaches_shape PiShape (elaborate (S.Pi A B)).
Proof. exists (elaborate (S.Pi A B)); split; [constructor|].
  simpl elaborate; destruct (elaborate B); reflexivity.
Qed.
Lemma reaches_intro_univ i : reaches_shape UnivShape (elaborate (S.TypeAt i)).
Proof. exists (elaborate (S.TypeAt i)); split; [constructor|exact I]. Qed.

Lemma normal_app_inv F P : Normal (S.App F P) -> Normal F /\ Normal P /\ (forall A M, F <> S.Lam A M).
Proof. inversion 1; auto. Qed.

Theorem closed_normal_intro G M T (H : S.HasType G M T) :
  G = [] -> Normal M -> Canonical M.
Proof.
  induction H; intros HG HN; subst G; cbn [Canonical]; try exact I.
  - discriminate.
  - destruct (normal_app_inv _ _ HN) as [HF [HP Hnot]].
    specialize (IHHasType1 eq_refl HF).
    pose proof (intro_type_shape _ _ _ H) as HS.
    destruct F; cbn [Canonical] in IHHasType1; try contradiction.
    + eapply reaches_exclusive; [apply elaborate_structural|exact HS|apply reaches_intro_pi].
    + eapply Hnot; reflexivity.
    + eapply reaches_exclusive; [apply elaborate_structural|exact HS|apply reaches_intro_pi].
  - eapply IHHasType1; auto.
Qed.

Theorem closed_normal_universe M i :
  S.HasType [] M (S.TypeAt i) -> Normal M ->
  (exists k, M = S.TypeAt k) \/ (exists A B, M = S.Pi A B).
Proof.
  intros H HN. pose proof (closed_normal_intro _ _ _ H eq_refl HN) as HC.
  pose proof (intro_type_shape _ _ _ H) as HS.
  destruct M; cbn [Canonical] in HC; try contradiction; eauto.
  exfalso; eapply reaches_exclusive; [apply elaborate_structural|apply reaches_intro_univ|exact HS].
Qed.

Theorem closed_normal_function M A B :
  S.HasType [] M (S.Pi A B) -> Normal M ->
  exists D P, M = S.Lam D P.
Proof.
  intros H HN. pose proof (closed_normal_intro _ _ _ H eq_refl HN) as HC.
  pose proof (intro_type_shape _ _ _ H) as HS.
  destruct M; cbn [Canonical] in HC; try contradiction; eauto.
  all: exfalso; eapply reaches_exclusive; [apply elaborate_structural|exact HS|apply reaches_intro_pi].
Qed.
Inductive HeadStep : S.Expr -> S.Expr -> Prop :=
| hs_beta A M P : HeadStep (S.App (S.Lam A M) P) (S.sub P 0 M)
| hs_fun F F' P : HeadStep F F' -> HeadStep (S.App F P) (S.App F' P).

Theorem closed_head_progress G M T (H : S.HasType G M T) :
  G = [] -> Canonical M \/ exists N, HeadStep M N.
Proof.
  induction H; intro HG; subst G; cbn [Canonical]; try solve [left; exact I].
  - discriminate.
  - specialize (IHHasType1 eq_refl).
    destruct IHHasType1 as [HF | [F' HF]].
    + pose proof (intro_type_shape _ _ _ H) as HS.
      destruct F; cbn [Canonical] in HF; try contradiction.
      * exfalso; eapply reaches_exclusive; [apply elaborate_structural|exact HS|apply reaches_intro_pi].
      * right; eexists; constructor.
      * exfalso; eapply reaches_exclusive; [apply elaborate_structural|exact HS|apply reaches_intro_pi].
    + right; eexists; eapply hs_fun; exact HF.
  - eauto.
Qed.
End Canonical.

Lemma lookup_lt G i A : S.lookup G i = Some A -> i < length G.
Proof. revert i A; induction G as [|B G IH]; intros [|i] A H; simpl in *; try discriminate; try lia.
  destruct (S.lookup G i) eqn:E; simpl in H; [|discriminate].
  eapply IH in E; lia.
Qed.

Lemma typed_scoped G M T : S.HasType G M T -> S.Scoped (length G) M.
Proof.
  induction 1; unfold S.Scoped in *; simpl.
  - apply Nat.ltb_lt; eauto using lookup_lt.
  - reflexivity.
  - apply andb_true_iff; auto.
  - apply andb_true_iff; auto.
  - apply andb_true_iff; auto.
  - auto.
Qed.

Lemma headstep_parallel n M N : HeadStep M N -> S.Scoped n M -> S.Parallel n M N.
Proof.
  induction 1; unfold S.Scoped in *; simpl.
  - intro H; apply andb_true_iff in H as [H HP]; apply andb_true_iff in H as [HA HM].
    eapply S.pr_beta; eauto using S.parallel_refl.
  - intro Hs; apply andb_true_iff in Hs as [HF HP].
    apply S.pr_app; eauto using S.parallel_refl.
Qed.

Theorem closed_typed_head_progress (C : KernelConfluence) M T :
  S.HasType [] M T -> Canonical M \/ exists N, HeadStep M N /\ S.Parallel 0 M N.
Proof.
  intro H; destruct (closed_head_progress C _ _ _ H eq_refl) as [HC|[N HN]]; [left; exact HC|].
  right; exists N; split; auto. eapply headstep_parallel; [exact HN|exact (typed_scoped _ _ _ H)].
Qed.

