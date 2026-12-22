From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceReducibility.
Import ListNotations.
Module S := Surface.

Lemma lift_scoped k t : forall n cut,
  S.Scoped n t -> S.Scoped (n+k) (S.lift k cut t).
Proof.
  induction t; intros n0 cut H; unfold S.Scoped in *; simpl in *.
  - apply Nat.ltb_lt in H. destruct (cut <=? i); apply Nat.ltb_lt; lia.
  - reflexivity.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n0+k)) with (Datatypes.S n0+k) by lia; auto.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n0+k)) with (Datatypes.S n0+k) by lia; auto.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; auto.
Qed.

Lemma sub_scoped p n t : S.Scoped n p -> forall cut,
  S.Scoped (n + Datatypes.S cut) t -> S.Scoped (n+cut) (S.sub p cut t).
Proof.
  intro Hp; induction t; intros cut H; unfold S.Scoped in *; simpl in *.
  - apply Nat.ltb_lt in H. destruct (i <? cut) eqn:E.
    + apply Nat.ltb_lt in E; apply Nat.ltb_lt; lia.
    + apply Nat.ltb_ge in E; destruct (i =? cut) eqn:E'.
      * apply Nat.eqb_eq in E'; subst i; exact (lift_scoped cut p n 0 Hp).
      * apply Nat.eqb_neq in E'; apply Nat.ltb_lt; lia.
  - reflexivity.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n+cut)) with (n + Datatypes.S cut) by lia.
    apply IHt2. replace (n + Datatypes.S (Datatypes.S cut)) with (Datatypes.S (n+Datatypes.S cut)) by lia; exact HM.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n+cut)) with (n + Datatypes.S cut) by lia.
    apply IHt2. replace (n + Datatypes.S (Datatypes.S cut)) with (Datatypes.S (n+Datatypes.S cut)) by lia; exact HM.
  - apply andb_true_iff in H as [HF HP]; apply andb_true_iff; auto.
Qed.

Lemma parallel_target_scope n M N : S.Parallel n M N -> S.Scoped n N.
Proof.
  induction 1; unfold S.Scoped in *; simpl.
  - now apply Nat.ltb_lt.
  - reflexivity.
  - apply andb_true_iff; auto.
  - apply andb_true_iff; auto.
  - apply andb_true_iff; auto.
  - change (S.Scoped n (S.sub P' 0 M')).
    replace n with (n+0) at 1 by lia; eapply sub_scoped; [eassumption|replace (n+1) with (Datatypes.S n) by lia; assumption].
Qed.

Lemma steps_target_scope n M N :
  S.Steps n M N -> S.Scoped n M -> S.Scoped n N.
Proof. induction 1; eauto using parallel_target_scope. Qed.

Lemma steps_conv n M N :
  S.Steps n M N -> S.Scoped n M -> S.Conv n M N.
Proof.
  intros H HM; pose proof (steps_target_scope _ _ _ H HM) as HN.
  repeat split; auto; exists N; repeat split; auto using S.steps_refl.
Qed.

Lemma redty_zero L A R : ~ RedTy 0 L A R.
Proof. intro H; remember 0 as n eqn:E in H; induction H; subst; try lia; auto. Qed.
Theorem semantic_type0_empty n R t : RedTyAt n (S.TypeAt 0) R -> ~ R t.
Proof.
  intros H Ht; apply redty_universe_inv in H as [_ H].
  apply H in Ht as [P HP]; eapply redty_zero; exact HP.
Qed.
Definition ClosedFundamental := forall M T, S.HasType [] M T ->
  exists n R, RedTyAt n T R /\ R M.
Theorem closed_canonicity_from_fundamental :
  ClosedFundamental -> forall M T, S.HasType [] M T -> reaches canonical_head M.
Proof. intros H M T HT; destruct (H _ _ HT) as [n [R [HR HM]]].
  exact (proj2 (semantic_canonicity _ _ _ _ HR HM)).
Qed.
Theorem closed_type0_empty_from_fundamental :
  ClosedFundamental -> forall M, ~ S.HasType [] M (S.TypeAt 0).
Proof. intros H M HT; destruct (H _ _ HT) as [n [R [HR HM]]]; eapply semantic_type0_empty; eauto. Qed.

Definition SourceConfluence := forall n t u v,
  S.Scoped n t -> S.Steps n t u -> S.Steps n t v ->
  exists w, S.Steps n u w /\ S.Steps n v w.
Definition ClosedSubstitutionSteps := forall p B B',
  S.Scoped 0 p -> S.Steps 1 B B' ->
  S.Steps 0 (S.sub p 0 B) (S.sub p 0 B').

Lemma source_conv_sym n x y : S.Conv n x y -> S.Conv n y x.
Proof. intros [Hx [Hy [w [Hw [Hxw Hyw]]]]]; repeat split; auto; exists w; auto. Qed.
Lemma source_conv_trans (conf : SourceConfluence) n x y z :
  S.Conv n x y -> S.Conv n y z -> S.Conv n x z.
Proof.
  intros [Hx [Hy [u [Hu [Hxu Hyu]]]]] [_ [Hz [v [Hv [Hyv Hzv]]]]].
  destruct (conf n y u v Hy Hyu Hyv) as [w [Huw Hvw]].
  repeat split; auto; exists w; repeat split; eauto using steps_target_scope, source_steps_trans.
Qed.

Lemma source_pi_steps n A B t :
  S.Steps n (S.Pi A B) t ->
  exists C D, t = S.Pi C D /\ S.Steps n A C /\ S.Steps (Datatypes.S n) B D.
Proof.
  intro H; remember (S.Pi A B) as e eqn:E in H; revert A B E.
  induction H; intros A B E; subst t.
  - exists A,B; repeat split; constructor.
  - inversion H; subst.
    destruct (IHSteps _ _ eq_refl) as [C [D [-> [HAC HBD]]]].
    exists C,D; repeat split; eauto using S.steps_step.
Qed.

Lemma conv_univ_inv i j : S.Conv 0 (S.TypeAt i) (S.TypeAt j) -> i=j.
Proof. intros [_ [_ [w [_ [Hi Hj]]]]]; apply source_universe_steps in Hi,Hj; congruence. Qed.
Lemma conv_univ_pi i A B : ~ S.Conv 0 (S.TypeAt i) (S.Pi A B).
Proof.
  intros [_ [_ [w [_ [Hi Hp]]]]]; apply source_universe_steps in Hi.
  apply source_pi_steps in Hp as [C [D [He _]]]; congruence.
Qed.

Lemma conv_pi_inv (sconv : ClosedSubstitutionSteps) A B C D :
  S.Conv 0 (S.Pi A B) (S.Pi C D) ->
  S.Conv 0 A C /\ forall p, S.Scoped 0 p -> S.Conv 0 (S.sub p 0 B) (S.sub p 0 D).
Proof.
  intros [Hs1 [Hs2 [w [Hsw [H1 H2]]]]].
  apply source_pi_steps in H1 as [A' [B' [He [HA' HB']]]].
  apply source_pi_steps in H2 as [C' [D' [He' [HC' HD']]]].
  assert (E : S.Pi A' B' = S.Pi C' D') by congruence; inversion E; subst C' D' w.
  unfold S.Scoped in Hs1,Hs2; simpl in Hs1,Hs2.
  apply andb_true_iff in Hs1 as [HA HB]; apply andb_true_iff in Hs2 as [HC HD].
  split.
  - repeat split; auto; exists A'; repeat split; eauto using steps_target_scope.
  - intros p Hp.
    assert (HSB : S.Scoped 0 (S.sub p 0 B)) by (change (S.Scoped (0+0) (S.sub p 0 B)); eapply sub_scoped; eauto).
    assert (HSD : S.Scoped 0 (S.sub p 0 D)) by (change (S.Scoped (0+0) (S.sub p 0 D)); eapply sub_scoped; eauto).
    pose proof (sconv _ _ _ Hp HB') as HBP.
    pose proof (sconv _ _ _ Hp HD') as HDP.
    repeat split; auto; exists (S.sub p 0 B'); repeat split; eauto using steps_target_scope.
Qed.

Section Coherence.
Variable confluent : SourceConfluence.
Variable substitution_steps : ClosedSubstitutionSteps.

Theorem redty_coherence_aux n L A R (HR : RedTy n L A R) :
  L = tower n -> forall m B Q, RedTyAt m B Q -> S.Conv 0 A B ->
  forall t, R t <-> Q t.
Proof.
  induction HR as [i Hi|A B RA RB Hs HA IHA HB IHB|A B R Hs Hstep HB IHB|A R R' HR IHR Hext];
    intros EL m T Q HQ Hconv.
  - pose proof (redty_type_head _ _ _ _ HQ) as [HQT _].
    destruct (redty_view _ _ _ _ HQ) as [[j [Hj [Hstep Hpred]]] | [D [M [QA [QB [Hstep _]]]]]].
    + assert (HC : S.Conv 0 (S.TypeAt i) (S.TypeAt j))
        by (eapply source_conv_trans; [exact confluent|exact Hconv|now apply steps_conv]).
      apply conv_univ_inv in HC; subst j; subst L.
      intro t; rewrite Hpred, !tower_lt by assumption; reflexivity.
    + exfalso; apply (conv_univ_pi i D M).
      eapply source_conv_trans; [exact confluent|exact Hconv|now apply steps_conv].
  - pose proof (redty_type_head _ _ _ _ HQ) as [HQT _].
    destruct (redty_view _ _ _ _ HQ) as [[j [Hj [Hstep Hpred]]] | [D [M [QA [QB [Hstep [HQA [HQB Hpred]]]]]]]].
    + exfalso; apply (conv_univ_pi j A B).
      eapply source_conv_sym, source_conv_trans; [exact confluent|exact Hconv|now apply steps_conv].
    + assert (HC : S.Conv 0 (S.Pi A B) (S.Pi D M))
        by (eapply source_conv_trans; [exact confluent|exact Hconv|now apply steps_conv]).
      destruct (conv_pi_inv substitution_steps _ _ _ _ HC) as [Hdom Hcod].
      pose proof (IHA EL m D QA HQA Hdom) as EQA.
      intro f; rewrite Hpred; unfold product_candidate.
      split; intros [Hsf [Hfl Hprod]]; split; [exact Hsf|split; [exact Hfl|]|exact Hsf|split; [exact Hfl|]].
      * intros p Hp. assert (HpRA : RA p) by now apply EQA.
        assert (Hsp : S.Scoped 0 p) by (subst L; exact (proj1 (proj1 (redty_at_good _ _ _ HA) p HpRA))).
        apply (IHB p HpRA EL m (S.sub p 0 M) (QB p) (HQB p Hp) (Hcod p Hsp)).
        now apply Hprod.
      * intros p Hp. assert (HpQA : QA p) by now apply EQA.
        assert (Hsp : S.Scoped 0 p) by exact (proj1 (proj1 (redty_at_good _ _ _ HQA) p HpQA)).
        apply (IHB p Hp EL m (S.sub p 0 M) (QB p) (HQB p HpQA) (Hcod p Hsp)).
        now apply Hprod.
  - eapply IHB; [exact EL|exact HQ|].
    eapply source_conv_trans with (y := A); [exact confluent|apply source_conv_sym; now apply steps_conv|exact Hconv].
  - intro t; rewrite <- (Hext t); eapply IHR; eauto.
Qed.

Theorem redty_coherence n m A B R Q :
  RedTyAt n A R -> RedTyAt m B Q -> S.Conv 0 A B ->
  forall t, R t <-> Q t.
Proof. intros HR HQ HC; eapply redty_coherence_aux; eauto. Qed.
End Coherence.

