From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceElaboration AlgebraicKernel.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma reflect_leaf hd t : K.Step (Node [] hd) t -> t = Node [] hd.
Proof.
  intro H; remember (Node [] hd) as src eqn:E in H.
  destruct H as [h|sh xs ys m m' out Ha Hs Hargs Hm Hr].
  - now inversion E.
  - destruct m; discriminate.
Qed.
Lemma reflect_prepend c m t :
  K.Step (c |>> m) t ->
  exists ys m', Forall2 K.Step (args c) ys /\ K.Step m m' /\
    K.Result (shape c) (args c) ys m m' t.
Proof.
  intro H; remember (c |>> m) as src eqn:E in H.
  destruct H as [h|sh xs ys n n' out Ha Hs Hargs Hn Hr].
  - destruct m; discriminate.
  - destruct c as [sh0 xs0], n as [ns nh], m as [ms mh].
    inversion E; subst; exists ys,n'; auto.
Qed.
Lemma reflect_singleton c us :
  Forall2 K.Step [c] us -> exists u, us = [u] /\ K.Step c u.
Proof.
  intro H; inversion H; subst; match goal with Htail : Forall2 _ [] _ |- _ => inversion Htail; subst; eauto end.
Qed.
Lemma reflect_positive b role xs ys m m' t :
  K.Result (Positive b role) xs ys m m' t ->
  t = (mkCell (Positive b role) ys |>> m').
Proof. intros [H|[[H _]|[a [p [p' [b' [H _]]]]]]]; auto; discriminate. Qed.
Lemma peel_surface_lam F :
  K.peel Term (elaborate F) <> None ->
  exists A M, F = S.Lam A M.
Proof.
  destruct F; cbn [elaborate]; try rewrite K.peel_prepend;
    try (intro H; exfalso; apply H; reflexivity); eauto.
Qed.

Theorem elaborate_step_reflect s : forall n t,
  S.Scoped n s -> K.Step (elaborate s) t ->
  exists u, S.Parallel n s u /\ t = elaborate u.
Proof.
  induction s as [i|i|A IHA M IHM|A IHA B IHB|F IHF P IHP];
    intros n t Hsc Hstep; unfold S.Scoped in Hsc; simpl in Hsc.
  - exists (S.Var i); split.
    + constructor; now apply Nat.ltb_lt.
    + eapply reflect_leaf; exact Hstep.
  - exists (S.TypeAt i); split; [constructor|eapply reflect_leaf; exact Hstep].
  - apply andb_true_iff in Hsc as [HAsc HMsc].
    destruct (reflect_prepend (cell_term Lambda (elaborate A)) (elaborate M) _ Hstep) as [ys [m' [Hargs [Hm Hr]]]].
    change (Forall2 K.Step [elaborate A] ys) in Hargs.
    destruct (reflect_singleton _ _ Hargs) as [a' [-> Ha]].
    destruct (IHA n a' HAsc Ha) as [A' [HA ->]].
    destruct (IHM (Datatypes.S n) m' HMsc Hm) as [M' [HM ->]].
    change (K.Result (Positive Trm Lambda) [elaborate A] [elaborate A'] (elaborate M) (elaborate M') t) in Hr.
    apply reflect_positive in Hr. exists (S.Lam A' M'); split; [constructor; auto|exact Hr].
  - apply andb_true_iff in Hsc as [HAsc HBsc].
    destruct (reflect_prepend (cell_term Pi (elaborate A)) (elaborate B) _ Hstep) as [ys [m' [Hargs [Hm Hr]]]].
    change (Forall2 K.Step [elaborate A] ys) in Hargs.
    destruct (reflect_singleton _ _ Hargs) as [a' [-> Ha]].
    destruct (IHA n a' HAsc Ha) as [A' [HA ->]].
    destruct (IHB (Datatypes.S n) m' HBsc Hm) as [B' [HB ->]].
    change (K.Result (Positive Trm Pi) [elaborate A] [elaborate A'] (elaborate B) (elaborate B') t) in Hr.
    apply reflect_positive in Hr. exists (S.Pi A' B'); split; [constructor; auto|exact Hr].
  - apply andb_true_iff in Hsc as [HFsc HPsc].
    destruct (reflect_prepend (cell_apply Term (elaborate P)) (elaborate F) _ Hstep) as [ys [m' [Hargs [Hm Hr]]]].
    change (Forall2 K.Step [elaborate P] ys) in Hargs.
    destruct (reflect_singleton _ _ Hargs) as [p' [-> Hp]].
    destruct (IHF n m' HFsc Hm) as [F' [HF ->]].
    destruct (IHP n p' HPsc Hp) as [P' [HP ->]].
    change (K.Result (Negative Term) [elaborate P] [elaborate P'] (elaborate F) (elaborate F') t) in Hr.
    destruct Hr as [Hr|[[Hbad _]|Hr]].
    + exists (S.App F' P'); split; [apply S.pr_app; auto|exact Hr].
    + discriminate.
    + destruct Hr as [a [p [q [body [Ha [Hps [Hqs [Horig [Hnew Hsub]]]]]]]]].
      inversion Ha; subst a; inversion Hps; subst p; inversion Hqs; subst q.
      destruct (peel_surface_lam _ Horig) as [A [M ->]].
      inversion HF; subst F'.
      cbn [elaborate] in Hnew; rewrite K.peel_prepend in Hnew; simpl in Hnew.
      inversion Hnew; subst body.
      rewrite elaborate_sub in Hsub; inversion Hsub; subst t.
      eexists; split; [eapply S.pr_beta; eassumption|reflexivity].
Qed.

From VTape Require Import SurfaceReducibility SurfaceCoherence Internal.ReductionTransport Internal.OperationTransport Internal.TapeEncoding.
From VTape Require Internal.ReductionBridge Internal.TapeConfluence Internal.TapeScope.
Module E := Encoding.
Module B := ReductionBridge.
Module NK := ReductionTransport.
Module NO := OperationTransport.

Theorem elaborate_steps_reflect n s t :
  S.Scoped n s -> K.Steps (elaborate s) t ->
  exists u, S.Steps n s u /\ t = elaborate u.
Proof.
  intros Hsc Hstep; remember (elaborate s) as v eqn:E in Hstep; revert s E Hsc.
  induction Hstep; intros s E Hsc; subst t.
  - exists s; split; [constructor|reflexivity].
  - destruct (elaborate_step_reflect s n u Hsc H) as [s' [Hss' ->]].
    destruct (IHHstep _ eq_refl (parallel_target_scope _ _ _ Hss')) as [s'' [Hs's'' ->]].
    exists s''; split; [eauto using S.steps_step|reflexivity].
Qed.

Theorem surface_confluence : SourceConfluence.
Proof.
  intros n t u v Ht Hu Hv.
  destruct (NK.native_confluence _ _ _ (elaborate_steps _ _ _ Hu)
    (elaborate_steps _ _ _ Hv) (elaborate_structural _)) as [w [Huw [Hvw _]]].
  destruct (elaborate_steps_reflect n u w (steps_target_scope _ _ _ Hu Ht) Huw) as [u' [Huu' He]].
  destruct (elaborate_steps_reflect n v w (steps_target_scope _ _ _ Hv Ht) Hvw) as [v' [Hvv' He']].
  assert (u'=v') by (apply elaborate_injective; congruence).
  subst; exists v'; auto.
Qed.

Lemma erase_elaborate_sub p t :
  E.erase (elaborate (S.sub p 0 t)) = E.O.sub_at 4 (E.erase (elaborate p)) 0 0 (E.erase (elaborate t)).
Proof.
  pose proof (elaborate_sub p t 0) as H.
  rewrite NO.sub_reference in H; apply B.sub_erase in H as [_ H].
  change (E.erase (elaborate (S.sub p 0 t)) = E.O.sub 4 (E.erase (elaborate p)) 0 (E.erase (elaborate t))) in H.
  rewrite TapeScope.sub_4_eq in H; exact H.
Qed.
Lemma source_parallel_sub_closed p B0 B1 :
  S.Scoped 0 p -> S.Parallel 1 B0 B1 -> S.Parallel 0 (S.sub p 0 B0) (S.sub p 0 B1).
Proof.
  intros Hp HB.
  assert (Hwp : E.O.wf_raw (E.erase (elaborate p))) by
    (apply B.raw_wf_equiv; exact (elab_raw_wf 0 p Hp)).
  pose proof (proj1 (NK.native_step_equiv _ _) (elaborate_parallel 0 p p (S.parallel_refl _ _ Hp))) as Hpp.
  pose proof (proj1 (NK.native_step_equiv _ _) (elaborate_parallel _ _ _ HB)) as HBB.
  pose proof (TapeConfluence.pstep_sub_at_4 _ _ Hwp Hpp _ _ HBB 0 0) as H.
  rewrite <- !erase_elaborate_sub in H.
  apply NK.native_step_equiv in H.
  assert (Hs : S.Scoped 0 (S.sub p 0 B0)) by
    (change (S.Scoped (0+0) (S.sub p 0 B0)); eapply sub_scoped; [exact Hp|exact (S.parallel_source _ _ _ HB)]).
  destruct (elaborate_step_reflect _ _ _ Hs H) as [B' [HB' He]].
  apply elaborate_injective in He; now subst B'.
Qed.
Theorem surface_closed_substitution_steps : ClosedSubstitutionSteps.
Proof.
  intros p B0 B1 Hp H; induction H; [constructor|eauto using S.steps_step, source_parallel_sub_closed].
Qed.

Theorem surface_redty_coherence n m A B0 R Q :
  RedTyAt n A R -> RedTyAt m B0 Q -> S.Conv 0 A B0 ->
  forall t, R t <-> Q t.
Proof. exact (redty_coherence surface_confluence surface_closed_substitution_steps n m A B0 R Q). Qed.


