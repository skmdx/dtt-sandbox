From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeReducibility NativeReducibilityTower NativeReducibilityTransfer
  NativeCoherence NativeCanonicityShapes NativeCanonicityScope NativeCanonicityProgress NativePiInversion NativeLocalInstantiation Canonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma native_closed_steps t u : NativeClosed Term t -> Steps t u -> NativeClosed Term u.
Proof. intros Ht HS; induction HS; eauto using native_step_closed_proven. Qed.
Lemma native_raw_steps t u : raw_wf t -> Steps t u -> raw_wf u.
Proof. intros Ht HS; induction HS; eauto using native_step_preserves_raw. Qed.
Lemma native_sub_exists a p t : NativeClosed a p -> raw_wf t ->
  exists u, sub a p 0 t = Some u.
Proof. intros Hp Ht. destruct (sub_scoped_raw_total a p t) as [u [Hu _]];
  eauto.
Qed.

Theorem native_redty_forward_aux rank L A R (HR : NativeRedTy rank L A R) :
  L = native_lower rank -> forall T, Steps A T -> NativeRedTy rank L T R.
Proof.
  induction HR as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext];
    intros EL T HS.
  - apply steps_universe in HS; subst T; now apply nr_univ.
  - pose proof (native_closed_steps _ _ Hs HS) as HT.
    pose proof (proj1 (raw_pi_parts _ _ (native_closed_raw _ Hs))) as HrawB.
    destruct (steps_domain_pi_inv _ _ _ HS) as [e [D [-> [HAstep HBstep]]]].
    destruct e as [d'|A']; [contradiction|].
    assert (HD : raw_wf D) by eauto using native_raw_steps.
    assert (Harg : forall p, RA p -> NativeClosed Term p).
    { intros p Hp; subst L. apply (proj2 (native_redty_unfold rank _ _)) in HA.
      exact (proj1 (proj1 (native_redty_at_good_proven _ _ _ HA) p Hp)). }
    apply nr_pi_term.
    + exact HT.
    + eauto.
    + intros p Hp; eauto using native_sub_exists.
    + intros p Hp D' HD'.
      destruct (Htotal _ Hp) as [B' HB'].
      eapply IHB; [exact Hp|exact HB'|exact EL|].
      exact (native_sub_steps_closed Term p B D (Harg p Hp) HrawB HBstep B' D' HB' HD').
  - pose proof (native_closed_steps _ _ Hs HS) as HT.
    pose proof (proj1 (raw_pi_parts _ _ (native_closed_raw _ Hs))) as HrawB.
    destruct (steps_domain_pi_inv _ _ _ HS) as [e [D [-> [HAstep HBstep]]]].
    destruct e as [d'|A']; [|contradiction].
    change (d=d') in HAstep; subst d'.
    assert (HD : raw_wf D) by eauto using native_raw_steps.
    apply nr_pi_stage.
    + exact HT.
    + exact Hinh.
    + intros p Hp; eauto using native_sub_exists,stage_argument_closed.
    + intros p Hp D' HD'.
      destruct (Htotal _ Hp) as [B' HB'].
      eapply IHB; [exact Hp|exact HB'|exact EL|].
      exact (native_sub_steps_closed Stage p B D (stage_argument_closed _ _ Hp) HrawB HBstep B' D' HB' HD').
  - destruct (raw_confluence A B T (native_closed_raw _ Hs) Hstep HS) as [w [HBw HTw]].
    eapply nr_expand with (B := w); [eauto using native_closed_steps|exact HTw|eauto].
  - eapply nr_ext; eauto.
Qed.

Theorem native_redty_forward rank A R T :
  NativeRedTyAt rank A R -> Steps A T -> NativeRedTyAt rank T R.
Proof.
  intros HR HS. apply (proj1 (native_redty_unfold rank A R)) in HR.
  apply (proj2 (native_redty_unfold rank T R)). eapply native_redty_forward_aux; eauto.
Qed.
Theorem native_redty_conv rank A R T :
  NativeRedTyAt rank A R -> NativeClosed Term T -> Conv A T -> NativeRedTyAt rank T R.
Proof.
  intros HR HT [_ [_ [w [_ [HAw HTw]]]]].
  apply (proj2 (native_redty_unfold rank T R)).
  eapply nr_expand; [exact HT|exact HTw|].
  apply (proj1 (native_redty_unfold rank w R)); eauto using native_redty_forward.
Qed.

From VTape Require NativeTypingScopeTransfer.
Lemma native_closed_pi_sub d B p B' :
  NativeClosed Term (domain_cell Pi d |>> B) ->
  NativeClosed (domain_axis d) p ->
  sub (domain_axis d) p 0 B = Some B' -> NativeClosed Term B'.
Proof.
  unfold NativeClosed; intros Hs Hp Hsub.
  rewrite scoped_prepend in Hs.
  apply andb_true_iff in Hs as [_ Hbody].
  destruct d as [d|A].
  - eapply NativeTypingScopeTransfer.native_sub_stage_scoped; [exact Hp| |exact Hsub].
    eapply scoped_mono_native; [|exact Hbody].
    destruct d as [lim up ls]; destruct lim; intros [[]|[]]; vm_compute; lia.
  - eapply NativeTypingScopeTransfer.native_sub_term_scoped; [exact Hp| |exact Hsub].
    eapply scoped_mono_native; [|exact Hbody].
    intros [[]|[]]; vm_compute; lia.
Qed.
Definition NativeSemanticArg d p :=
  match d with
  | StageDomain D => stage_argument D p
  | TermDomain A => exists m R, NativeRedTyAt m A R /\ R p
  end.
Lemma native_semantic_arg_closed d p : NativeSemanticArg d p -> NativeClosed (domain_axis d) p.
Proof.
  destruct d as [d|A]; simpl.
  - apply stage_argument_closed.
  - intros [m [R [HR Hp]]]; exact (proj1 (proj1 (native_redty_at_good_proven _ _ _ HR) p Hp)).
Qed.
Theorem native_semantic_elimination rank d B R f p B' :
  NativeRedTyAt rank (domain_cell Pi d |>> B) R ->
  R f -> NativeSemanticArg d p -> sub (domain_axis d) p 0 B = Some B' ->
  exists Q, NativeRedTyAt rank B' Q /\ Q (cell_apply (domain_axis d) p |>> f).
Proof.
  intros HT Hf Hp Hsub.
  pose proof (native_semantic_arg_closed _ _ Hp) as Hsp.
  apply (proj1 (native_redty_unfold rank _ _)) in HT.
  pose proof (native_redty_type_head _ _ _ _ HT) as [Hclosed _].
  pose proof (native_closed_pi_sub _ _ _ _ Hclosed Hsp Hsub) as HclosedB'.
  destruct (native_redty_view _ _ _ _ HT)
    as [[i [Hi [HS Hpred]]]|[e [D [QA [QB [HS [HDom [Htot [Hbody Hpred]]]]]]]]].
  - pose proof (steps_pi_axis _ _ _ HS (pi_axis_domain d B)); discriminate.
  - pose proof (native_closed_steps_conv native_step_closed_proven _ _ Hclosed HS) as Hconv.
    apply pi_conv_injective in Hconv as [HE HD].
    assert (Haxis : domain_axis d = domain_axis e)
      by (destruct d,e; simpl in *; try contradiction; reflexivity).
    assert (HpQA : QA p).
    { destruct d as [d|A],e as [e|C]; simpl in *; try contradiction.
      - subst e; destruct HDom as [-> _]; exact Hp.
      - destruct Hp as [m [Q [HQ Hmem]]].
        apply (proj2 (native_redty_unfold rank _ _)) in HDom.
        apply (native_redty_coherence_proven _ _ _ _ _ _ HQ HDom HE p); exact Hmem. }
    assert (Hsp' : NativeClosed (domain_axis e) p) by now rewrite <- Haxis.
    destruct (Htot p HpQA) as [D' HD'].
    pose proof (Hbody p HpQA D' HD') as HQD.
    apply (proj2 (native_redty_unfold rank _ _)) in HQD.
    assert (Hconv' : Conv D' B').
    { apply native_conv_sym. eapply native_sub_conv_closed; [exact Hsp|exact HD|exact Hsub|].
      now rewrite Haxis. }
    exists (QB p); split.
    + eapply native_redty_conv; eauto.
    + rewrite Haxis. eapply native_product_apply; [apply Hpred; exact Hf|exact HpQA].
Qed.

