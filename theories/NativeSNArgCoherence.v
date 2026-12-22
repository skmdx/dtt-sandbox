(** Reduction of an open argument preserves the instantiated type. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeStrongNormalization NativeStrictReduction
  Internal.ReductionTransport Internal.OperationTransport NativeCanonicityScope
  Canonicity Internal.TapeEncoding.
From VTape Require Internal.TapeConfluence Internal.ReductionBridge.
Import Algebraic Encoding.

Lemma open_sub_arg_step a p q B U V :
  OpenArg a p -> Contract1 p q -> raw_wf B ->
  sub a p 0 B = Some U -> sub a q 0 B = Some V -> Step U V.
Proof.
  intros HP Hpq HB HU HV. destruct a.
  - destruct (open_stage_literal p HP) as [i ->].
    exact (False_rect _ (contract_leaf_absurd _ _ Hpq)).
  - pose proof (open_term_raw p HP) as Hp.
    pose proof (contract1_raw_sound _ _ Hp Hpq) as HS.
    pose proof (raw_wf_reflexive_native _ HB) as HBstep.
    apply native_step_equiv in HS,HBstep. apply native_step_equiv.
    rewrite sub_reference in HU,HV.
    apply ReductionBridge.sub_erase in HU as [_ HU].
    apply ReductionBridge.sub_erase in HV as [_ HV].
    rewrite HU,HV; cbn [axis_num].
    apply ReductionBridge.raw_wf_equiv in Hp.
    eapply TapeConfluence.pstep_sub_4; eauto.
Qed.
Theorem open_sub_arg_conv a p q B U V :
  OpenArg a p -> Contract1 p q -> raw_wf B ->
  sub a p 0 B = Some U -> sub a q 0 B = Some V -> Conv U V.
Proof.
  intros HP Hpq HB HU HV.
  pose proof (open_sub_arg_step _ _ _ _ _ _ HP Hpq HB HU HV) as HS.
  assert (HUw : raw_wf U) by (eapply open_sub_preserves_raw; eauto).
  assert (HVw : raw_wf V) by (eapply native_step_preserves_raw; eauto).
  split; [exact HUw|split; [exact HVw|]].
  exists V; split; [exact HVw|split; [eapply steps_next; [exact HS|constructor]|constructor]].
Qed.
