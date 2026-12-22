(** General open-image substitution preserves raw wellformedness and
    parallel reduction, including changes of the actual argument. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeKernelEquivalence NativeInstantiationAlgebra NativeTypingScopeTransfer NativeSNInterpretation NativeCoherence NativeCanonicityScope NativeCanonicityProgress NativeCanonicityShapes Canonicity.
From VTape Require AlgebraicBridge Confluence ScopeSub.
From VTape Require Import AlgebraicEncoding AlgebraicEquivalence NativeOperationsEquivalence.
Import Algebraic Encoding.
Local Infix "|>>" := prepend (at level 60,right associativity).
Definition ScopedImage a p := exists m n, scoped a (depth4 1 m 1 n) p=true.
Lemma scoped_image_image a p : ScopedImage a p -> Image a p.
Proof.
 intros [m [n H]]; destruct a; simpl.
 - destruct p as [cs [[] s|v]]; destruct cs; cbn in H; try discriminate. exists s; reflexivity.
 - eapply scoped_structural; eauto.
Qed.
Lemma scoped_image_numeric_stage p : ScopedImage Stage p ->
 exists m, O.H_scoped 1 1 m 0 0 (erase p)=0.
Proof.
 intros [m [n H]]. apply native_scoped_equiv in H.
 exists m; eapply ScopeSub.H_scoped_stage_irrel; exact H.
Qed.
Lemma open_sub_raw a p k M U : ScopedImage a p -> raw_wf M ->
 sub a p k M=Some U -> raw_wf U.
Proof.
 intros Hp HM HU. apply AlgebraicBridge.raw_wf_equiv in HM; apply AlgebraicBridge.raw_wf_equiv.
 rewrite sub_reference in HU; apply AlgebraicBridge.sub_erase in HU as [_ HU]; rewrite HU.
 destruct a; cbn [axis_num].
 - destruct (scoped_image_numeric_stage p Hp) as [m Hm]. rewrite ScopeSub.sub_2_eq.
   eapply ScopeSub.wf_raw_sub_at_2; eauto.
 - destruct Hp as [m [n Hp]]. assert (H:raw_wf p) by (exists m,n; exact Hp).
   apply AlgebraicBridge.raw_wf_equiv in H. rewrite ScopeSub.sub_4_eq.
   now apply ScopeSub.wf_raw_sub_at_4.
Qed.
Lemma open_sub_step a p q k M N U V : ScopedImage a p ->
 Step p q -> Step M N -> sub a p k M=Some U -> sub a q k N=Some V -> Step U V.
Proof.
 intros Hp Hpq HM HU HV. apply native_step_equiv in Hpq,HM; apply native_step_equiv.
 rewrite sub_reference in HU,HV; apply AlgebraicBridge.sub_erase in HU as [_ HU]; apply AlgebraicBridge.sub_erase in HV as [_ HV]; rewrite HU,HV.
 destruct a; cbn [axis_num].
 - destruct (scoped_image_numeric_stage p Hp) as [m Hm]. eapply Confluence.pstep_sub_2; eauto.
 - destruct Hp as [m [n Hp]]. assert (H:raw_wf p) by (exists m,n; exact Hp).
   apply AlgebraicBridge.raw_wf_equiv in H. eapply Confluence.pstep_sub_4; eauto.
Qed.
Lemma scoped_image_refl a p : ScopedImage a p -> Step p p.
Proof. intros [m [n H]]; eapply (scoped_reflexive_native _ _ (depth4 1 m 1 n)); [intros []; apply Nat.le_refl|exact H]. Qed.
Lemma open_sub_steps a p k M N : ScopedImage a p -> raw_wf M -> Steps M N ->
 forall U V, sub a p k M=Some U -> sub a p k N=Some V -> Steps U V.
Proof.
 intros Hp HM H; induction H; intros U V HU HV.
 - rewrite HU in HV; inversion HV; constructor.
 - assert (HR:raw_wf u) by (eapply native_step_preserves_raw; eauto).
   destruct (native_sub_cutoff_total a p k u (scoped_image_image _ _ Hp) (raw_wf_structural _ HR)) as [Q [HQ _]].
   eapply steps_next; [exact (open_sub_step a p p k t u U Q Hp (scoped_image_refl _ _ Hp) H HU HQ)|exact (IHSteps HR Q V HQ HV)].
Qed.
Theorem open_sub_conv_general a p k M N U V : ScopedImage a p -> Conv M N ->
 sub a p k M=Some U -> sub a p k N=Some V -> Conv U V.
Proof.
 intros Hp [HM [HN [W [HW [HMW HNW]]]]] HU HV.
 destruct (native_sub_cutoff_total a p k W (scoped_image_image _ _ Hp) (raw_wf_structural _ HW)) as [Q [HQ _]].
 split; [exact (open_sub_raw a p k M U Hp HM HU)|split; [exact (open_sub_raw a p k N V Hp HN HV)|]].
 exists Q; split; [exact (open_sub_raw a p k W Q Hp HW HQ)|split; [exact (open_sub_steps a p k M W Hp HM HMW U Q HU HQ)|exact (open_sub_steps a p k N W Hp HN HNW V Q HV HQ)]].
Qed.
Lemma open_sub_arg_step_conv a p q k B U V :
 ScopedImage a p -> ScopedImage a q -> Step p q -> raw_wf B ->
 sub a p k B=Some U -> sub a q k B=Some V -> Conv U V.
Proof.
 intros Hp Hq Hpq HB HU HV.
 assert (HS:Step B B) by (destruct HB as [m [n H]]; eapply (scoped_reflexive_native _ Term (depth4 1 m 1 n)); [intros []; apply Nat.le_refl|exact H]).
 assert (HUw:raw_wf U) by exact (open_sub_raw a p k B U Hp HB HU).
 assert (HVw:raw_wf V) by exact (open_sub_raw a q k B V Hq HB HV).
 split; [exact HUw|split; [exact HVw|]].
 exists V; split; [exact HVw|split; [eapply steps_next; [exact (open_sub_step a p q k B B U V Hp Hpq HS HU HV)|constructor]|constructor]].
Qed.
