From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicity NativeCanonicityShapes NativePiInversion.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma typed_pi_formation C M T :
 HasType C M T -> forall d B, M=domain_cell Pi d |>> B ->
 exists sd s, Check C d (inl sd) /\ StageLe C sd s /\
 HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)).
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros dnew Bnew Epi.
 - destruct Bnew; discriminate.
 - apply prepend_inj in Epi as [Ec _]; destruct d,dnew; discriminate.
 - apply prepend_inj in Epi as [Ec Em]. apply domain_cell_inj in Ec; subst. eauto.
 - apply prepend_inj in Epi as [Ec _]; destruct dnew; discriminate.
 - apply prepend_inj in Epi as [Ec _]; destruct dnew; discriminate.
 - eauto.
Qed.
Lemma pi_formation C d B T :
 HasType C (domain_cell Pi d |>> B) T ->
 exists sd s, Check C d (inl sd) /\ StageLe C sd s /\
 HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)).
Proof. intro H; eapply typed_pi_formation; [exact H|reflexivity]. Qed.

Lemma raw_conv_refl_native M : raw_wf M -> Conv M M.
Proof. intros H; repeat split; auto. exists M; repeat split; auto using steps_refl. Qed.
Section LambdaInversion.
Hypothesis raw_typing : forall C M T, HasType C M T -> raw_wf M /\ raw_wf T.
Hypothesis conv_trans_law : forall A B C, Conv A B -> Conv B C -> Conv A C.
Lemma cumul_from_conv_pi C d B T U :
 Conv (domain_cell Pi d |>> B) T -> Cumul C T U ->
 Conv (domain_cell Pi d |>> B) U.
Proof.
 intros HC [HT|[s [t [HT [_ _]]]]].
 - eapply conv_trans_law; eauto.
 - exfalso. eapply (conv_pi_univ (domain_cell Pi d |>> B) s (domain_axis d)).
   + apply pi_axis_domain.
   + eapply conv_trans_law; eauto.
Qed.

Lemma typed_lambda_intro C M T :
 HasType C M T -> forall d N, M=domain_cell Lambda d |>> N ->
 exists B sd sc, Check C d (inl sd) /\
 HasType (push_local d C) B (univ sc) /\ HasType (push_local d C) N B /\
 Conv (domain_cell Pi d |>> B) T.
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros dnew N Eintro.
 - destruct N; discriminate.
 - apply prepend_inj in Eintro as [Ec Em]. apply domain_cell_inj in Ec; subst.
   exists B,s_dom,s_cod. split; [exact c|split; [exact H|split; [exact H0|]]].
   apply raw_conv_refl_native.
   exact (proj2 (raw_typing _ _ _ (h_lam C dnew N B s_dom s_cod c H H0))).
 - apply prepend_inj in Eintro as [Ec _]; destruct d,dnew; discriminate.
 - apply prepend_inj in Eintro as [Ec _]; destruct dnew; discriminate.
 - apply prepend_inj in Eintro as [Ec _]; destruct dnew; discriminate.
 - destruct (IHHasType1 dnew N Eintro) as [B0 [sd [sc [HD [HB [HN HC]]]]]].
   exists B0,sd,sc; split; [exact HD|split; [exact HB|split; [exact HN|]]].
   eapply cumul_from_conv_pi; eauto.
Qed.
End LambdaInversion.

