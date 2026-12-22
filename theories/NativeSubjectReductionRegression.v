(** Regressions for preservation and the actual obstacle to principal
    type inference: universe choices in a lambda codomain. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeSubjectReduction NativeCanonicityFull NativeCumulativity NativeCoherence NativeSNInterpretation NativePiInversion NativeCanonicityShapes NativeStrictReductionRegression AlgebraicRegression NativeStrictReduction NativeTypingCertificates NativeRankSkeleton.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Definition regression_C := emp_ctx d0 d0.
Definition regression_u n := universe_type (Ord 0 n).
Definition regression_d := TermDomain (regression_u 1).
Definition nonprincipal_term := domain_cell Lambda regression_d|>>regression_u 0.
Definition nonprincipal_type n := domain_cell Pi regression_d|>>regression_u n.
Lemma regression_univ C n m : WfCtx C -> n<m -> HasType C (regression_u n) (regression_u m).
Proof. intros HW Hlt; apply universe_type_typed; [exact HW|unfold ord_lt,ord_le,ord_add; cbn; lia]. Qed.
Lemma nonprincipal_typing n : 0<n -> HasType regression_C nonprincipal_term (nonprincipal_type n).
Proof.
 intro Hn; unfold nonprincipal_term,nonprincipal_type,regression_d.
 assert (HD:Check regression_C (TermDomain (regression_u 1)) (inl (mkStage (Ordinal 0) 2))).
 { apply check_tm; apply regression_univ; [constructor|lia]. }
 assert (HW:WfCtx (push_local (TermDomain (regression_u 1)) regression_C)) by (eapply ctx_local; [constructor|exact HD]).
 eapply h_lam with (s_dom:=mkStage (Ordinal 0) 2) (s_cod:=mkStage (Ordinal 0) (Datatypes.S n)).
 - exact HD.
 - apply regression_univ; auto; lia.
 - apply regression_univ; auto.
Qed.
Lemma cumul_to_pi_is_conv C A d B :
 Cumul C A (domain_cell Pi d|>>B) -> Conv A (domain_cell Pi d|>>B).
Proof.
 intros [H|[s [t [_ [_ H]]]]]; [exact H|].
 exfalso; exact (conv_pi_univ _ t _ (pi_axis_domain d B) (native_conv_sym _ _ H)).
Qed.
Theorem no_principal_cumulative_type :
 ~ exists A, HasType regression_C nonprincipal_term A /\
   forall B, HasType regression_C nonprincipal_term B -> Cumul regression_C A B.
Proof.
 intros [A [_ H]].
 pose proof (H (nonprincipal_type 1) (nonprincipal_typing 1 ltac:(lia))) as H1.
 pose proof (H (nonprincipal_type 2) (nonprincipal_typing 2 ltac:(lia))) as H2.
 unfold nonprincipal_type in *.
 apply cumul_to_pi_is_conv in H1,H2.
 assert (HC:Conv (domain_cell Pi regression_d|>>regression_u 1) (domain_cell Pi regression_d|>>regression_u 2))
 by exact (sn_conv_trans _ A _ (native_conv_sym _ _ H1) H2).
 apply pi_conv_injective in HC as [_ HC]. unfold regression_u,universe_type in HC.
 apply conv_univ_inj_native in HC; discriminate.
Qed.
Example stage_beta_preserves_type :
 HasType empty (U 0) (U 1).
Proof.
 eapply native_contract_subject_reduction_proven; [apply strict_stage_beta_typed|].
 eapply contract1_beta with (B:=univ stage_var0); reflexivity.
Qed.
Example certificate_positive :
 check_typing_certificate regression_C (regression_u 0) (regression_u 1)
   (PHead regression_C (StageCoord Universe (mkStage (Ordinal 0) 0)) (regression_u 1) (PEmp d0 d0)) = true.
Proof. vm_compute; reflexivity. Qed.
Example certificate_negative :
 check_typing_certificate regression_C (regression_u 0) (regression_u 0)
   (PHead regression_C (StageCoord Universe (mkStage (Ordinal 0) 0)) (regression_u 0) (PEmp d0 d0)) = false.
Proof. vm_compute; reflexivity. Qed.
Print Assumptions no_principal_cumulative_type.
