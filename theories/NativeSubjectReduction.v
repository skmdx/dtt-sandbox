(** Unconditional native type validity, typed substitution and subject
    reduction, for all free/local contexts and both binder axes. *)
From VTape Require Import AlgebraicKernel NativeTermSubstitutionTyped
 NativeStageSubstitutionTyped NativeDirectSubjectReduction NativeStageValuation
 NativeStrictReduction NativeTypeValidity NativeConversionDecision NativeStageDecision.
Import Algebraic.

Theorem native_typed_substitution : NativeTypedSubstitution.
Proof.
 intros C d P M T U V HA HT EU EV; destruct d as [D|A].
 - inversion HA as [C' d q HW Hcheck|]; subst.
   cbn [StageCheck] in Hcheck. destruct Hcheck as [s [-> Hin]].
   exact (native_typed_stage_substitution C D s M T U V HW Hin HT EU EV).
 - inversion HA; subst. eapply native_typed_term_substitution_unconditional; eauto.
Qed.
Theorem native_type_validity_proven : NativeTypeValidity.
Proof. exact (native_type_validity_from_substitution native_typed_substitution). Qed.
Theorem native_contract_subject_reduction_proven : NativeContractSR.
Proof. exact (native_contract_sr_from_substitution native_typed_substitution). Qed.
Theorem native_subject_reduction C M T N :
 HasType C M T -> Step M N -> HasType C N T.
Proof. exact (native_parallel_sr_from_substitution native_typed_substitution C M T N). Qed.
Theorem native_subject_reduction_steps C M T N :
 HasType C M T -> Steps M N -> HasType C N T.
Proof. exact (native_steps_sr_from_substitution native_typed_substitution C M T N). Qed.
Theorem native_contract_subject_reduction_steps C M T N :
 HasType C M T -> ContractSteps M N -> HasType C N T.
Proof.
 intros HT HS; induction HS; auto.
 apply IHHS; exact (native_contract_subject_reduction_proven _ _ _ HT _ H).
Qed.

(** The comparison of inferred types now needs no external stage-order oracle,
    and the types of arbitrary typed terms have the necessary formation. *)
Definition native_cumul_dec_certified C A B s t
 (HA:HasType C A (univ s)) (HB:HasType C B (univ t)) :
 {Cumul C A B}+{~Cumul C A B}.
Proof. exact (native_typed_cumul_dec C A B (univ s) (univ t) (native_stage_le_dec C) HA HB). Defined.
Print Assumptions native_typed_substitution.
Print Assumptions native_type_validity_proven.
Print Assumptions native_contract_subject_reduction_proven.
Print Assumptions native_subject_reduction.
Print Assumptions native_subject_reduction_steps.
Print Assumptions native_cumul_dec_certified.

(** The original conditional head-metatheory theorem is now a direct
    consequence of the proved fundamental lemma and subject reduction. *)
From VTape Require Import NativeCanonicityFull NativeCanonicity NativeCanonicityShapes Canonicity.
Theorem native_typed_head_canonicity sf tf M T :
 HasType (emp_ctx sf tf) M T ->
 exists N, Steps M N /\ HasType (emp_ctx sf tf) N T /\
 HeadNormal N /\ NativeCanonicalHead N T.
Proof.
 intro HT.
 destruct (native_canonicity sf tf M T HT) as [N [HS [HN HV]]].
 assert (HTN : HasType (emp_ctx sf tf) N T) by (eapply native_subject_reduction_steps; eauto).
 exists N; repeat split; auto.
 exact (native_closed_head_forms sf tf N T HTN HN).
Qed.
Print Assumptions native_typed_head_canonicity.
