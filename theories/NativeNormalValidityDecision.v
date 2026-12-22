From VTape Require Import AlgebraicKernel NativeFormationDecision NativeStageDecision
 NativeStageValuation NativeTypeValidityBounds NativeUniverseCanonicity NativeStageSlice
 NativePiInversion NativeCanonicityShapes NativeCanonicity NativeStrictReduction NativeContractEnumeration
 NativeSNFull NativeSNInterpretation NativeSubjectReduction NativeConversionDecision NativeCumulativity.
Import Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Lemma valid_target_rank_wf C M s :
 HasType C M (univ s) -> StageWf C s.
Proof. intro H; exact (valid_target_univ_stage _ _ (valid_target_of_typing _ _ _ H)). Qed.
Lemma valid_target_term_push C A :
 WfCtx C -> ValidTarget C A -> WfCtx (push_local (TermDomain A) C).
Proof. intros HW [r HA]; exact (ctx_local C _ _ HW (check_tm C A (inl r) HA)). Qed.
Lemma valid_term_pi_iff C A B :
 (ValidTarget C (domain_cell Pi (TermDomain A) |>> B) <->
 ValidTarget C A /\ ValidTarget (push_local (TermDomain A) C) B).
Proof.
 split.
 - intro H; split; [exact (valid_target_pi_domain _ _ _ H)|exact (valid_target_pi_body _ _ _ H)].
 - intros [[sd HA] [sc HB]].
   eapply (lambda_product_valid_from_ranks C (TermDomain A) B sd sc).
   + exact (check_tm C A (inl sd) HA).
   + exact HB.
   + exact (valid_target_rank_wf _ _ _ HA).
   + exact (valid_target_rank_wf _ _ _ HB).
Qed.
Lemma valid_stage_pi_iff C d B : WfCtx C ->
 (ValidTarget C (domain_cell Pi (StageDomain d) |>> B) <->
 Inhabited C d /\ ValidTarget (push_local (StageDomain d) C) B).
Proof.
 intro HW; split.
 - intros [r H]. destruct (form_pi_at _ _ _ _ HW H) as [sd [HD [_ HB]]].
   split; [eapply checked_stage_inhabited; exact HD|].
   exists (lift_stage 1 0 r); exact HB.
 - intros [HD [sc HB]].
   eapply (lambda_product_valid_from_ranks C (StageDomain d) B (upper d) sc).
   + apply check_stg; [exact HW|split; auto].
   + exact HB.
   + exact (proj1 (proj1 HD)).
   + exact (valid_target_rank_wf _ _ _ HB).
Qed.
Lemma normal_cumul_universe C U s :
 ContractNormal U -> Cumul C U (univ s) -> exists r, U=univ r.
Proof.
 intros HN [HC|[r [t [HC [_ _]]]]].
 - exists s. destruct HC as [_ [_ [W [_ [H1 H2]]]]].
   apply (contract_normal_steps_identity _ _ HN) in H1; apply steps_universe in H2; congruence.
 - exists r. destruct HC as [_ [_ [W [_ [H1 H2]]]]].
   apply (contract_normal_steps_identity _ _ HN) in H1; apply steps_universe in H2; congruence.
Qed.
Fixpoint native_normal_valid_dec f C (HW : WfCtx C) (HN : ContractNormal (normal_expr_tm f)) {struct f} :
 {ValidTarget C (normal_expr_tm f)}+{~ValidTarget C (normal_expr_tm f)}.
Proof.
 destruct f as [s|A B|d B|d body|n]; cbn [normal_expr_tm] in *.
 - destruct (native_stage_wf_dec C s) as [Hs|Hs].
   + left; exact (valid_target_univ _ _ HW Hs).
   + right; intro H; apply Hs; exact (valid_target_univ_stage _ _ H).
 - pose proof (domain_normal_intro _ _ _ HN) as HNA.
   pose proof (domain_normal_tail _ _ _ HN) as HNB.
   destruct (native_normal_valid_dec A C HW HNA) as [HA|HA].
   + pose proof (valid_target_term_push _ _ HW HA) as HW'.
     destruct (native_normal_valid_dec B _ HW' HNB) as [HB|HB].
     * left; apply (proj2 (valid_term_pi_iff _ _ _)); auto.
     * right; intro H; apply HB; exact (proj2 (proj1 (valid_term_pi_iff _ _ _) H)).
   + right; intro H; apply HA; exact (proj1 (proj1 (valid_term_pi_iff _ _ _) H)).
 - destruct (native_inhabited_dec C d) as [HD|HD].
   + assert (HC : Check C (StageDomain d) (inl (upper d))) by (apply check_stg; [exact HW|split; auto]).
     pose proof (ctx_local C _ _ HW HC) as HW'.
     destruct (native_normal_valid_dec B _ HW' (domain_normal_tail _ _ _ HN)) as [HB|HB].
     * left; apply (proj2 (valid_stage_pi_iff _ _ _ HW)); auto.
     * right; intro H; apply HB; exact (proj2 (proj1 (valid_stage_pi_iff _ _ _ HW) H)).
   + right; intro H; apply HD; exact (proj1 (proj1 (valid_stage_pi_iff _ _ _ HW) H)).
 - right; intros [r H].
   destruct (lambda_intro_proven _ _ _ _ H) as [B [sd [sc [_ [_ [_ HC]]]]]].
   exact (conv_pi_univ _ r _ (pi_axis_domain d B) HC).
 - destruct (native_neutral_synth n C HW HN) as [[A HA]|HA].
   + destruct (native_normalize_acc A (typed_type_sn _ _ _ (proj1 HA))) as [U [HS HNU]].
     pose proof (principal_normalize _ _ _ _ HA HS) as HU.
     destruct (native_as_universe U) as [s|] eqn:E.
     * left; apply native_as_universe_exact in E; subst U; exists s; exact (proj1 HU).
     * right; intros [s HT]. destruct (normal_cumul_universe _ _ _ HNU (proj2 HU _ HT)) as [r EU].
       rewrite EU in E; discriminate.
   + right; intros [s H]; exact (HA _ H).
Defined.
Definition native_raw_normal_valid_dec C T (HW : WfCtx C) (HN : ContractNormal T) :
 {ValidTarget C T}+{~ValidTarget C T}.
Proof.
 destruct (parse_normal T) as [f|] eqn:E.
 - destruct (native_tm_eq_dec T (normal_expr_tm f)) as [EF|EF].
   + subst T; exact (native_normal_valid_dec f C HW HN).
   + right; intros [r HT]; apply EF.
     destruct (typed_normal_encoding _ _ _ HT HN) as [g Eg].
     rewrite Eg,parse_normal_exact in E; inversion E; subst g; exact Eg.
 - right; intros [r HT]; destruct (typed_normal_encoding _ _ _ HT HN) as [g Eg].
   rewrite Eg,parse_normal_exact in E; discriminate.
Defined.
Definition native_raw_normal_both_dec C M T (HW:WfCtx C)
    (HM:ContractNormal M) (HT:ContractNormal T) : {HasType C M T}+{~HasType C M T}.
Proof.
 destruct (native_raw_normal_valid_dec C T HW HT) as [HV|HV].
 - exact (native_raw_normal_check_dec C M T HV HM).
 - right; intro H; apply HV; exact (valid_target_of_typing _ _ _ H).
Defined.
Print Assumptions native_raw_normal_valid_dec.
Print Assumptions native_raw_normal_both_dec.

