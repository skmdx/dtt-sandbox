(** Certified checking of universe/variable/product formation. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageDecision NativeConversionDecision
 NativeSNFull NativeStrictReduction NativeStageValuation NativeStageWeakening NativeLookupValidity
 NativeCumulativity NativeUniverseCanonicity
 NativeStageSlice NativeTypingScopeTransfer NativeTypingInversion NativeCanonicity NativeCanonicityShapes NativePiInversion Canonicity.
Import ListNotations Algebraic.
Local Open Scope nat_scope.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma form_univ_raw s : raw_wf (univ s).
Proof.
 destruct s as [[n|[x|i]] off]; [exists 0,0; reflexivity|exists 0,0; reflexivity|].
 exists (S i),0; change (i <? S i = true); apply Nat.ltb_lt; lia.
Qed.
Lemma form_univ_cumul C s t :
 StageLe C s t -> Cumul C (univ s) (univ t).
Proof.
 intro H; right; exists s,t. split; [apply raw_conv_refl_native,form_univ_raw|].
 split; [exact H|apply raw_conv_refl_native,form_univ_raw].
Qed.
Lemma form_univ_cumul_inv C s t :
 StageWf C s -> Cumul C (univ s) (univ t) -> StageLe C s t.
Proof.
 intros Hs H. destruct (cumul_universe_rank raw_confluence C _ _ s H Hs (steps_refl _)) as [r [HL HR]].
 apply steps_universe in HR; inversion HR; subst; exact HL.
Qed.
Lemma form_univ_typed C s : WfCtx C -> StageWf C s -> HasType C (univ s) (univ (mkStage (base s) (S (offset s)))).
Proof.
 intros HW HS; apply h_head; [exact HW|]. exists (mkStage (base s) (S (offset s))); split; [|reflexivity].
 split; [exact HS|split; [destruct s; exact HS|]].
 intros F B HV; destruct s as [[n|[x|i]] off]; unfold eval_stage,ord_lt,ord_le,ord_add,ord_lim; simpl; lia.
Qed.
Lemma form_raise C M s t :
 WfCtx C -> HasType C M (univ s) -> StageLe C s t -> HasType C M (univ t).
Proof.
 intros HW HM HL.
 exact (ty_cumul C M _ _ _ HM (form_univ_cumul _ _ _ HL) (form_univ_typed C t HW (proj1 (proj2 HL)))).
Qed.
Lemma form_pi_rank C M T :
 HasType C M T -> forall d B, M=domain_cell Pi d |>> B ->
 exists sd r, Check C d (inl sd) /\ StageLe C sd r /\
 HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ r)) /\ Cumul C (univ r) T.
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros dnew Bnew Epi.
 - destruct Bnew; discriminate.
 - apply prepend_inj in Epi as [Ec _]; destruct d,dnew; discriminate.
 - apply prepend_inj in Epi as [Ec EB]. apply domain_cell_inj in Ec; subst. exists s_dom,s.
   split; [assumption|split; [assumption|split; [assumption|]]].
   left; apply raw_conv_refl_native,form_univ_raw.
 - apply prepend_inj in Epi as [Ec _]; destruct dnew; discriminate.
 - apply prepend_inj in Epi as [Ec _]; destruct dnew; discriminate.
 - destruct (IHHasType1 dnew Bnew Epi) as [sd [r [HD [HL [HB HC]]]]].
   exists sd,r; split; [exact HD|split; [exact HL|split; [exact HB|]]]. eapply cumul_trans_native; eauto.
Qed.
Lemma form_lift_zero s : lift Stage 0 0 (univ s)=univ s.
Proof. change (univ (lift_stage 0 0 s)=univ s); now rewrite lift_stage_amount_zero. Qed.
Lemma form_pi_at C d B s :
 WfCtx C -> HasType C (domain_cell Pi d |>> B) (univ s) ->
 exists sd, Check C d (inl sd) /\ StageLe C sd s /\
 HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)).
Proof.
 intros HW H.
 destruct (form_pi_rank _ _ _ H _ _ eq_refl) as [sd [r [HD [HL [HB HC]]]]].
 pose proof (form_univ_cumul_inv C r s (proj1 (proj2 HL)) HC) as Hrs.
 pose proof (stage_le_trans_native C sd r s HL Hrs) as Hds.
 exists sd; split; [exact HD|split; [exact Hds|]].
 assert (HW' : WfCtx (push_local d C)) by (eapply ctx_local; eauto).
 destruct d as [d|A].
 - change (HasType (push_local (StageDomain d) C) B (univ (lift_stage 1 0 s))).
   change (HasType (push_local (StageDomain d) C) B (univ (lift_stage 1 0 r))) in HB.
   eapply form_raise; [exact HW'|exact HB|].
   exact (stage_le_stageweak 0 C _ r s (stageweak_here C d) Hrs).
 - cbn [domain_delta] in *; rewrite form_lift_zero in HB |- *.
   eapply form_raise; eauto.
Qed.
Lemma form_pi_term_iff C A B s :
 WfCtx C -> StageWf C s ->
 (HasType C (domain_cell Pi (TermDomain A) |>> B) (univ s) <->
 HasType C A (univ s) /\ HasType (push_local (TermDomain A) C) B (univ s)).
Proof.
 intros HW Hs; split.
 - intro H. destruct (form_pi_at _ _ _ _ HW H) as [sd [HD [HL HB]]].
   split; [|cbn [domain_delta] in HB; now rewrite form_lift_zero in HB].
   inversion HD; subst. eapply form_raise; eauto.
 - intros [HA HB]. apply (h_pi C (TermDomain A) B s s).
   + apply check_tm; exact HA.
   + apply stage_le_refl; exact Hs.
   + cbn [domain_delta]; now rewrite form_lift_zero.
Qed.
Lemma form_pi_stage_iff C d B s :
 WfCtx C ->
 (HasType C (domain_cell Pi (StageDomain d) |>> B) (univ s) <->
 Inhabited C d /\ StageLe C (upper d) s /\
 HasType (push_local (StageDomain d) C) B (univ (lift_stage 1 0 s))).
Proof.
 intros HW; split.
 - intro H. destruct (form_pi_at _ _ _ _ HW H) as [sd [HD [HL HB]]].
   inversion HD; subst. match goal with Hc : StageCheck _ _ _ |- _ => destruct Hc as [-> Hinh] end.
   auto.
 - intros [HD [HL HB]]. apply (h_pi C (StageDomain d) B (upper d) s).
   + apply check_stg; [exact HW|split; auto].
   + exact HL.
   + exact HB.
Qed.

Lemma form_head_inv C M T :
 HasType C M T -> forall hd, M=Node [] hd ->
 exists A, HeadType C hd A /\ Cumul C A T.
Proof.
 intro H; induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros hdnew Eh.
 - inversion Eh; subst. exists T; split; [exact h|left].
   apply raw_conv_refl_native. exact (proj2 (native_typing_raw_wf _ _ _ (h_head C hdnew T w h))).
 - destruct M; discriminate.
 - destruct B; discriminate.
 - destruct M; discriminate.
 - destruct E; discriminate.
 - destruct (IHHasType1 hdnew Eh) as [A0 [HA HC]].
   exists A0; split; [exact HA|eapply cumul_trans_native; eauto].
Qed.
Definition form_lookup (C : Context) (v : Ref) : option tm :=
 match v with FVar x => if Z.ltb 0 (d_diff (next_free (terms C)) x)
                      then lookup_free (free_decls (terms C)) x else None
 | BVar i => lookup_local (lift Term 1 0) (local_decls (terms C)) i end.
Lemma form_lookup_spec C v A :
 form_lookup C v = Some A <-> HeadType C (TermCoord v) A.
Proof.
 destruct v as [x|i]; simpl; [|tauto].
 unfold d_lt; destruct (Z.ltb 0 (d_diff (next_free (terms C)) x)) eqn:E.
 - apply Z.ltb_lt in E; tauto.
 - apply Z.ltb_ge in E. split; [discriminate|intros [H _]; lia].
Qed.
Lemma form_var_iff C v A T s :
 WfCtx C -> HasType C T (univ s) -> form_lookup C v=Some A ->
 (HasType C (var v) T <-> Cumul C A T).
Proof.
 intros HW HT HL. split.
 - intro HM. destruct (form_head_inv _ _ _ HM _ eq_refl) as [B [HB HC]].
   apply form_lookup_spec in HB; rewrite HL in HB; inversion HB; subst; exact HC.
 - intro HC. apply (ty_cumul C (var v) A T s); [apply h_head; [exact HW|exact (proj1 (form_lookup_spec C v A) HL)]|exact HC|exact HT].
Qed.
Lemma form_var_lookup_raw C v A :
 WfCtx C -> form_lookup C v=Some A -> raw_wf A.
Proof. intros HW HL; apply form_lookup_spec in HL. exact (proj2 (native_typing_raw_wf _ _ _ (h_head C (TermCoord v) A HW HL))). Qed.
Lemma form_var_lookup_sn C v A :
 WfCtx C -> form_lookup C v=Some A -> ContractSN A.
Proof.
 intros HW HL. apply form_lookup_spec in HL.
 destruct (lookup_validity native_stage_weakening_here C v A HW HL) as [s HT].
 eapply native_strong_normalization; exact HT.
Qed.
Definition form_var_dec C v T s (HW : WfCtx C) (HT : HasType C T (univ s)) :
 {HasType C (var v) T}+{~HasType C (var v) T}.
Proof.
 destruct (form_lookup C v) as [A|] eqn:E.
 - destruct (native_cumul_dec_sn C A T (native_stage_le_dec C)
   (form_var_lookup_raw C v A HW E) (proj1 (native_typing_raw_wf _ _ _ HT))
   (form_var_lookup_sn C v A HW E) (native_strong_normalization _ _ _ HT)) as [H|H].
   + left; now apply (proj2 (form_var_iff _ _ _ _ _ HW HT E)).
   + right; intro HM; apply H; now apply (proj1 (form_var_iff _ _ _ _ _ HW HT E)).
 - right; intro HM. destruct (form_head_inv _ _ _ HM _ eq_refl) as [A [HA _]].
   apply form_lookup_spec in HA; congruence.
Defined.
Lemma form_univ_iff C s t : WfCtx C ->
 (HasType C (univ s) (univ t) <-> StageLt C s t).
Proof.
 intro HW; split.
 - intro H. destruct (universe_typing_rank raw_confluence _ _ _ H s eq_refl) as [r [HL HR]].
   apply steps_universe in HR; inversion HR; subst; exact HL.
 - intro HL; apply h_head; [exact HW|]. exists t; auto.
Qed.
Definition form_univ_dec C s t (HW:WfCtx C) :
 {HasType C (univ s) (univ t)}+{~HasType C (univ s) (univ t)}.
Proof.
 destruct (native_stage_lt_dec C s t) as [H|H].
 - left; now apply (proj2 (form_univ_iff _ _ _ HW)).
 - right; intro HT; apply H; now apply (proj1 (form_univ_iff _ _ _ HW)).
Defined.

Inductive Formation : Type :=
 | FUniverse (s:StageExpr) | FVariable (v:Ref)
 | FTermPi (A B:Formation) | FStagePi (d:StageDecl) (B:Formation).
Fixpoint formation_tm (f:Formation) : tm :=
 match f with
 | FUniverse s => univ s | FVariable v => var v
 | FTermPi A B => domain_cell Pi (TermDomain (formation_tm A)) |>> formation_tm B
 | FStagePi d B => domain_cell Pi (StageDomain d) |>> formation_tm B
 end.

Fixpoint native_formation_dec (f : Formation) C s (HW : WfCtx C) (Hs : StageWf C s) {struct f} :
 {HasType C (formation_tm f) (univ s)}+{~HasType C (formation_tm f) (univ s)}.
Proof.
 destruct f as [t|v|A B|d B]; cbn [formation_tm].
 - apply form_univ_dec; exact HW.
 - exact (form_var_dec C v (univ s) _ HW (form_univ_typed C s HW Hs)).
 - destruct (native_formation_dec A C s HW Hs) as [HA|HA].
   + assert (HC : Check C (TermDomain (formation_tm A)) (inl s)) by (exact (check_tm C (formation_tm A) (inl s) HA)).
     pose proof (ctx_local C _ _ HW HC) as HW'.
     assert (Hs' : StageWf (push_local (TermDomain (formation_tm A)) C) s) by exact Hs.
     destruct (native_formation_dec B _ s HW' Hs') as [HB|HB].
     * left; apply (proj2 (form_pi_term_iff _ _ _ _ HW Hs)); auto.
     * right; intro HT; apply HB; exact (proj2 (proj1 (form_pi_term_iff _ _ _ _ HW Hs) HT)).
   + right; intro HT; apply HA; exact (proj1 (proj1 (form_pi_term_iff _ _ _ _ HW Hs) HT)).
 - destruct (native_inhabited_dec C d) as [HD|HD].
   + destruct (native_stage_le_dec C (upper d) s) as [HL|HL].
     * assert (HC : Check C (StageDomain d) (inl (upper d))) by (apply check_stg; [exact HW|split; auto]).
       pose proof (ctx_local C _ _ HW HC) as HW'.
       pose proof (stage_wf_push_stage_lift C d s Hs) as Hs'.
       destruct (native_formation_dec B _ _ HW' Hs') as [HB|HB].
       -- left; apply (proj2 (form_pi_stage_iff _ _ _ _ HW)); auto.
       -- right; intro HT; apply HB; exact (proj2 (proj2 (proj1 (form_pi_stage_iff _ _ _ _ HW) HT))).
     * right; intro HT; apply HL; exact (proj1 (proj2 (proj1 (form_pi_stage_iff _ _ _ _ HW) HT))).
   + right; intro HT; apply HD; exact (proj1 (proj1 (form_pi_stage_iff _ _ _ _ HW) HT)).
Defined.
Print Assumptions native_formation_dec.

From VTape Require Import NativeSubjectReduction NativeTypeValidityBounds NativeTypeValidity
 NativeSNRules NativeSNInterpretation NativeContractEnumeration.
Definition native_formation_univ_dec f C s (HW : WfCtx C) :
 {HasType C (formation_tm f) (univ s)}+{~HasType C (formation_tm f) (univ s)}.
Proof.
 destruct (native_stage_wf_dec C s) as [Hs|Hs]; [exact (native_formation_dec f C s HW Hs)|].
 right; intro HT; apply Hs.
 destruct (native_type_validity_proven C _ _ HT) as [t HU].
 exact (univ_expr_wf C s _ HU).
Defined.
Definition formation_nonvar f : bool :=
 match f with FVariable _ => false | _ => true end.
Lemma formation_nonvar_reduces f C T :
 formation_nonvar f=true -> HasType C (formation_tm f) T ->
 exists t, Steps T (univ t).
Proof.
 destruct f as [s|v|A B|d B]; cbn [formation_nonvar formation_tm]; intros H HT; try discriminate.
 - destruct (universe_typing_rank raw_confluence _ _ _ HT s eq_refl) as [t [_ HS]]; eauto.
 - destruct (form_pi_rank _ _ _ HT _ _ eq_refl) as [sd [r [HD [HL [HB HC]]]]].
   destruct (cumul_universe_rank raw_confluence C _ _ r HC (proj1 (proj2 HL)) (steps_refl _)) as [t [_ HS]]; eauto.
 - destruct (form_pi_rank _ _ _ HT _ _ eq_refl) as [sd [r [HD [HL [HB HC]]]]].
   destruct (cumul_universe_rank raw_confluence C _ _ r HC (proj1 (proj2 HL)) (steps_refl _)) as [t [_ HS]]; eauto.
Qed.
Lemma form_nf_univ_necessary f C T U :
 formation_nonvar f=true -> raw_wf T -> Steps T U -> ContractNormal U ->
 HasType C (formation_tm f) T -> exists t, U=univ t.
Proof.
 intros HF HR HS HN HT.
 destruct (formation_nonvar_reduces _ _ _ HF HT) as [t Hstep].
 destruct (raw_confluence _ _ _ HR HS Hstep) as [W [H1 H2]].
 apply (contract_normal_steps_identity _ _ HN) in H1.
 apply steps_universe in H2.
 exists t; congruence.
Qed.
Definition native_nonvar_formation_dec f C T r
    (HF : formation_nonvar f=true) (HT : HasType C T (univ r)) :
 {HasType C (formation_tm f) T}+{~HasType C (formation_tm f) T}.
Proof.
 pose proof (typing_context_wf C _ _ HT) as HW.
 pose proof (proj1 (native_typing_raw_wf _ _ _ HT)) as HR.
 destruct (native_normalize_acc T (native_strong_normalization _ _ _ HT)) as [U [HS HN]].
 pose proof (contract_steps_parallel _ _ HR HS) as HP.
 pose proof (native_contract_subject_reduction_steps _ _ _ _ HT HS) as HU.
 destruct (native_as_universe U) as [s|] eqn:E.
 - assert (EU : U=univ s) by now apply native_as_universe_exact.
   subst U. pose proof (univ_expr_wf C s _ HU) as Hs.
   assert (HC : Conv T (univ s)).
   { repeat split; auto using form_univ_raw. exists (univ s); auto using form_univ_raw,steps_refl. }
   destruct (native_formation_dec f C s HW Hs) as [HM|HM].
   + left. exact (ty_cumul C _ _ _ r HM (or_introl (native_dec_conv_sym _ _ HC)) HT).
   + right; intro H; apply HM. exact (ty_cumul C _ _ _ r H (or_introl HC) HU).
 - right; intro HM. destruct (form_nf_univ_necessary _ _ _ _ HF HR HP HN HM) as [s EU].
   rewrite EU in E; discriminate.
Defined.
Definition native_formation_target_dec f C T r (HT : HasType C T (univ r)) :
 {HasType C (formation_tm f) T}+{~HasType C (formation_tm f) T}.
Proof.
 destruct f as [s|v|A B|d B].
 - exact (native_nonvar_formation_dec (FUniverse s) C T r eq_refl HT).
 - exact (form_var_dec C v T r (typing_context_wf C _ _ HT) HT).
 - exact (native_nonvar_formation_dec (FTermPi A B) C T r eq_refl HT).
 - exact (native_nonvar_formation_dec (FStagePi d B) C T r eq_refl HT).
Defined.
Print Assumptions native_formation_univ_dec.
Print Assumptions native_formation_target_dec.

From VTape Require Import NativeKernelEquivalence NativeSemanticElimination NativeCanonicityProgress.
Definition normal_as_pi (T : tm) : option (Domain*tm) :=
 match T with Node (c::cs) hd =>
   match shape c with Positive _ Pi => option_map (fun d => (d,Node cs hd)) (as_domain c) | _=>None end
 | _=>None end.
Lemma as_domain_cell_exact r d : as_domain (domain_cell r d)=Some d.
Proof.
 destruct d as [[lim up lows]|A]; [|reflexivity].
 cbn [domain_cell cell_stage as_domain shape args map as_stage bind_opt].
 assert (E: forall ss, map_opt as_stage (map stage ss)=Some ss).
 { induction ss; simpl; auto. now rewrite IHss. }
 now rewrite E.
Qed.
Lemma normal_as_pi_sound T d B :
 normal_as_pi T=Some (d,B) -> T=domain_cell Pi d |>> B.
Proof.
 destruct T as [[|c cs] hd]; [discriminate|].
 unfold normal_as_pi; destruct (shape c) as [mode|b [|]|a] eqn:E; try discriminate.
 destruct (as_domain c) as [e|] eqn:ED; [|discriminate].
 intro H; inversion H; subst e B.
 pose proof (as_domain_sound c d ED) as HC; rewrite E in HC; cbn [role] in HC.
 now rewrite HC.
Qed.
Lemma normal_as_pi_complete d B :
 normal_as_pi (domain_cell Pi d |>> B)=Some (d,B).
Proof.
 destruct B; cbn [prepend normal_as_pi].
 rewrite as_domain_cell_exact. destruct d; reflexivity.
Qed.
Lemma domain_normal_tail r d B :
 ContractNormal (domain_cell r d |>> B) -> ContractNormal B.
Proof. intros H U HS; eapply H; apply contract1_tail; exact HS. Qed.
Definition DomainNormal (d:Domain) : Prop :=
 match d with TermDomain A => ContractNormal A | _ => True end.
Lemma domain_normal_intro r d B :
 ContractNormal (domain_cell r d |>> B) -> DomainNormal d.
Proof.
 destruct d as [d|A]; [exact (fun _=>I)|].
 intros H U HS; apply (H (cell_term r U |>> B)).
 exact (contract1_arg (Positive Trm r) [] [] A U B HS).
Qed.
Lemma domain_normal_conv_eq d e :
 DomainNormal d -> DomainNormal e -> DomainConv d e -> d=e.
Proof.
 destruct d as [d|A], e as [e|B]; cbn [DomainNormal DomainConv]; intros H H' HC; try contradiction.
 - now subst.
 - destruct HC as [_ [_ [W [_ [HA HB]]]]].
   apply (contract_normal_steps_identity _ _ H) in HA.
   apply (contract_normal_steps_identity _ _ H') in HB; congruence.
Qed.
Definition formation_body_rank d r := lift_stage (domain_delta d) 0 r.
Lemma typed_pi_body_rank C d B r :
 HasType C (domain_cell Pi d |>> B) (univ r) ->
 HasType (push_local d C) B (univ (formation_body_rank d r)).
Proof.
 intro HT; destruct (form_pi_at _ _ _ _ (typing_context_wf _ _ _ HT) HT) as [sd [_ [_ HB]]].
 destruct d; exact HB.
Qed.
Lemma lambda_same_domain_iff C d M B r :
 HasType C (domain_cell Pi d |>> B) (univ r) ->
 (HasType C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B) <->
 HasType (push_local d C) M B).
Proof.
 intro HT; split.
 - intro HM. destruct (lambda_intro_proven _ _ _ _ HM) as [B0 [sd [sc [HD [HB [HN HC]]]]]].
   apply pi_conv_injective in HC as [_ HC].
   exact (ty_cumul _ _ _ _ _ HN (or_introl HC) (typed_pi_body_rank _ _ _ _ HT)).
 - intro HM. destruct (form_pi_at _ _ _ _ (typing_context_wf _ _ _ HT) HT) as [sd [HD [_ HB]]].
   apply (h_lam C d M B sd (formation_body_rank d r)); [exact HD|destruct d; exact HB|exact HM].
Qed.
Lemma lambda_norm_domain_necessary C d M T e B :
 DomainNormal d -> ContractNormal (domain_cell Pi e |>> B) ->
 Steps T (domain_cell Pi e |>> B) -> HasType C (domain_cell Lambda d |>> M) T -> d=e.
Proof.
 intros HN Hpi HS HT.
 destruct (lambda_intro_proven _ _ _ _ HT) as [B0 [sd [sc [HD [HB [HM HC]]]]]].
 destruct HC as [HR [HTR [W [_ [H1 H2]]]]].
 destruct (raw_confluence _ _ _ HTR H2 HS) as [V [H3 H4]].
 apply (contract_normal_steps_identity _ _ Hpi) in H4; subst V.
 assert (HC : Conv (domain_cell Pi d |>> B0) (domain_cell Pi e |>> B)).
 { assert (HPraw : raw_wf (domain_cell Pi e |>> B)) by exact (native_raw_steps _ _ HTR HS).
   split; [exact HR|split; [exact HPraw|]].
   exists (domain_cell Pi e |>> B); split; [exact HPraw|split; [eapply steps_append; eauto|constructor]]. }
 apply pi_conv_injective in HC as [HD' _].
 exact (domain_normal_conv_eq _ _ HN (domain_normal_intro _ _ _ Hpi) HD').
Qed.

Definition normal_domain_eq_dec (d e : Domain) : {d=e}+{d<>e}.
Proof.
 destruct (native_tm_eq_dec (domain_cell Pi d |>> univ (mkStage (Ordinal 0) 0))
                           (domain_cell Pi e |>> univ (mkStage (Ordinal 0) 0))) as [E|E].
 - left. apply prepend_inj in E as [EC _]; now apply domain_cell_inj in EC.
 - right; intro H; subst; contradiction.
Defined.
Lemma lambda_nf_pi C d M T U :
 Steps T U -> ContractNormal U -> HasType C (domain_cell Lambda d |>> M) T ->
 exists e B, U=domain_cell Pi e |>> B.
Proof.
 intros HS HN HT.
 destruct (lambda_intro_proven _ _ _ _ HT) as [B0 [sd [sc [HD [HB [HM HC]]]]]].
 destruct HC as [HR [HTR [W [_ [H1 H2]]]]].
 destruct (raw_confluence _ _ _ HTR H2 HS) as [V [H3 H4]].
 apply (contract_normal_steps_identity _ _ HN) in H4; subst V.
 destruct (steps_domain_pi_inv _ _ _ (steps_append _ _ _ H1 H3)) as [e [B [E _]]].
 exists e,B; exact E.
Qed.

Inductive CheckingExpr :=
 | CFormation (f:Formation)
 | CLambda (d:Domain) (body:CheckingExpr).
Fixpoint checking_tm f :=
 match f with CFormation F=>formation_tm F | CLambda d body=>domain_cell Lambda d |>> checking_tm body end.
Fixpoint native_normal_check_dec (f:CheckingExpr) C T r
  (HT:HasType C T (univ r)) (HNF:ContractNormal (checking_tm f)) {struct f} :
 {HasType C (checking_tm f) T}+{~HasType C (checking_tm f) T}.
Proof.
 destruct f as [F|d body]; cbn [checking_tm] in *.
 - exact (native_formation_target_dec F C T r HT).
 - pose proof (domain_normal_intro _ _ _ HNF) as HDN.
   pose proof (domain_normal_tail _ _ _ HNF) as HBN.
   pose proof (proj1 (native_typing_raw_wf _ _ _ HT)) as HR.
   destruct (native_normalize_acc T (native_strong_normalization _ _ _ HT)) as [U [HS HN]].
   pose proof (contract_steps_parallel _ _ HR HS) as HP.
   pose proof (native_contract_subject_reduction_steps _ _ _ _ HT HS) as HU.
   assert (HC : Conv T U).
   { assert (HUR : raw_wf U) by exact (native_raw_steps _ _ HR HP).
     repeat split; auto. exists U; auto using steps_refl. }
   destruct (normal_as_pi U) as [[e B]|] eqn:E.
   + apply normal_as_pi_sound in E. subst U.
     destruct (normal_domain_eq_dec d e) as [Ed|Ed].
     * subst e.
       pose proof (typed_pi_body_rank _ _ _ _ HU) as HB.
       destruct (native_normal_check_dec body _ _ _ HB HBN) as [HM|HM].
       -- left. eapply (ty_cumul C _ _ _ r); [|left; exact (native_dec_conv_sym _ _ HC)|exact HT].
          apply (proj2 (lambda_same_domain_iff _ _ _ _ _ HU)); exact HM.
       -- right; intro H; apply HM.
          apply (proj1 (lambda_same_domain_iff _ _ _ _ _ HU)).
          exact (ty_cumul C _ _ _ r H (or_introl HC) HU).
     * right; intro H; apply Ed; exact (lambda_norm_domain_necessary _ _ _ _ _ _ HDN HN HP H).
   + right; intro H. destruct (lambda_nf_pi _ _ _ _ _ HP HN H) as [e [B EU]].
     rewrite EU,normal_as_pi_complete in E; discriminate.
Defined.
Print Assumptions native_normal_check_dec.

