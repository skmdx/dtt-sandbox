(** Certified checking of universe/variable/product formation. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageDecision NativeConversionDecision NativeSNFull NativeStrictReduction NativeStageValuation NativeTermWeakening NativeLookupValidity NativeCumulativity NativeUniverseCanonicity NativeStageSlice NativeTypingScope NativeTypingInversion NativeCanonicity NativeCanonicityShapes NativePiInversion Canonicity.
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

From VTape Require Import NativeSubjectReduction NativeTypeValidity NativeSNRules NativeSNInterpretation NativeStrictReduction.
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
From VTape Require Import NativeCoherence NativeCanonicity.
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
From VTape Require Import NativeOpenSubCongruence NativeDirectSubjectReduction NativeLocalInstantiation.
Definition PrincipalType C M A := HasType C M A /\ forall T, HasType C M T -> Cumul C A T.
Lemma form_var_principal C v A :
 WfCtx C -> form_lookup C v=Some A -> PrincipalType C (var v) A.
Proof.
 intros HW HL. split.
 - apply h_head; [exact HW|exact (proj1 (form_lookup_spec C v A) HL)].
 - intros T HT. destruct (form_head_inv _ _ _ HT (TermCoord v) eq_refl) as [B [HB HC]].
   apply form_lookup_spec in HB; rewrite HL in HB; inversion HB; subst; exact HC.
Qed.
Lemma principal_conv_replace C M A B r :
 PrincipalType C M A -> Conv A B -> HasType C B (univ r) -> PrincipalType C M B.
Proof.
 intros [HM HP] HC HB. split.
 - exact (ty_cumul C _ _ _ _ HM (or_introl HC) HB).
 - intros T HT; eapply cumul_trans_native; [left; exact (native_dec_conv_sym _ _ HC)|apply HP; exact HT].
Qed.
Lemma form_app_inv_cumul C M T :
 HasType C M T -> forall a P F, M=cell_apply a P |>> F ->
 exists d B R, domain_axis d=a /\ HasType C F (domain_cell Pi d |>> B) /\
 Check C d (inr P) /\ sub a P 0 B=Some R /\ Cumul C R T.
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros anew Pnew Fnew Eapp.
 - destruct Fnew; discriminate.
 - apply prepend_inj in Eapp as [Ec _]; destruct d; discriminate.
 - apply prepend_inj in Eapp as [Ec _]; destruct d; discriminate.
 - apply prepend_inj in Eapp as [Ec Em]. inversion Ec; subst.
   exists d,B,B'; split; [reflexivity|].
   split; [exact H|split; [exact c|split; [exact e|left]]].
   apply raw_conv_refl_native. exact (proj2 (native_typing_raw_wf _ _ _ (h_elim C d Pnew Fnew B B' H c e))).
 - apply prepend_inj in Eapp as [Ec _]; discriminate.
 - destruct (IHHasType1 anew Pnew Fnew Eapp) as [d [B0 [R [Ea [HF [HP [HE HR]]]]]]].
   exists d,B0,R; split; [exact Ea|split; [exact HF|split; [exact HP|split; [exact HE|]]]].
   eapply cumul_trans_native; eauto.
Qed.
Lemma principal_application C F d B P R :
 PrincipalType C F (domain_cell Pi d |>> B) ->
 Check C d (inr P) -> sub (domain_axis d) P 0 B=Some R ->
 PrincipalType C (cell_apply (domain_axis d) P |>> F) R.
Proof.
 intros [HF HP] Harg Hsub. split; [exact (h_elim C d P F B R HF Harg Hsub)|].
 intros T HT.
 destruct (form_app_inv_cumul _ _ _ HT _ _ _ eq_refl) as [e [B0 [R0 [Ea [HF0 [HP0 [HE HR]]]]]]].
 pose proof (HP _ HF0) as HC.
 apply pi_cumul_injective in HC as [_ HB].
 eapply cumul_trans_native; [left|exact HR].
 exact (open_sub_conv_general _ _ _ _ _ _ _ (check_scoped_image _ _ _ Harg) HB Hsub HE).
Qed.

Definition NeutralResult C M := ({A : tm | PrincipalType C M A} + {forall T, ~HasType C M T})%type.
Lemma typed_type_sn C M A : HasType C M A -> ContractSN A.
Proof. intro HM; destruct (native_type_validity_proven _ _ _ HM) as [r HA]. eapply native_strong_normalization; exact HA. Qed.
Lemma principal_normalize C M A U :
 PrincipalType C M A -> ContractSteps A U -> PrincipalType C M U.
Proof.
 intros [HM HP] HS. pose proof (proj2 (native_typing_raw_wf _ _ _ HM)) as HR.
 pose proof (contract_steps_parallel _ _ HR HS) as Hstep.
 assert (HC : Conv A U).
 { assert (HUR : raw_wf U) by exact (native_raw_steps _ _ HR Hstep).
   repeat split; auto. exists U; auto using steps_refl. }
 destruct (native_type_validity_proven _ _ _ HM) as [r HA].
 apply (principal_conv_replace C M A U r (conj HM HP) HC).
 exact (native_contract_subject_reduction_steps _ _ _ _ HA HS).
Qed.
Lemma cumul_to_pi_conv C A d B :
 Cumul C A (domain_cell Pi d |>> B) -> Conv A (domain_cell Pi d |>> B).
Proof.
 intros [HC|[s [t [_ [_ HC]]]]]; [exact HC|].
 exfalso; exact (conv_pi_univ _ t _ (pi_axis_domain d B) (native_dec_conv_sym _ _ HC)).
Qed.
Lemma principal_app_needs_pi C F U a P T :
 PrincipalType C F U -> ContractNormal U -> HasType C (cell_apply a P |>> F) T ->
 exists d B, U=domain_cell Pi d |>> B.
Proof.
 intros [HF HP] HN HT.
 destruct (form_app_inv_cumul _ _ _ HT _ _ _ eq_refl) as [d [B [R [Ea [HF' _]]]]].
 pose proof (cumul_to_pi_conv _ _ _ _ (HP _ HF')) as [_ [_ [W [_ [H1 H2]]]]].
 apply (contract_normal_steps_identity _ _ HN) in H1; subst W.
 destruct (steps_domain_pi_inv _ _ _ H2) as [e [B' [E _]]]; eauto.
Qed.
Lemma principal_app_domain_actual C F d B a P T :
 PrincipalType C F (domain_cell Pi d |>> B) -> HasType C (cell_apply a P |>> F) T ->
 domain_axis d=a /\ Check C d (inr P).
Proof.
 intros [HF HP] HT.
 destruct (form_app_inv_cumul _ _ _ HT _ _ _ eq_refl) as [e [B' [R [Ea [HF' [HP' [_ _]]]]]]].
 pose proof (pi_cumul_injective _ _ _ _ _ (HP _ HF')) as [HD HC].
 destruct d as [d|A],e as [e|A']; cbn [DomainConv domain_axis] in *; try contradiction.
 - subst e; split; assumption.
 - split; [exact Ea|].
   inversion HP'; subst. cbn [query_subject query_type] in *.
   apply check_tm. cbn [query_subject query_type].
   destruct (native_type_validity_proven _ _ _ HF) as [r HPi].
   destruct (pi_formation _ _ _ _ HPi) as [sd [s [Hcheck [_ _]]]].
   inversion Hcheck; subst; cbn [query_subject query_type] in *.
   eapply ty_cumul; [eassumption|left; exact (native_dec_conv_sym _ _ HD)|eassumption].
Qed.

Definition ValidTarget C T := exists r, HasType C T (univ r).
Lemma valid_target_raw C T : ValidTarget C T -> raw_wf T.
Proof. intros [r HT]; exact (proj1 (native_typing_raw_wf _ _ _ HT)). Qed.
Lemma valid_target_sn C T : ValidTarget C T -> ContractSN T.
Proof. intros [r HT]; eapply native_strong_normalization; exact HT. Qed.
Lemma valid_target_ctx C T : ValidTarget C T -> WfCtx C.
Proof. intros [r HT]; eapply typing_context_wf; exact HT. Qed.
Lemma valid_target_reduce C T U : ValidTarget C T -> ContractSteps T U -> ValidTarget C U.
Proof. intros [r HT] HS; exists r; eapply native_contract_subject_reduction_steps; eauto. Qed.
Lemma valid_target_of_typing C M T : HasType C M T -> ValidTarget C T.
Proof. exact (native_type_validity_proven C M T). Qed.
Lemma valid_target_retype C M A T : ValidTarget C T -> Cumul C A T -> HasType C M A -> HasType C M T.
Proof. intros [r HT] HC HM; exact (ty_cumul C M A T r HM HC HT). Qed.
Lemma valid_target_pi_body C d B :
 ValidTarget C (domain_cell Pi d |>> B) -> ValidTarget (push_local d C) B.
Proof. intros [r H]; exists (formation_body_rank d r); eapply typed_pi_body_rank; exact H. Qed.
Lemma valid_target_pi_domain C A B :
 ValidTarget C (domain_cell Pi (TermDomain A) |>> B) -> ValidTarget C A.
Proof. intros [r H]. destruct (form_pi_at _ _ _ _ (typing_context_wf _ _ _ H) H) as [sd [HC [_ _]]].
 inversion HC; subst; exists sd; assumption. Qed.
Lemma valid_target_univ_stage C s : ValidTarget C (univ s) -> StageWf C s.
Proof. intros [r HT]; eapply univ_expr_wf; exact HT. Qed.
Lemma valid_target_contract_conv C T U : ValidTarget C T -> ContractSteps T U -> Conv T U.
Proof.
 intros HT HS. pose proof (valid_target_raw _ _ HT) as HR.
 pose proof (contract_steps_parallel _ _ HR HS) as Hstep.
 assert (HUR:raw_wf U) by exact (native_raw_steps _ _ HR Hstep).
 repeat split; auto. exists U; auto using steps_refl.
Qed.
(** Avoid inspecting the accessibility proof for a target that is
    already normal. In particular the historical formation checker still
    computes on literal universe targets without forcing an opaque SN proof. *)
Definition normalize_if_needed M (H:ContractSN M) :
 {N : tm | ContractSteps M N /\ ContractNormal N}.
Proof.
 destruct (contract_successors M) as [|U us] eqn:E.
 - exists M; split; [constructor|].
   intros u Hu; apply contract_successors_complete in Hu; rewrite E in Hu; exact Hu.
 - exact (native_normalize_acc M H).
Defined.
(** A single normalization certificate supplies both the reduced valid
    target and the conversion used by every checking case. *)
Definition normalize_valid_target C T (HT : ValidTarget C T) :
 {U : tm | Steps T U /\ ContractNormal U /\ ValidTarget C U /\ Conv T U}.
Proof.
 destruct (normalize_if_needed T (valid_target_sn _ _ HT)) as [U [HS HN]].
 exists U; split; [eapply contract_steps_parallel; [eapply valid_target_raw; exact HT|exact HS]|].
 split; [exact HN|split; eauto using
   valid_target_reduce,valid_target_contract_conv].
Defined.
Definition normalize_principal C M A (HA : PrincipalType C M A) :
 {U : tm | ContractNormal U /\ PrincipalType C M U}.
Proof.
 destruct (normalize_if_needed A (typed_type_sn _ _ _ (proj1 HA))) as [U [HS HN]].
 exists U; split; [exact HN|eapply principal_normalize; eauto].
Defined.
Definition principal_check_dec C M A T (HA : PrincipalType C M A) (HT : ValidTarget C T) :
 {HasType C M T}+{~HasType C M T}.
Proof.
 destruct HA as [HM HP].
 destruct (native_cumul_dec_sn C A T (native_stage_le_dec C)
   (proj2 (native_typing_raw_wf _ _ _ HM)) (valid_target_raw _ _ HT)
   (typed_type_sn _ _ _ HM) (valid_target_sn _ _ HT)) as [HC|HC].
 - left; exact (valid_target_retype _ _ _ _ HT HC HM).
 - right; intro H; apply HC; exact (HP _ H).
Defined.
(** Return a computational view of an actual universe head; the positive
    branch carries reflexivity rather than a cast through an opaque proof. *)
Definition inspect_universe (U:tm) :
 {s : StageExpr | U=univ s}+{forall s, U<>univ s}.
Proof.
 destruct U as [[|c cs] [[|] s|v]]; try solve [right; intros t H; discriminate].
 left; exists s; reflexivity.
Defined.
(** The universe case is the only formation leaf that is not neutral.
    All products and lambda bodies are checked by the general recursion below. *)
Definition valid_universe_check_dec s C T (HT : ValidTarget C T) :
 {HasType C (univ s) T}+{~HasType C (univ s) T}.
Proof.
 pose proof (valid_target_ctx _ _ HT) as HW.
 pose proof (valid_target_raw _ _ HT) as HR.
 destruct (normalize_valid_target C T HT) as [U [HP [HN [HU HC]]]].
 destruct (inspect_universe U) as [[t ->]|E].
 -
   destruct (form_univ_dec C s t HW) as [HM|HM].
   + left; exact (valid_target_retype _ _ _ _ HT (or_introl (native_dec_conv_sym _ _ HC)) HM).
   + right; intro H; apply HM; exact (valid_target_retype _ _ _ _ HU (or_introl HC) H).
 - right; intro HM; destruct (form_nf_univ_necessary (FUniverse s) C T U eq_refl HR HP HN HM) as [t EU].
   exact (E t EU).
Defined.
Lemma valid_lambda_same_domain C d M B :
 ValidTarget C (domain_cell Pi d |>> B) ->
 (HasType C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B) <->
 HasType (push_local d C) M B).
Proof. intros [r HT]; exact (lambda_same_domain_iff _ _ _ _ _ HT). Qed.
Lemma valid_target_univ C s : WfCtx C -> StageWf C s -> ValidTarget C (univ s).
Proof. intros HW Hs; eexists; exact (form_univ_typed C s HW Hs). Qed.

(** Normal syntax with neutral variable-headed spines. *)
Inductive NormalExpr : Type :=
 | NUniverse (s:StageExpr)
 | NTermPi (A B:NormalExpr)
 | NStagePi (d:StageDecl) (B:NormalExpr)
 | NLambda (d:Domain) (body:NormalExpr)
 | NNeutral (n:NeutralExpr)
with NeutralExpr : Type :=
 | NeVar (v:Ref)
 | NeTermApp (f:NeutralExpr) (p:NormalExpr)
 | NeStageApp (f:NeutralExpr) (s:StageExpr).
Fixpoint normal_expr_tm f :=
 match f with
 | NUniverse s=>univ s
 | NTermPi A B=>domain_cell Pi (TermDomain (normal_expr_tm A)) |>> normal_expr_tm B
 | NStagePi d B=>domain_cell Pi (StageDomain d) |>> normal_expr_tm B
 | NLambda d body=>domain_cell Lambda d |>> normal_expr_tm body
 | NNeutral n=>neutral_expr_tm n
 end
with neutral_expr_tm n :=
 match n with
 | NeVar v=>var v
 | NeTermApp f p=>cell_apply Term (normal_expr_tm p) |>> neutral_expr_tm f
 | NeStageApp f s=>cell_apply Stage (stage s) |>> neutral_expr_tm f
 end.

Lemma normal_app_tail a P F :
 ContractNormal (cell_apply a P |>> F) -> ContractNormal F.
Proof. intros H U HS; eapply H; apply contract1_tail; exact HS. Qed.
Lemma normal_app_arg a P F :
 ContractNormal (cell_apply a P |>> F) -> ContractNormal P.
Proof. intros H U HS; apply (H (cell_apply a U |>> F)).
 exact (contract1_arg (Negative a) [] [] P U F HS). Qed.
Lemma normal_pi_nf_univ C d B T U :
 Steps T U -> ContractNormal U -> HasType C (domain_cell Pi d |>> B) T ->
 exists s, U=univ s.
Proof.
 intros HS HN HT.
 destruct (form_pi_rank _ _ _ HT _ _ eq_refl) as [sd [r [HD [HL [HB HC]]]]].
 destruct (cumul_universe_rank raw_confluence C _ _ r HC (proj1 (proj2 HL)) (steps_refl _)) as [s [_ Hstep]].
 destruct (raw_confluence _ _ _ (proj2 (native_typing_raw_wf _ _ _ HT)) HS Hstep) as [W [H1 H2]].
 apply (contract_normal_steps_identity _ _ HN) in H1; apply steps_universe in H2; exists s; congruence.
Qed.
Lemma principal_app_sub_total C F d B P :
 PrincipalType C F (domain_cell Pi d |>> B) -> Check C d (inr P) ->
 exists R, sub (domain_axis d) P 0 B=Some R.
Proof.
 intros [HF _] HP.
 pose proof (proj2 (native_typing_raw_wf _ _ _ HF)) as HR.
 apply raw_pi_parts in HR as [HBR _].
 destruct (native_sub_cutoff_total _ _ 0 B (scoped_image_image _ _ (check_scoped_image _ _ _ HP)) (raw_wf_structural _ HBR)) as [R [E _]]; eauto.
Qed.
Definition principal_finish_app C F d B P
   (HF : PrincipalType C F (domain_cell Pi d |>> B)) (HP : Check C d (inr P)) :
 NeutralResult C (cell_apply (domain_axis d) P |>> F).
Proof.
 destruct (sub (domain_axis d) P 0 B) as [R|] eqn:E.
 - left; exists R; exact (principal_application _ _ _ _ _ _ HF HP E).
 - right; intros T HT. destruct (principal_app_sub_total _ _ _ _ _ HF HP) as [R ER]; congruence.
Defined.

(** Application synthesis is independent of the binder axis. Only the
    check of a concrete argument is supplied by the recursive caller. *)
Definition neutral_apply_check C F a P (HF : NeutralResult C F)
  (check_arg : forall d B, PrincipalType C F (domain_cell Pi d |>> B) ->
   domain_axis d=a -> {Check C d (inr P)}+{~Check C d (inr P)}) :
 NeutralResult C (cell_apply a P |>> F).
Proof.
 destruct HF as [[A HA]|HA].
 - destruct (normalize_principal _ _ _ HA) as [U [HN HU]].
   destruct (normal_as_pi U) as [[d B]|] eqn:E.
   + apply normal_as_pi_sound in E; subst U.
     assert (axis_dec : forall b c:Axis, {b=c}+{b<>c}) by decide equality.
     destruct (axis_dec (domain_axis d) a) as [EA|EA].
     * destruct (check_arg d B HU EA) as [HP|HP].
       -- subst a. exact (principal_finish_app _ _ _ _ _ HU HP).
       -- right; intros T HT; apply HP.
          exact (proj2 (principal_app_domain_actual _ _ _ _ _ _ _ HU HT)).
     * right; intros T HT; apply EA.
       exact (proj1 (principal_app_domain_actual _ _ _ _ _ _ _ HU HT)).
   + right; intros T HT.
     destruct (principal_app_needs_pi _ _ _ _ _ _ HU HN HT) as [d [B EU]].
     rewrite EU,normal_as_pi_complete in E; discriminate.
 - right; intros T HT.
   destruct (form_app_inv_cumul _ _ _ HT _ _ _ eq_refl) as [d [B [R [_ [HF _]]]]].
   eapply HA; exact HF.
Defined.

Fixpoint native_normal_expr_dec f C T
    (HT : ValidTarget C T) (HNF : ContractNormal (normal_expr_tm f)) {struct f} :
  {HasType C (normal_expr_tm f) T}+{~HasType C (normal_expr_tm f) T}
with native_neutral_synth n C (HW : WfCtx C) (HNF : ContractNormal (neutral_expr_tm n)) {struct n} :
 NeutralResult C (neutral_expr_tm n).
Proof.
 - destruct f as [s|A B|d B|d body|n]; cbn [normal_expr_tm] in *.
   + exact (valid_universe_check_dec s C T HT).
   + pose proof (valid_target_ctx _ _ HT) as HW.
     destruct (normalize_valid_target C T HT) as [U [HP [HN [HU HC]]]].
     destruct (inspect_universe U) as [[s ->]|E].
     *
       pose proof (valid_target_univ_stage _ _ HU) as Hs.
       pose proof (domain_normal_intro _ _ _ HNF) as HNA.
       pose proof (domain_normal_tail _ _ _ HNF) as HNB.
       destruct (native_normal_expr_dec A C (univ s) HU HNA) as [HA|HA].
       -- assert (HD : Check C (TermDomain (normal_expr_tm A)) (inl s)) by exact (check_tm C _ (inl s) HA).
          pose proof (ctx_local C _ _ HW HD) as HW'.
          assert (HU' : ValidTarget (push_local (TermDomain (normal_expr_tm A)) C) (univ s)).
          { apply valid_target_univ; [exact HW'|exact Hs]. }
          destruct (native_normal_expr_dec B _ _ HU' HNB) as [HB|HB].
          ++ left; eapply valid_target_retype; [exact HT|left; exact (native_dec_conv_sym _ _ HC)|].
             exact (proj2 (form_pi_term_iff _ _ _ _ HW Hs) (conj HA HB)).
          ++ right; intro HM; apply HB. apply (proj2 (proj1 (form_pi_term_iff _ _ _ _ HW Hs) (valid_target_retype _ _ _ _ HU (or_introl HC) HM))).
       -- right; intro HM; apply HA. apply (proj1 (proj1 (form_pi_term_iff _ _ _ _ HW Hs) (valid_target_retype _ _ _ _ HU (or_introl HC) HM))).
     * right; intro HM; destruct (normal_pi_nf_univ _ _ _ _ _ HP HN HM) as [s EU].
       exact (E s EU).
   + pose proof (valid_target_ctx _ _ HT) as HW.
     destruct (normalize_valid_target C T HT) as [U [HP [HN [HU HC]]]].
     destruct (inspect_universe U) as [[s ->]|E].
     *
       pose proof (valid_target_univ_stage _ _ HU) as Hs.
       pose proof (domain_normal_tail _ _ _ HNF) as HNB.
       destruct (native_inhabited_dec C d) as [HD|HD].
       -- destruct (native_stage_le_dec C (upper d) s) as [HL|HL].
          ++ assert (HDc : Check C (StageDomain d) (inl (upper d))) by (apply check_stg; [exact HW|split; auto]).
             pose proof (ctx_local C _ _ HW HDc) as HW'.
             pose proof (stage_wf_push_stage_lift C d s Hs) as Hs'.
             destruct (native_normal_expr_dec B _ _ (valid_target_univ _ _ HW' Hs') HNB) as [HB|HB].
             ** left; eapply valid_target_retype; [exact HT|left; exact (native_dec_conv_sym _ _ HC)|].
                exact (proj2 (form_pi_stage_iff _ _ _ _ HW) (conj HD (conj HL HB))).
             ** right; intro HM; apply HB.
                exact (proj2 (proj2 (proj1 (form_pi_stage_iff _ _ _ _ HW) (valid_target_retype _ _ _ _ HU (or_introl HC) HM)))).
          ++ right; intro HM; apply HL.
             exact (proj1 (proj2 (proj1 (form_pi_stage_iff _ _ _ _ HW) (valid_target_retype _ _ _ _ HU (or_introl HC) HM)))).
       -- right; intro HM; apply HD.
          exact (proj1 (proj1 (form_pi_stage_iff _ _ _ _ HW) (valid_target_retype _ _ _ _ HU (or_introl HC) HM))).
     * right; intro HM; destruct (normal_pi_nf_univ _ _ _ _ _ HP HN HM) as [s EU].
       exact (E s EU).
   + pose proof (domain_normal_intro _ _ _ HNF) as HDN.
     pose proof (domain_normal_tail _ _ _ HNF) as HBN.
     destruct (normalize_valid_target C T HT) as [U [HP [HN [HU HC]]]].
     destruct (normal_as_pi U) as [[e B]|] eqn:E.
     * apply normal_as_pi_sound in E; subst U.
       destruct (normal_domain_eq_dec d e) as [Ed|Ed].
       -- subst e. pose proof (valid_target_pi_body _ _ _ HU) as HB.
          destruct (native_normal_expr_dec body _ _ HB HBN) as [HM|HM].
          ++ left; eapply valid_target_retype; [exact HT|left; exact (native_dec_conv_sym _ _ HC)|].
             apply (proj2 (valid_lambda_same_domain _ _ _ _ HU)); exact HM.
          ++ right; intro H; apply HM; apply (proj1 (valid_lambda_same_domain _ _ _ _ HU)).
             exact (valid_target_retype _ _ _ _ HU (or_introl HC) H).
       -- right; intro H; apply Ed; exact (lambda_norm_domain_necessary _ _ _ _ _ _ HDN HN HP H).
     * right; intro H; destruct (lambda_nf_pi _ _ _ _ _ HP HN H) as [e [B EU]].
       rewrite EU,normal_as_pi_complete in E; discriminate.
   + destruct (native_neutral_synth n C (valid_target_ctx _ _ HT) HNF) as [[A HA]|HA].
     * exact (principal_check_dec _ _ _ _ HA HT).
     * right; apply HA.
 - destruct n as [v|f p|f s]; cbn [neutral_expr_tm] in *.
   + destruct (form_lookup C v) as [A|] eqn:E.
     * left; exists A; exact (form_var_principal _ _ _ HW E).
     * right; intros T HM. destruct (form_head_inv _ _ _ HM _ eq_refl) as [A [HA _]].
       apply form_lookup_spec in HA; congruence.
   + pose proof (normal_app_tail _ _ _ HNF) as HFN.
     pose proof (normal_app_arg _ _ _ HNF) as HPN.
     apply (neutral_apply_check _ _ Term _ (native_neutral_synth f C HW HFN)).
     intros [d|D] B H EA; [discriminate|].
     pose proof (valid_target_of_typing _ _ _ (proj1 H)) as Hpi.
     pose proof (valid_target_pi_domain _ _ _ Hpi) as HD.
     destruct (native_normal_expr_dec p _ _ HD HPN) as [HP|HP].
     * left; exact (check_tm C D (inr (normal_expr_tm p)) HP).
     * right; intro HC; apply HP; inversion HC; subst; assumption.
   + pose proof (normal_app_tail _ _ _ HNF) as HFN.
     apply (neutral_apply_check _ _ Stage _ (native_neutral_synth f C HW HFN)).
     intros [d|D] B H EA; [|discriminate].
     destruct (native_stage_in_dec C s d) as [HP|HP].
     * left; apply check_stg; [exact HW|exists s; auto].
     * right; intro HC; apply HP; inversion HC; subst.
       match goal with H : StageCheck _ _ _ |- _ => destruct H as [s' [E H]]; inversion E; subst; exact H end.
Defined.
Print Assumptions native_normal_expr_dec.
Print Assumptions native_neutral_synth.

Lemma normal_pi_no_universe d B s :
 ~ Steps (domain_cell Pi d |>> B) (univ s).
Proof. intro H. destruct (steps_domain_pi_inv _ _ _ H) as [e [B' [E _]]].
 destruct B'; discriminate. Qed.
Lemma normal_expr_applied_neutral f C d B P :
 HasType C (normal_expr_tm f) (domain_cell Pi d |>> B) -> Check C d (inr P) ->
 ContractNormal (cell_apply (domain_axis d) P |>> normal_expr_tm f) ->
 exists n, normal_expr_tm f=neutral_expr_tm n.
Proof.
 destruct f as [s|A D|e D|e M|n]; cbn [normal_expr_tm]; intros HF HP HN.
 - destruct (universe_typing_rank raw_confluence _ _ _ HF s eq_refl) as [r [_ HS]].
   exfalso; exact (normal_pi_no_universe _ _ _ HS).
 - destruct (form_pi_rank _ _ _ HF _ _ eq_refl) as [sd [r [HD [HL [HB HC]]]]].
   destruct (cumul_universe_rank raw_confluence C _ _ r HC (proj1 (proj2 HL)) (steps_refl _)) as [t [_ HS]].
   exfalso; exact (normal_pi_no_universe _ _ _ HS).
 - destruct (form_pi_rank _ _ _ HF _ _ eq_refl) as [sd [r [HD [HL [HB HC]]]]].
   destruct (cumul_universe_rank raw_confluence C _ _ r HC (proj1 (proj2 HL)) (steps_refl _)) as [t [_ HS]].
   exfalso; exact (normal_pi_no_universe _ _ _ HS).
 - exfalso.
   destruct (lambda_intro_proven _ _ _ _ HF) as [B0 [sd [sc [HD [HB [HM HC]]]]]].
   apply pi_conv_injective in HC as [HE _].
   assert (Ea : domain_axis d=domain_axis e) by (destruct d,e; simpl in *; tauto).
   assert (Hpeel : peel (domain_axis d) (domain_cell Lambda e |>> normal_expr_tm M)=Some (normal_expr_tm M)).
   { rewrite peel_prepend,Ea. destruct e; reflexivity. }
   destruct (native_sub_cutoff_total (domain_axis d) P 0 (normal_expr_tm M)
      (scoped_image_image _ _ (check_scoped_image _ _ _ HP))
      (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HM)))) as [R [HR _]].
   apply (HN R); eapply contract1_beta; eauto.
 - exists n; reflexivity.
Qed.
Definition CheckNormalEncoding (C:Context) (d:Domain) (q:Query) : Prop :=
 match d,q with
 | TermDomain A,inl _ => ContractNormal A -> exists f, A=normal_expr_tm f
 | TermDomain _,inr P => ContractNormal P -> exists f, P=normal_expr_tm f
 | _,_=>True
 end.
Theorem typed_normal_encoding_mutual :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> CheckNormalEncoding C d q) /\
 (forall C M T, HasType C M T -> ContractNormal M -> exists f, M=normal_expr_tm f).
Proof.
 apply typing_ind.
 - auto.
 - auto.
 - auto.
 - intros; destruct q; exact I.
 - intros C A q HT IH. destruct q as [s|P]; exact IH.
 - intros C hd T HW IH HH HN. destruct hd as [[|] s|v].
   + contradiction.
   + exists (NUniverse s); reflexivity.
   + exists (NNeutral (NeVar v)); reflexivity.
 - intros C d M B sd sc HD IHD HB IHB HM IHM HN.
   destruct (IHM (domain_normal_tail _ _ _ HN)) as [f Ef].
   exists (NLambda d f); cbn [normal_expr_tm]; now rewrite <- Ef.
 - intros C d B sd s HD IHD HL HB IHB HN.
   destruct (IHB (domain_normal_tail _ _ _ HN)) as [f Ef].
   destruct d as [d|A].
   + exists (NStagePi d f); cbn [normal_expr_tm]; now rewrite <- Ef.
   + destruct (IHD (domain_normal_intro _ _ _ HN)) as [g Eg].
     exists (NTermPi g f); cbn [normal_expr_tm]; now rewrite <- Ef, <- Eg.
 - intros C d P M B B' HM IHM HP IHP Hsub HN.
   destruct (IHM (normal_app_tail _ _ _ HN)) as [f Ef].
   assert (HF : HasType C (normal_expr_tm f) (domain_cell Pi d |>> B)) by now rewrite <- Ef.
   assert (HNF : ContractNormal (cell_apply (domain_axis d) P |>> normal_expr_tm f)) by now rewrite <- Ef.
   destruct (normal_expr_applied_neutral _ _ _ _ _ HF HP HNF) as [n En].
   rewrite En in Ef.
   destruct d as [d|A].
   + inversion HP; subst. match goal with H : StageCheck _ _ _ |- _ => destruct H as [s [-> H]] end.
     exists (NNeutral (NeStageApp n s)); cbn [normal_expr_tm neutral_expr_tm domain_axis]; try rewrite Ef; reflexivity.
   + destruct (IHP (normal_app_arg _ _ _ HN)) as [g Eg].
     exists (NNeutral (NeTermApp n g)); cbn [normal_expr_tm neutral_expr_tm domain_axis]; now rewrite Ef,Eg.
 - intros C mode E T s HW IHW HT IHT HE IHE HN.
   exfalso; exact (HN E (contract1_seal mode E)).
 - intros; auto.
Qed.
Theorem typed_normal_encoding C M T :
 HasType C M T -> ContractNormal M -> exists f, M=normal_expr_tm f.
Proof. exact (proj2 (proj2 typed_normal_encoding_mutual) C M T). Qed.

Fixpoint parse_normal (M : tm) : option NormalExpr :=
 let fix go_cells (cs : list (Cell tm)) (hd : Coord) : option NormalExpr :=
  match cs with
  | [] => match hd with
          | TermCoord v => Some (NNeutral (NeVar v))
          | StageCoord Universe s => Some (NUniverse s)
          | StageCoord Atom _ => None
          end
  | c::rest =>
    match go_cells rest hd with
    | None => None
    | Some f =>
      match c with
      | mkCell (Positive Trm Pi) [A] =>
          option_map (fun a=>NTermPi a f) (parse_normal A)
      | mkCell (Positive (Stg _) Pi) _ =>
          match as_domain c with Some (StageDomain d)=>Some (NStagePi d f)|_=>None end
      | mkCell (Positive _ Lambda) _ =>
          option_map (fun d=>NLambda d f) (as_domain c)
      | mkCell (Negative Term) [P] =>
          match f with NNeutral n=>option_map (fun p=>NNeutral (NeTermApp n p)) (parse_normal P)|_=>None end
      | mkCell (Negative Stage) [P] =>
          match f,as_stage P with NNeutral n,Some s=>Some (NNeutral (NeStageApp n s))|_,_=>None end
      | _ => None
      end
    end
  end in
 match M with Node cs hd => go_cells cs hd end.
Lemma parse_normal_prepend c M :
 parse_normal (c |>> M) =
 match parse_normal M with
 | None=>None
 | Some f =>
    match c with
    | mkCell (Positive Trm Pi) [A] =>
        option_map (fun a=>NTermPi a f) (parse_normal A)
    | mkCell (Positive (Stg _) Pi) _ =>
        match as_domain c with Some (StageDomain d)=>Some (NStagePi d f)|_=>None end
    | mkCell (Positive _ Lambda) _ =>
        option_map (fun d=>NLambda d f) (as_domain c)
    | mkCell (Negative Term) [P] =>
        match f with NNeutral n=>option_map (fun p=>NNeutral (NeTermApp n p)) (parse_normal P)|_=>None end
    | mkCell (Negative Stage) [P] =>
        match f,as_stage P with NNeutral n,Some s=>Some (NNeutral (NeStageApp n s))|_,_=>None end
    | _=>None
    end
 end.
Proof. destruct M; reflexivity. Qed.
Fixpoint parse_normal_exact f : parse_normal (normal_expr_tm f)=Some f
with parse_neutral_exact n : parse_normal (neutral_expr_tm n)=Some (NNeutral n).
Proof.
 - destruct f as [s|A B|d B|d body|n]; cbn [normal_expr_tm].
   + reflexivity.
   + rewrite parse_normal_prepend,parse_normal_exact.
     change (option_map (fun a => NTermPi a B) (parse_normal (normal_expr_tm A))=Some (NTermPi A B)).
     now rewrite parse_normal_exact.
   + rewrite parse_normal_prepend,parse_normal_exact.
     rewrite as_domain_cell_exact; destruct d; reflexivity.
   + rewrite parse_normal_prepend,parse_normal_exact.
     rewrite as_domain_cell_exact; destruct d; reflexivity.
   + exact (parse_neutral_exact n).
 - destruct n as [v|f p|f s]; cbn [neutral_expr_tm].
   + reflexivity.
   + rewrite parse_normal_prepend,parse_neutral_exact.
     change (option_map (fun p => NNeutral (NeTermApp f p)) (parse_normal (normal_expr_tm p))=Some(NNeutral (NeTermApp f p))).
     now rewrite parse_normal_exact.
   + rewrite parse_normal_prepend,parse_neutral_exact; reflexivity.
Qed.

Definition native_raw_normal_check_dec C M T
    (HT : ValidTarget C T) (HN : ContractNormal M) :
 {HasType C M T}+{~HasType C M T}.
Proof.
 destruct (parse_normal M) as [f|] eqn:E.
 - destruct (native_tm_eq_dec M (normal_expr_tm f)) as [EF|EF].
   + subst M. exact (native_normal_expr_dec f C T HT HN).
   + right; intro HM; apply EF.
     destruct (typed_normal_encoding _ _ _ HM HN) as [g Eg].
     rewrite Eg,parse_normal_exact in E. inversion E; subst g; exact Eg.
 - right; intro HM. destruct (typed_normal_encoding _ _ _ HM HN) as [f EF].
   rewrite EF,parse_normal_exact in E; discriminate.
Defined.
Definition native_raw_normal_univ_dec C M s
    (HW : WfCtx C) (HN : ContractNormal M) :
 {HasType C M (univ s)}+{~HasType C M (univ s)}.
Proof.
 destruct (native_stage_wf_dec C s) as [Hs|Hs].
 - exact (native_raw_normal_check_dec C M (univ s) (valid_target_univ _ _ HW Hs) HN).
 - right; intro HM; apply Hs. exact (valid_target_univ_stage _ _ (valid_target_of_typing _ _ _ HM)).
Defined.
(** The historical formation-only and lambda-only grammars are retained,
    but use the general NormalExpr checker. Every formation expression is
    contract-normal by construction, including its stage declaration atoms. *)
Lemma formation_stage_arguments_normal ss :
 replace_each contract_successors (map stage ss) = [].
Proof. induction ss; cbn [map replace_each]; [reflexivity|now rewrite IHss]. Qed.
Lemma formation_successors_empty f : contract_successors (formation_tm f) = [].
Proof.
 induction f; cbn [formation_tm]; try reflexivity.
 - rewrite contract_successors_prepend,IHf2.
   cbn [domain_cell cell_term root_contracts shape args replace_each]; now rewrite IHf1.
 - rewrite contract_successors_prepend,IHf.
   cbn [domain_cell cell_stage root_contracts shape args].
   now rewrite formation_stage_arguments_normal.
Qed.
Lemma formation_contract_normal f : ContractNormal (formation_tm f).
Proof.
 intros u H; apply contract_successors_complete in H; rewrite formation_successors_empty in H; exact H.
Qed.

Fixpoint formation_encoding f :=
 match f with
 | FUniverse s=>NUniverse s | FVariable v=>NNeutral (NeVar v)
 | FTermPi A B=>NTermPi (formation_encoding A) (formation_encoding B)
 | FStagePi d B=>NStagePi d (formation_encoding B) end.
Lemma formation_encoding_exact f : normal_expr_tm (formation_encoding f)=formation_tm f.
Proof. induction f; cbn; congruence. Defined.
Fixpoint checking_encoding f :=
 match f with CFormation F=>formation_encoding F
 | CLambda d body=>NLambda d (checking_encoding body) end.
Lemma checking_encoding_exact f : normal_expr_tm (checking_encoding f)=checking_tm f.
Proof. induction f; cbn; auto using formation_encoding_exact; congruence. Defined.

Definition valid_formation_check_dec f C T (HT : ValidTarget C T) :
 {HasType C (formation_tm f) T}+{~HasType C (formation_tm f) T}.
Proof.
 rewrite <- formation_encoding_exact. apply native_normal_expr_dec; [exact HT|].
 rewrite formation_encoding_exact; apply formation_contract_normal.
Defined.
Definition native_formation_dec (f : Formation) C s (HW : WfCtx C) (Hs : StageWf C s) :
 {HasType C (formation_tm f) (univ s)}+{~HasType C (formation_tm f) (univ s)} :=
 valid_formation_check_dec f C (univ s) (valid_target_univ C s HW Hs).
Definition native_formation_univ_dec f C s (HW : WfCtx C) :
 {HasType C (formation_tm f) (univ s)}+{~HasType C (formation_tm f) (univ s)}.
Proof.
 destruct (native_stage_wf_dec C s) as [Hs|Hs]; [exact (native_formation_dec f C s HW Hs)|].
 right; intro HM; apply Hs. exact (valid_target_univ_stage _ _ (valid_target_of_typing _ _ _ HM)).
Defined.
Definition native_formation_target_dec f C T r (HT : HasType C T (univ r)) :
 {HasType C (formation_tm f) T}+{~HasType C (formation_tm f) T} :=
 valid_formation_check_dec f C T (ex_intro _ r HT).
Definition native_nonvar_formation_dec f C T r
    (_ : formation_nonvar f=true) (HT : HasType C T (univ r)) :
 {HasType C (formation_tm f) T}+{~HasType C (formation_tm f) T} :=
 native_formation_target_dec f C T r HT.
Definition native_normal_check_dec (f:CheckingExpr) C T r
  (HT:HasType C T (univ r)) (HNF:ContractNormal (checking_tm f)) :
 {HasType C (checking_tm f) T}+{~HasType C (checking_tm f) T}.
Proof.
 rewrite <- checking_encoding_exact. apply native_normal_expr_dec; [exists r; exact HT|].
 now rewrite checking_encoding_exact.
Defined.
Print Assumptions native_formation_dec.
Print Assumptions native_formation_univ_dec.
Print Assumptions native_formation_target_dec.
Print Assumptions native_normal_check_dec.
Print Assumptions typed_normal_encoding.
Print Assumptions parse_normal_exact.
Print Assumptions native_raw_normal_check_dec.
Print Assumptions native_raw_normal_univ_dec.

(** Check that reusing the general checker does not force opaque
    equality/accessibility proofs on simple formation inputs. *)
Example formation_checker_literal_computes :
 dec_bool (native_formation_univ_dec (FUniverse (lit 0 0)) (emp_ctx d0 d0) (lit 0 1) (ctx_emp d0 d0)) = true /\
 dec_bool (native_formation_univ_dec (FUniverse (lit 0 1)) (emp_ctx d0 d0) (lit 0 1) (ctx_emp d0 d0)) = false.
Proof. vm_compute; split; reflexivity. Qed.
Example formation_checker_product_computes :
 dec_bool (native_formation_univ_dec (FTermPi (FUniverse (lit 0 0)) (FUniverse (lit 0 0)))
   (emp_ctx d0 d0) (lit 0 1) (ctx_emp d0 d0)) = true /\
 dec_bool (native_formation_univ_dec (FTermPi (FUniverse (lit 0 1)) (FUniverse (lit 0 0)))
   (emp_ctx d0 d0) (lit 0 1) (ctx_emp d0 d0)) = false.
Proof. vm_compute; split; reflexivity. Qed.

From VTape Require Import AlgebraicKernel NativeStageDecision NativeStageValuation NativeTypeValidity NativeUniverseCanonicity NativeStageSlice NativePiInversion NativeCanonicityShapes NativeCanonicity NativeStrictReduction NativeSNFull NativeSNInterpretation NativeSubjectReduction NativeConversionDecision NativeCumulativity.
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
