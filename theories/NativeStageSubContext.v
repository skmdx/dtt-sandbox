From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageSlice NativeStageSubAlgebra
 NativeTypingScope NativeTypingScopeTransfer NativeCanonicityShapes NativeCanonicityProgress
 NativeCanonicityScope NativeStageValuation NativeOpenSubCongruence.
Import ListNotations Algebraic.

Record StageSubContext (C C' : Context) (p : StageExpr) (k : nat) : Prop := {
 ssc_slice : StageSlice C C' p k;
 ssc_terms_free : free_decls (terms C') = free_decls (terms C);
 ssc_terms_cursor : next_free (terms C') = next_free (terms C);
 ssc_terms_local : local_decls (terms C') = map (stage_subst p k) (local_decls (terms C));
 ssc_terms_struct : Forall (fun A => structuralb A=true) (local_decls (terms C))
}.

Lemma stage_sub_context_scope C : WfCtx C -> ContextScope C.
Proof.
 exact (proj1 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped native_sub_stage_scoped native_sub_term_scoped) C).
Qed.
Lemma wfctx_local_term_struct C : WfCtx C ->
 Forall (fun A => structuralb A=true) (local_decls (terms C)).
Proof.
 intros HW. destruct (stage_sub_context_scope C HW) as [_ HL].
 apply Forall_forall; intros A HA. apply In_nth_error in HA as [i E].
 eapply scoped_structural. exact (HL i A E).
Qed.
Lemma check_domain_struct C d s :
 Check C d (inl s) ->
 match d with StageDomain _ => True | TermDomain A => structuralb A=true end.
Proof.
 destruct d; intro H; [exact I|].
 inversion H; subst; cbn [query_subject query_type] in *. match goal with HT : HasType C A (univ s) |- _ => exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HT))) end.
Qed.

Lemma stage_sub_context_here C d p :
 WfCtx C -> StageIn C p d -> StageSubContext (push_local (StageDomain d) C) C p 0.
Proof.
 intros HW HI. constructor.
 - now apply stage_slice_here.
 - reflexivity.
 - reflexivity.
 - cbn [push_local terms map_local local_decls]. rewrite map_map.
   assert (E : forall A, In A (local_decls (terms C)) -> stage_subst p 0 (lift Stage 1 0 A)=A).
   { intros A HA. apply stage_subst_lift_cancel. pose proof (wfctx_local_term_struct C HW) as Hall. apply Forall_forall with (x:=A) in Hall; [exact Hall|exact HA]. }
   assert (Emap : map (fun A => stage_subst p 0 (lift Stage 1 0 A)) (local_decls (terms C)) = map (fun A=>A) (local_decls (terms C))) by (apply map_ext_in; exact E). rewrite map_id in Emap. symmetry; exact Emap.
 - cbn [push_local terms map_local local_decls]. rewrite Forall_map.
   eapply Forall_impl; [|apply wfctx_local_term_struct; exact HW].
   intros A HA. now apply lift_structural_native.
Qed.
Lemma stage_sub_context_push_stage C C' p k d :
 StageSubContext C C' p k ->
 StageSubContext (push_local (StageDomain d) C)
                 (push_local (StageDomain (inst_decl_at p k d)) C') p (S k).
Proof.
 intros HS. constructor.
 - apply stage_slice_push_stage; exact (ssc_slice _ _ _ _ HS).
 - exact (ssc_terms_free _ _ _ _ HS).
 - exact (ssc_terms_cursor _ _ _ _ HS).
 - cbn [push_local terms local_decls map_local].
   rewrite (ssc_terms_local _ _ _ _ HS), !map_map.
   apply map_ext_in; intros A HA. symmetry; apply stage_subst_lift_stage.
   pose proof (ssc_terms_struct _ _ _ _ HS) as Hall. apply Forall_forall with (x:=A) in Hall; [exact Hall|exact HA].
 - cbn [push_local terms local_decls map_local]. rewrite Forall_map.
   eapply Forall_impl; [|exact (ssc_terms_struct _ _ _ _ HS)].
   intros A HA; now apply lift_structural_native.
Qed.
Lemma stage_sub_context_push_term C C' p k A :
 StageSubContext C C' p k -> structuralb A=true ->
 StageSubContext (push_local (TermDomain A) C) (push_local (TermDomain (stage_subst p k A)) C') p k.
Proof.
 intros HS HA. constructor.
 - apply stage_slice_push_term; exact (ssc_slice _ _ _ _ HS).
 - exact (ssc_terms_free _ _ _ _ HS).
 - exact (ssc_terms_cursor _ _ _ _ HS).
 - cbn [push_local terms local_decls append_local map]. rewrite (ssc_terms_local _ _ _ _ HS); reflexivity.
 - cbn [push_local terms local_decls append_local]. constructor; [exact HA|exact (ssc_terms_struct _ _ _ _ HS)].
Qed.
Lemma stage_sub_context_push C C' p k d s :
 StageSubContext C C' p k -> Check C d (inl s) ->
 StageSubContext (push_local d C) (push_local (stage_subst_domain p k d) C') p (k+domain_delta d).
Proof.
 intros HS HD; destruct d; cbn [stage_subst_domain domain_delta].
 - replace (k+1) with (S k) by lia; now apply stage_sub_context_push_stage.
 - rewrite Nat.add_0_r. apply stage_sub_context_push_term; [exact HS|exact (check_domain_struct C (TermDomain A) s HD)].
Qed.

Lemma stage_sub_context_project_keep C C' p k mode :
 StageSubContext C C' p k -> seal_mask mode (Local Stage)=true ->
 StageSubContext (project_ctx (Seal mode) C) (project_ctx (Seal mode) C') p k.
Proof.
 intros HS HK. constructor.
 - apply stage_slice_project_keep; [exact (ssc_slice _ _ _ _ HS)|exact HK].
 - destruct mode as [[s t]|]; [destruct s,t|]; cbn [project_ctx project_layer terms free_decls]; try reflexivity; exact (ssc_terms_free _ _ _ _ HS).
 - destruct mode as [[s t]|]; [destruct s,t|]; cbn [project_ctx project_layer terms next_free]; try reflexivity; exact (ssc_terms_cursor _ _ _ _ HS).
 - destruct mode as [[s t]|]; [destruct s,t|]; reflexivity.
 - destruct mode as [[s t]|]; [destruct s,t|]; constructor.
Qed.
Lemma stage_sub_context_project_drop C C' p k mode :
 StageSubContext C C' p k -> seal_mask mode (Local Stage)=false ->
 project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Proof.
 intros HS HD. pose proof (stage_slice_project_drop _ _ _ _ _ (ssc_slice _ _ _ _ HS) HD) as E.
 assert (Et : terms (project_ctx (Seal mode) C)=terms (project_ctx (Seal mode) C')).
 { destruct C as [S [l c L]], C' as [S' [l' c' L']].
   pose proof (ssc_terms_free _ _ _ _ HS) as Ef; pose proof (ssc_terms_cursor _ _ _ _ HS) as Ec.
   cbn in Ef,Ec; subst l' c'. destruct mode as [[s t]|]; [destruct s,t|]; reflexivity. }
 destruct (project_ctx (Seal mode) C), (project_ctx (Seal mode) C'); cbn in E,Et; congruence.
Qed.

Lemma lookup_local_term_struct L i A :
 Forall (fun A=>structuralb A=true) L ->
 lookup_local (lift Term 1 0) L i=Some A -> structuralb A=true.
Proof.
 intros H; revert i A; induction H; intros [|i] A E; simpl in E; try discriminate.
 - inversion E; subst. now apply lift_structural_native.
 - destruct (lookup_local (lift Term 1 0) l i) as [B|] eqn:EB; [|discriminate].
   inversion E; subst. apply lift_structural_native. eapply IHForall; exact EB.
Qed.
Lemma lookup_local_stage_subst p k L i :
 Forall (fun A=>structuralb A=true) L ->
 lookup_local (lift Term 1 0) (map (stage_subst p k) L) i =
 option_map (stage_subst p k) (lookup_local (lift Term 1 0) L i).
Proof.
 intros H; revert i; induction H as [|A L HA HL IH]; intros [|i]; simpl; try reflexivity.
 - now rewrite stage_subst_lift_term.
 - rewrite IH.
   destruct (lookup_local (lift Term 1 0) L i) as [B|] eqn:EB; simpl; [|reflexivity].
   rewrite stage_subst_lift_term; [reflexivity|eapply lookup_local_term_struct; eauto].
Qed.
Lemma stage_sub_context_lookup_local C C' p k i A :
 StageSubContext C C' p k ->
 lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
 lookup_local (lift Term 1 0) (local_decls (terms C')) i=Some (stage_subst p k A).
Proof.
 intros HS HA. rewrite (ssc_terms_local _ _ _ _ HS), lookup_local_stage_subst; [now rewrite HA|exact (ssc_terms_struct _ _ _ _ HS)].
Qed.
Lemma stage_sub_context_free_type C p k x T :
 WfCtx C -> lookup_free (free_decls (terms C)) x=Some T -> stage_subst p k T=T.
Proof.
 intros HW HT. destruct (stage_sub_context_scope C HW) as [HF _].
 pose proof (lookup_free_Forall (fun A=>scoped Term (depth4 (fs C) 0 (ft C) 0) A=true) _ _ _ HF HT) as Hs.
 eapply stage_subst_scope_id; [exact Hs|lia].
Qed.
Lemma stage_sub_context_head_term C C' p k v T :
 StageSubContext C C' p k -> WfCtx C ->
 HeadType C (TermCoord v) T -> HeadType C' (TermCoord v) (stage_subst p k T).
Proof.
 intros HS HW HT; destruct v as [x|i]; cbn [HeadType] in *.
 - destruct HT as [Hlt Hlook].
   rewrite (stage_sub_context_free_type C p k x T HW Hlook), (ssc_terms_free _ _ _ _ HS), (ssc_terms_cursor _ _ _ _ HS); auto.
 - eapply stage_sub_context_lookup_local; eauto.
Qed.
Theorem stage_sub_head C C' p k hd T :
 StageSubContext C C' p k -> WfCtx C -> HeadType C hd T -> WfCtx C' ->
 HasType C' (stage_subst p k (Node [] hd)) (stage_subst p k T).
Proof.
 intros HS HW HT HW'.
 destruct hd as [[|] s|v]; [contradiction| |].
 - destruct HT as [t [Hlt ->]].
   change (HasType C' (stage_subst p k (univ s)) (stage_subst p k (univ t))).
   rewrite !stage_subst_univ. apply h_head; [exact HW'|].
   exists (inst_stage_at p k t); split; [eapply stage_lt_slice; [exact (ssc_slice _ _ _ _ HS)|exact Hlt]|reflexivity].
 - change (HasType C' (stage_subst p k (var v)) (stage_subst p k T)).
   rewrite stage_subst_var. apply h_head; [exact HW'|eapply stage_sub_context_head_term; eauto].
Qed.

