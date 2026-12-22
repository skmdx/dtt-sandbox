(** The typing mutual induction for stage substitution. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageSlice NativeStageSubAlgebra
 NativeTypingScopeTransfer NativeTypingScope NativeCanonicityShapes NativeCanonicityScope
 NativeContextProjection NativeInstantiationAlgebra NativeOpenSubCongruence NativeTermWeakening.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Lemma stage_sub_image_scope p : ScopedImage Stage (stage p).
Proof.
 destruct p as [[n|[x|i]] off]; try (exists 0,0; reflexivity).
 exists (S i),0; change (i <? S i = true); apply Nat.ltb_lt; lia.
Qed.
Lemma stage_sub_typed_struct C M T : HasType C M T -> structuralb M=true /\ structuralb T=true.
Proof. intro H; apply native_typing_raw_wf in H as [HM HT]; split; now apply raw_wf_structural. Qed.
Lemma stage_sub_check_image C d P : Check C d (inr P) -> Image (domain_axis d) P.
Proof.
 intro H; inversion H as [C0 D q HW Hstage|C0 A q HT]; subst.
 - cbn [domain_axis Image]. simpl in Hstage; destruct Hstage as [s [-> _]]; eauto.
 - cbn [domain_axis Image]. exact (proj1 (stage_sub_typed_struct _ _ _ HT)).
Qed.
Lemma stage_sub_cumul C C' p k A B :
 StageSlice C C' p k -> Cumul C A B -> Cumul C' (stage_subst p k A) (stage_subst p k B).
Proof.
 intros HS [HC|[s [t [HA [Hle HB]]]]]; [left; apply stage_subst_conv; auto using stage_sub_image_scope|].
 right; exists (inst_stage_at p k s),(inst_stage_at p k t).
 split; [rewrite <- stage_subst_univ; apply stage_subst_conv; auto using stage_sub_image_scope|].
 split; [eauto using stage_le_slice|rewrite <- stage_subst_univ; apply stage_subst_conv; auto using stage_sub_image_scope].
Qed.
Lemma stage_sub_sealed_type p k C mode T s :
 seal_mask mode (Local Stage)=false ->
 HasType (project_ctx (Seal mode) C) T (univ s) -> stage_subst p k T=T.
Proof.
 intros H HT; apply native_typing_scope in HT as [_ [HS _]].
 assert (E:depth_stage (project_ctx (Seal mode) C)=0).
 { destruct mode as [[b t]|]; try destruct b,t; reflexivity || discriminate. }
 unfold cdepth in HS; rewrite E in HS.
 eapply stage_subst_scope_id; [exact HS|lia].
Qed.

Section Transport.
Variable R : Context -> Context -> StageExpr -> nat -> Prop.
Hypothesis R_slice : forall C C' p k, R C C' p k -> StageSlice C C' p k.
Hypothesis R_push : forall C C' p k d s, R C C' p k -> WfCtx C -> Check C d (inl s) ->
 R (push_local d C) (push_local (stage_subst_domain p k d) C') p (k+domain_delta d).
Hypothesis R_keep : forall C C' p k mode, R C C' p k -> seal_mask mode (Local Stage)=true ->
 R (project_ctx (Seal mode) C) (project_ctx (Seal mode) C') p k.
Hypothesis R_drop : forall C C' p k mode, R C C' p k -> seal_mask mode (Local Stage)=false ->
 project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Hypothesis R_head : forall C C' p k hd T, R C C' p k -> WfCtx C ->
 HeadType C hd T -> WfCtx C' -> HasType C' (stage_subst p k (Node [] hd)) (stage_subst p k T).

Theorem stage_substitution_typing_mutual :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C' p k, R C C' p k -> WfCtx C' ->
    Check C' (stage_subst_domain p k d) (stage_subst_query p k q)) /\
 (forall C M T, HasType C M T -> forall C' p k, R C C' p k -> WfCtx C' ->
    HasType C' (stage_subst p k M) (stage_subst p k T)).
Proof.
 apply typing_ind; try (intros; exact I).
 - intros C d q HC IH HS C' p k HR HC'.
   apply check_stg; [exact HC'|].
   destruct q as [s|P]; cbn [stage_subst_query stage_subst_domain].
   + eapply stage_check_slice_inl; eauto.
   + simpl in HS. destruct HS as [s [-> Hin]]. rewrite stage_subst_stage_atom.
     simpl. exists (inst_stage_at p k s); split; [reflexivity|eapply stage_in_slice; eauto].
 - intros C A q HT IH C' p k HR HC'. destruct q as [s|P]; cbn [stage_subst_query stage_subst_domain].
   + apply check_tm; cbn [query_subject query_type]. pose proof (IH C' p k HR HC') as HH.
     cbn [query_subject query_type] in HH. now rewrite stage_subst_univ in HH.
   + apply check_tm; exact (IH C' p k HR HC').
 - intros C hd T HC IH HT C' p k HR HC'; eauto.
 - intros C d M B sd sc HD IHD HB IHB HM IHM C' p k HR HC'.
   pose proof (h_lam C d M B sd sc HD HB HM) as HT.
   destruct (stage_sub_typed_struct _ _ _ HT) as [HL HP].
   rewrite !stage_subst_dom_cell by assumption.
   pose proof (IHD C' p k HR HC') as HD'.
   assert (HW:WfCtx (push_local (stage_subst_domain p k d) C')) by (eapply ctx_local; eauto).
   pose proof (R_push C C' p k d sd HR (termweak_check_context C d sd HD) HD) as Hpush.
   pose proof (IHB _ _ _ Hpush HW) as HB'; rewrite stage_subst_univ in HB'.
   eapply h_lam; [exact HD'|exact HB'|exact (IHM _ _ _ Hpush HW)].
 - intros C d B sd s HD IHD Hle HB IHB C' p k HR HC'.
   pose proof (h_pi C d B sd s HD Hle HB) as HT.
   destruct (stage_sub_typed_struct _ _ _ HT) as [HP _].
   rewrite stage_subst_dom_cell by exact HP. rewrite stage_subst_univ.
   pose proof (IHD C' p k HR HC') as HD'.
   assert (HW:WfCtx (push_local (stage_subst_domain p k d) C')) by (eapply ctx_local; eauto).
   pose proof (R_push C C' p k d sd HR (termweak_check_context C d sd HD) HD) as Hpush.
   pose proof (IHB _ _ _ Hpush HW) as HB'; rewrite stage_subst_delta_univ in HB'.
   eapply h_pi; [exact HD'|eapply stage_le_slice; eauto|rewrite stage_subst_delta; exact HB'].
 - intros C d P M B B' HM IHM HD IHD E C' p k HR HC'.
   pose proof (h_elim C d P M B B' HM HD E) as HT.
   destruct (stage_sub_typed_struct _ _ _ HT) as [HP _].
   rewrite stage_subst_apply by exact HP.
   pose proof (IHM C' p k HR HC') as HM'.
   destruct (stage_sub_typed_struct _ _ _ HM) as [_ HB].
   rewrite stage_subst_dom_cell in HM' by exact HB.
   assert (Hstr:structuralb B=true) by (rewrite structuralb_prepend in HB; apply andb_true_iff in HB; tauto).
   pose proof (stage_subst_beta p k (domain_axis d) P B B' (stage_sub_check_image _ _ _ HD) Hstr E) as E'.
   assert (Hdel : bump Stage (domain_axis d)=domain_delta d) by (destruct d; reflexivity).
   rewrite Hdel in E'. rewrite <- (stage_subst_domain_axis p k d) in E' |- *.
   eapply h_elim; [exact HM'|exact (IHD C' p k HR HC')|exact E'].
 - intros C mode E T s HC IH HT IHT HE IHE C' p k HR HC'.
   pose proof (h_seal C mode E T s HC HT HE) as Horig.
   destruct (stage_sub_typed_struct _ _ _ Horig) as [Hstr _].
   rewrite stage_subst_seal by exact Hstr.
   destruct (seal_mask mode (Local Stage)) eqn:Hkeep.
   + pose proof (R_keep C C' p k mode HR Hkeep) as Hproj.
     pose proof (native_project_wf _ HC' mode) as Hwf.
     pose proof (IHT _ _ _ Hproj Hwf) as HT'; rewrite stage_subst_univ in HT'.
     eapply h_seal; [exact HC'|exact HT'|exact (IHE _ _ _ Hproj Hwf)].
   + rewrite (stage_sub_sealed_type p k C mode T s Hkeep HT).
     pose proof (R_drop C C' p k mode HR Hkeep) as Hproj.
     eapply h_seal; [exact HC'|rewrite <- Hproj; exact HT|rewrite <- Hproj; exact HE].
 - intros C M A B s HM IHM Hc HB IHB C' p k HR HC'.
   pose proof (IHB C' p k HR HC') as HB'; rewrite stage_subst_univ in HB'.
   eapply ty_cumul; [exact (IHM C' p k HR HC')|eapply stage_sub_cumul; eauto|exact HB'].
Qed.
End Transport.

From VTape Require Import NativeStageSubContext.
Theorem native_stage_substitution_general C C' p k M T :
 StageSubContext C C' p k -> WfCtx C' -> HasType C M T ->
 HasType C' (stage_subst p k M) (stage_subst p k T).
Proof.
 intros HR HW HT.
 apply (proj2 (proj2 (stage_substitution_typing_mutual StageSubContext
   ssc_slice
   (fun C C' p k d s H _ HD => stage_sub_context_push C C' p k d s H HD)
   stage_sub_context_project_keep stage_sub_context_project_drop stage_sub_head)) C M T HT C' p k HR HW).
Qed.
Theorem native_typed_stage_substitution C d p M T U V :
 WfCtx C -> StageIn C p d -> HasType (push_local (StageDomain d) C) M T ->
 sub Stage (stage p) 0 M=Some U -> sub Stage (stage p) 0 T=Some V ->
 HasType C U V.
Proof.
 intros HW HP HT EU EV.
 pose proof (native_stage_substitution_general _ _ _ _ _ _ (stage_sub_context_here C d p HW HP) HW HT) as H.
 destruct (stage_sub_typed_struct _ _ _ HT) as [HM Ht].
 pose proof (stage_subst_exact p 0 M HM) as E1.
 pose proof (stage_subst_exact p 0 T Ht) as E2.
 rewrite EU in E1; rewrite EV in E2; inversion E1; inversion E2; subst; exact H.
Qed.
Print Assumptions native_typed_stage_substitution.
