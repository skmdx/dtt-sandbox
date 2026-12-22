(** The typing mutual induction for stage substitution. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeTypingTransport NativeStageSubContext NativeStageSlice NativeStageSubAlgebra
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

(** Structural side conditions at cell boundaries, independent of the source typing induction. *)
Lemma stage_transport_binder_struct C d role M T r :
 Check C d (inl r) -> HasType (push_local d C) M T ->
 structuralb (domain_cell role d|>>M)=true.
Proof.
 intros HD HM. pose proof (proj1 (stage_sub_typed_struct _ _ _ HM)) as HS.
 rewrite structuralb_prepend,HS,andb_true_r.
 destruct d as [[lim up lows]|A].
 - unfold domain_cell,cell_stage; cbn [shape args arity_ok].
   rewrite length_map; cbn [length Nat.leb andb]. apply forallb_forall.
   intros x Hx. apply in_map_iff in Hx as [z [<- _]]. reflexivity.
 - pose proof (check_domain_struct _ _ _ HD) as H.
   cbn [domain_cell cell_term shape args arity_ok forallb]. now rewrite H.
Qed.
Lemma stage_transport_app_struct C d P M B :
 HasType C M (domain_cell Pi d|>>B) -> Check C d (inr P) ->
 structuralb (cell_apply (domain_axis d) P|>>M)=true.
Proof.
 intros HM HD; rewrite structuralb_prepend.
 cbn [cell_apply shape args arity_ok forallb].
 rewrite (image_structural _ _ (stage_sub_check_image _ _ _ HD)),
   (proj1 (stage_sub_typed_struct _ _ _ HM)); reflexivity.
Qed.
Definition stage_transport_state := (StageExpr * nat)%type.
Definition stage_transport_tm (st:stage_transport_state) := stage_subst (fst st) (snd st).
Definition stage_transport_rank (st:stage_transport_state) := inst_stage_at (fst st) (snd st).
Definition stage_transport_decl (st:stage_transport_state) := inst_decl_at (fst st) (snd st).
Definition stage_transport_under (st:stage_transport_state) (d:Domain) :=
 (fst st,snd st+domain_delta d).
Definition stage_transport_relation (st:stage_transport_state) C C' :=
 R C C' (fst st) (snd st) /\ WfCtx C'.

Lemma stage_substitution_transport_laws :
 @TypingTransportLaws stage_transport_state stage_transport_tm stage_transport_rank
   stage_transport_decl stage_transport_under stage_transport_relation.
Proof.
 constructor.
 - intros [p k] C C' [_ HC']; exact HC'.
 - intros [p k] C C' d r [HR HW] HD HD'.
   split; cbn [stage_transport_under fst snd].
   + eapply R_push; [exact HR|eapply termweak_check_context; exact HD|exact HD].
   + eapply ctx_local; eauto.
 - intros [p k] C C' d q [HR HW] HC HQ.
   change (StageCheck C' (inst_decl_at p k d) (stage_subst_query p k q)).
   destruct q as [s|P]; cbn [stage_subst_query].
   + eapply stage_check_slice_inl; eauto.
   + simpl in HQ; destruct HQ as [s [-> Hin]]. rewrite stage_subst_stage_atom.
     exists (inst_stage_at p k s); split; [reflexivity|eapply stage_in_slice; eauto].
 - intros [p k] C C' hd T [HR HW] HC HH. eapply R_head; eauto.
 - intros [p k] r; apply stage_subst_univ.
 - intros [p k] C C' d role M T r [HR HW] HD HM.
   change (stage_subst p k (domain_cell role d|>>M)=
     domain_cell role (stage_subst_domain p k d)|>>stage_subst p (k+domain_delta d) M).
   apply stage_subst_dom_cell; eapply stage_transport_binder_struct; eauto.
 - intros [p k] C C' d M B [HR HW] HM.
   change (stage_subst p k (domain_cell Pi d|>>B)=
     domain_cell Pi (stage_subst_domain p k d)|>>stage_subst p (k+domain_delta d) B).
   apply stage_subst_dom_cell; exact (proj2 (stage_sub_typed_struct _ _ _ HM)).
 - intros [p k] C C' d P M B [HR HW] HM HD.
   change (stage_subst p k (cell_apply (domain_axis d) P|>>M)=
     cell_apply (domain_axis (stage_subst_domain p k d)) (stage_subst p k P)|>>stage_subst p k M).
   rewrite stage_subst_domain_axis; apply stage_subst_apply; eapply stage_transport_app_struct; eauto.
 - intros [p k] C C' s t [HR HW] Hle; eapply stage_le_slice; eauto.
 - intros [p k] d r.
   change (stage_subst p (k+domain_delta d) (lift Stage (domain_delta d) 0 (univ r))=
     lift Stage (domain_delta (stage_subst_domain p k d)) 0 (univ (inst_stage_at p k r))).
   rewrite stage_subst_delta; apply stage_subst_delta_univ.
 - intros [p k] C C' d P M B B' [HR HW] HM HD E.
   change (sub (domain_axis (stage_subst_domain p k d)) (stage_subst p k P) 0
     (stage_subst p (k+domain_delta d) B)=Some (stage_subst p k B')).
   rewrite stage_subst_domain_axis.
   pose proof (proj2 (stage_sub_typed_struct _ _ _ HM)) as HB.
   assert (Hstr:structuralb B=true) by (rewrite structuralb_prepend in HB; apply andb_true_iff in HB; tauto).
   pose proof (stage_subst_beta p k (domain_axis d) P B B' (stage_sub_check_image _ _ _ HD) Hstr E) as E'.
   assert (Hdel : bump Stage (domain_axis d)=domain_delta d) by (destruct d; reflexivity).
   now rewrite Hdel in E'.
 - intros [p k] C C' A B r [HR HW] HC HB; eapply stage_sub_cumul; eauto.
 - intros [p k] C C' mode E T r [HR HW] HC HT HE.
   pose proof (proj1 (stage_sub_typed_struct _ _ _ (h_seal C mode E T r HC HT HE))) as Hstr.
   destruct (seal_mask mode (Local Stage)) eqn:Hkeep.
   + left; exists (p,k); split.
     * split; cbn [stage_transport_relation fst snd]; [eauto|apply native_project_wf; exact HW].
     * unfold stage_transport_tm; cbn [fst snd]. rewrite stage_subst_seal by exact Hstr. rewrite Hkeep. auto.
   + right; split; [eauto|split].
     * unfold stage_transport_tm; cbn [fst snd]. rewrite stage_subst_seal by exact Hstr. now rewrite Hkeep.
     * eapply stage_sub_sealed_type; eauto.
Qed.

Theorem stage_substitution_typing_mutual :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C' p k, R C C' p k -> WfCtx C' ->
    Check C' (stage_subst_domain p k d) (stage_subst_query p k q)) /\
 (forall C M T, HasType C M T -> forall C' p k, R C C' p k -> WfCtx C' ->
    HasType C' (stage_subst p k M) (stage_subst p k T)).
Proof.
 split; [intros; exact I|split].
 - intros C d q H C' p k HR HW.
   exact (@transport_check stage_transport_state stage_transport_tm stage_transport_rank stage_transport_decl
     stage_transport_under stage_transport_relation stage_substitution_transport_laws
     C d q H (p,k) C' (conj HR HW)).
 - intros C M T H C' p k HR HW.
   exact (@transport_typing stage_transport_state stage_transport_tm stage_transport_rank stage_transport_decl
     stage_transport_under stage_transport_relation stage_substitution_transport_laws
     C M T H (p,k) C' (conj HR HW)).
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
