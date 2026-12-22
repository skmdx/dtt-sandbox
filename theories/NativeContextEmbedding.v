(** Scope-preserving context extensions; no renaming is required when a
    dropped scope is restored and existing de Bruijn indices are unchanged. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageMembershipAction NativeStageValuation NativeFreeStageTyping NativeContextProjection.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Record ContextEmbedding C C' : Prop := {
 emb_stage_depth : depth_stage C <= depth_stage C';
 emb_stage_free : forall x d, d_lt x (next_free (stages C)) -> lookup_free (free_decls (stages C)) x=Some d ->
   d_lt x (next_free (stages C')) /\ lookup_free (free_decls (stages C')) x=Some d;
 emb_stage_local : forall i d, lookup_local (lift_decl 1 0) (local_decls (stages C)) i=Some d ->
   lookup_local (lift_decl 1 0) (local_decls (stages C')) i=Some d;
 emb_term_free : forall x A, d_lt x (next_free (terms C)) -> lookup_free (free_decls (terms C)) x=Some A ->
   d_lt x (next_free (terms C')) /\ lookup_free (free_decls (terms C')) x=Some A;
 emb_term_local : forall i A, lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
   lookup_local (lift Term 1 0) (local_decls (terms C')) i=Some A
}.
Lemma embedding_valid C C' F B : ContextEmbedding C C' -> ValidStageVal C' F B -> ValidStageVal C F B.
Proof.
 intros H [HF HB]; split.
 - intros x d Hx Hd; destruct (emb_stage_free _ _ H _ _ Hx Hd); eauto.
 - intros i d Hi Hd. apply HB; [pose proof (emb_stage_depth _ _ H); lia|eauto using emb_stage_local].
Qed.
Lemma embedding_stage_wf C C' s : ContextEmbedding C C' -> StageWf C s -> StageWf C' s.
Proof.
 intros H [Hs HE]. destruct s as [[n|[x|i]] k]; cbn [stage_scoped ref_scoped depth4 base] in *; split; auto.
 - destruct HE as [d [Hx Hd]]; exists d; eauto using emb_stage_free.
 - change (Nat.ltb i (depth_stage C)=true) in Hs. change (Nat.ltb i (depth_stage C')=true). apply Nat.ltb_lt in Hs; apply Nat.ltb_lt; pose proof (emb_stage_depth _ _ H); lia.
Qed.
Lemma embedding_membership_action C C' : ContextEmbedding C C' ->
 StageMembershipAction C C' (fun s=>s).
Proof.
 intros HE; constructor.
 - intros s Hs; eapply embedding_stage_wf; eauto.
 - intros F B HV; exists F,B; split; [eapply embedding_valid; eauto|reflexivity].
Qed.
Lemma embedding_decl_wf C C' d : ContextEmbedding C C' -> StageDeclWf C d -> StageDeclWf C' d.
Proof. intros HE H; pose proof (stage_action_decl_wf _ _ _ _ (embedding_membership_action C C' HE) H) as K; now rewrite map_stage_decl_id in K. Qed.
Lemma embedding_stage_lt C C' s t : ContextEmbedding C C' -> StageLt C s t -> StageLt C' s t.
Proof. intros HE H; pose proof (stage_action_lt _ _ _ _ _ (embedding_membership_action C C' HE) H) as K; exact K. Qed.
Lemma embedding_stage_le C C' s t : ContextEmbedding C C' -> StageLe C s t -> StageLe C' s t.
Proof. intros HE H; pose proof (stage_action_le _ _ _ _ _ (embedding_membership_action C C' HE) H) as K; exact K. Qed.
Lemma embedding_stage_in C C' s d : ContextEmbedding C C' -> StageIn C s d -> StageIn C' s d.
Proof. intros HE H; pose proof (stage_action_member _ _ _ _ _ (embedding_membership_action C C' HE) H) as K; now rewrite map_stage_decl_id in K. Qed.
Lemma embedding_inhabited C C' d : ContextEmbedding C C' -> Inhabited C d -> Inhabited C' d.
Proof. intros HE H; pose proof (stage_action_formation _ _ _ _ (embedding_membership_action C C' HE) H) as K; now rewrite map_stage_decl_id in K. Qed.
Lemma embedding_stage_check C C' d q : ContextEmbedding C C' -> StageCheck C d q -> StageCheck C' d q.
Proof. intros H; destruct q; simpl; [intros [-> Hd]; split; eauto using embedding_inhabited|intros [s [-> Hin]]; exists s; split; eauto using embedding_stage_in]. Qed.
Lemma embedding_cumul C C' A B : ContextEmbedding C C' -> Cumul C A B -> Cumul C' A B.
Proof. intros H [HC|[s [t [HA [Hle HB]]]]]; [left; assumption|right; exists s,t; eauto using embedding_stage_le]. Qed.
Lemma embedding_head C C' hd T : ContextEmbedding C C' -> HeadType C hd T -> HeadType C' hd T.
Proof. intros H; destruct hd as [[|] s|[x|i]]; simpl.
 - tauto.
 - intros [t [Hlt ->]]; exists t; split; eauto using embedding_stage_lt.
 - intros [Hx HA]; eapply emb_term_free; eauto.
 - eauto using emb_term_local.
Qed.

Lemma embedding_project C C' mode :
 ContextEmbedding C C' -> ContextEmbedding (project_ctx (Seal mode) C) (project_ctx (Seal mode) C').
Proof.
 intros H; destruct H as [Hs Hf Hl Htf Htl].
 destruct mode as [[s t]|]; try destruct s,t;
 constructor; cbn in *; try assumption; try lia; intros; try discriminate; eauto.
Qed.
Lemma project_embedding C mode : ContextEmbedding (project_ctx (Seal mode) C) C.
Proof.
 destruct mode as [[s t]|]; try destruct s,t; constructor; cbn; try lia; intros; try discriminate; auto.
Qed.

Lemma lookup_local_map_comm {A} (f g:A->A) L i :
 (forall x, f (g x)=g(f x)) ->
 lookup_local g (map f L) i = option_map f (lookup_local g L i).
Proof. apply lookup_local_map_v. Qed.
Lemma lookup_local_push_transport {V} (f:V->V) L L' d :
 (forall i x, lookup_local f L i=Some x -> lookup_local f L' i=Some x) ->
 forall i x, lookup_local f (d::L) i=Some x -> lookup_local f (d::L') i=Some x.
Proof.
 intros H [|i] x E; cbn in *; auto.
 destruct (lookup_local f L i) as [v|] eqn:Hv; try discriminate.
 now rewrite (H _ _ Hv).
Qed.
From VTape Require Import NativeTermWeakening.
Lemma embedding_push C C' d : ContextEmbedding C C' -> ContextEmbedding (push_local d C) (push_local d C').
Proof.
 intros [Hs Hf Hl Htf Htl]; destruct d as [D|A].
 - constructor; cbn in *; try assumption; try (unfold depth_stage in *; cbn in *; lia).
   + eapply lookup_local_push_transport; exact Hl.
   + intros i T H. rewrite !lookup_local_map_comm in * by (intro x; apply native_stage_term_lift_comm).
     destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [v|] eqn:E; try discriminate.
     now rewrite (Htl _ _ E).
 - constructor; cbn in *; try assumption. eapply lookup_local_push_transport; exact Htl.
Qed.
Theorem embedding_typing_mutual :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C', ContextEmbedding C C' -> WfCtx C' -> Check C' d q) /\
 (forall C M T, HasType C M T -> forall C', ContextEmbedding C C' -> WfCtx C' -> HasType C' M T).
Proof.
 apply typing_ind; try (intros; exact I).
 - intros C d q HC IH HS C' HE HC'. apply check_stg; eauto using embedding_stage_check.
 - intros C A q HT IH C' HE HC'. apply check_tm; auto.
 - intros C hd T HC IH HT C' HE HC'. apply h_head; eauto using embedding_head.
 - intros C d M B sd sc HD IHD HB IHB HM IHM C' HE HC'.
   pose proof (IHD C' HE HC') as HD'.
   assert (HW:WfCtx (push_local d C')) by (eapply ctx_local; eauto).
   pose proof (embedding_push C C' d HE) as HE'.
   eapply h_lam; eauto.
 - intros C d B sd s HD IHD Hle HB IHB C' HE HC'.
   pose proof (IHD C' HE HC') as HD'.
   assert (HW:WfCtx (push_local d C')) by (eapply ctx_local; eauto).
   pose proof (embedding_push C C' d HE) as HE'.
   eapply h_pi; eauto using embedding_stage_le.
 - intros C d P M B B' HM IHM HD IHD Hsub C' HE HC'. eapply h_elim; eauto.
 - intros C mode E T s HC IH HT IHT HE IHE C' Hemb HC'.
   eapply h_seal; eauto using native_project_wf,embedding_project.
 - intros C M A B s HM IHM Hc HB IHB C' HE HC'. eapply ty_cumul; eauto using embedding_cumul.
Qed.
Theorem native_embedding_typing C M T C' :
 HasType C M T -> ContextEmbedding C C' -> WfCtx C' -> HasType C' M T.
Proof. intros HT; exact ((proj2 (proj2 embedding_typing_mutual)) C M T HT C'). Qed.
Theorem native_embedding_check C d q C' :
 Check C d q -> ContextEmbedding C C' -> WfCtx C' -> Check C' d q.
Proof. intros HC; exact ((proj1 (proj2 embedding_typing_mutual)) C d q HC C'). Qed.
Theorem native_seal_erasure_typing C mode M T :
 WfCtx C -> HasType (project_ctx (Seal mode) C) M T -> HasType C M T.
Proof. intros HW HT; eapply native_embedding_typing; eauto using project_embedding. Qed.
