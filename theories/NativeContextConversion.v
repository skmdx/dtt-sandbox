(** Scope-preserving context extensions; no renaming is required when a
    dropped scope is restored and existing de Bruijn indices are unchanged. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeTypingTransport NativeStageValuation NativeFreeStageTyping.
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
Lemma embedding_identity_transport_laws :
  IdentityTransportLaws (fun C C' => ContextEmbedding C C' /\ WfCtx C').
Proof.
  constructor.
  - intros C C' [_ HC']; exact HC'.
  - intros C C' d r [HE HC'] HC HD.
    split; [now apply embedding_push|eapply ctx_local; eauto].
  - intros C C' d q [HE _] HC HS; eapply embedding_stage_check; eauto.
  - intros C C' hd T [HE HC'] HC HH; apply h_head; eauto using embedding_head.
  - intros C C' s t [HE _] H; eapply embedding_stage_le; eauto.
  - intros C C' A B r [HE _] HC HT; eapply embedding_cumul; eauto.
  - intros C C' mode [HE HC']; left; split; eauto using embedding_project,native_project_wf.
Qed.
Theorem embedding_typing_mutual :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C', ContextEmbedding C C' -> WfCtx C' -> Check C' d q) /\
 (forall C M T, HasType C M T -> forall C', ContextEmbedding C C' -> WfCtx C' -> HasType C' M T).
Proof.
  destruct (identity_typing_transport _ embedding_identity_transport_laws) as [HC HT].
  split; [intros; exact I|split; intros; [eapply HC|eapply HT]; eauto].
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

(** Conversion of a local declaration, including all subsequent binders.
    We store the well-formedness witnesses for extensions on the target
    side, rather than trying to recover an ambiguous two-axis history. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeTypingTransport NativeTermWeakening NativeCumulativity NativeCoherence NativeStageValuation.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Inductive LocalChange : Context -> Context -> Prop :=
| change_base C A A' s s' :
 Check C (TermDomain A) (inl s) ->
 Check C (TermDomain A') (inl s') -> Conv A A' ->
 LocalChange (push_local (TermDomain A) C) (push_local (TermDomain A') C)
| change_push C C' d s : LocalChange C C' -> Check C' d (inl s) ->
 LocalChange (push_local d C) (push_local d C').

Lemma local_change_target C C' : LocalChange C C' -> WfCtx C'.
Proof.
 intro H; induction H.
 - eapply ctx_local; [eapply termweak_check_context; eauto|eassumption].
 - eapply ctx_local; eauto.
Qed.
Lemma local_change_stage C C' : LocalChange C C' -> stages C=stages C'.
Proof. induction 1; [reflexivity|destruct d; cbn; congruence]. Qed.
Lemma local_change_free C C' : LocalChange C C' ->
 free_decls (terms C)=free_decls (terms C') /\ next_free (terms C)=next_free (terms C').
Proof. induction 1; [split; reflexivity|destruct d; exact IHLocalChange]. Qed.
Lemma local_change_project C C' : LocalChange C C' -> forall mode,
 project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Proof.
 intros H mode. pose proof (local_change_stage _ _ H) as Hs.
 pose proof (local_change_free _ _ H) as [Hf Hc].
 destruct C as [S [l c L]], C' as [S' [l' c' L']]; cbn in *; subst.
 destruct mode as [[s t]|]; try destruct s,t; reflexivity.
Qed.
Definition LookupChanged C C' :=
 forall i A, lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
 exists A', lookup_local (lift Term 1 0) (local_decls (terms C')) i=Some A' /\
 (A=A' \/ (Conv A' A /\ exists s, HasType C' A (univ s))).

Definition StageWeakeningHere := forall C M T D s,
 HasType C M T -> Check C (StageDomain D) (inl s) ->
 HasType (push_local (StageDomain D) C) (lift Stage 1 0 M) (lift Stage 1 0 T).
Definition StageLiftConv := forall M N, Conv M N -> Conv (lift Stage 1 0 M) (lift Stage 1 0 N).

Lemma lookup_changed_base C A A' s s' :
 Check C (TermDomain A) (inl s) -> Check C (TermDomain A') (inl s') -> Conv A A' ->
 LookupChanged (push_local (TermDomain A) C) (push_local (TermDomain A') C).
Proof.
 intros HA HA' HC [|i] T E; cbn in E.
 - inversion E; subst. exists (lift Term 1 0 A'); split; [reflexivity|right].
   split.
   + apply native_conv_lift_term; now apply native_conv_sym.
   + exists s. inversion HA; subst. change (HasType (push_local (TermDomain A') C) (lift Term 1 0 A) (lift Term 1 0 (univ s))). eapply native_term_weakening_here; eauto.
 - destruct (lookup_local _ _ i) as [v|] eqn:Hv; try discriminate.
   inversion E; subst; exists (lift Term 1 0 v); split.
   + cbn; now rewrite Hv.
   + auto.
Qed.
Lemma lookup_changed_term C C' A s :
 LookupChanged C C' -> Check C' (TermDomain A) (inl s) ->
 LookupChanged (push_local (TermDomain A) C) (push_local (TermDomain A) C').
Proof.
 intros H HA [|i] T E; cbn in E.
 - inversion E; subst; exists (lift Term 1 0 A); split; auto.
 - destruct (lookup_local _ _ i) as [v|] eqn:Hv; try discriminate.
   inversion E; subst; destruct (H i _ Hv) as [w [Hw [->|[HC [t HT]]]]].
   + exists (lift Term 1 0 w); cbn; rewrite Hw; auto.
   + exists (lift Term 1 0 w); split; [cbn; now rewrite Hw|right].
     split; [now apply native_conv_lift_term|].
     exists t. change (HasType (push_local (TermDomain A) C') (lift Term 1 0 v) (lift Term 1 0 (univ t))). eapply native_term_weakening_here; eauto.
Qed.
Lemma lookup_changed_stage (sw:StageWeakeningHere) (cv:StageLiftConv) C C' D s :
 LookupChanged C C' -> Check C' (StageDomain D) (inl s) ->
 LookupChanged (push_local (StageDomain D) C) (push_local (StageDomain D) C').
Proof.
 intros H HD i T E; cbn [push_local terms local_decls map_local] in E.
 rewrite lookup_local_map_comm in E by (intro x; apply native_stage_term_lift_comm).
 destruct (lookup_local _ _ i) as [v|] eqn:Hv; try discriminate.
 inversion E; subst; destruct (H i _ Hv) as [w [Hw [->|[HC [t HT]]]]];
 exists (lift Stage 1 0 w); split.
 - cbn [push_local terms local_decls map_local]. rewrite lookup_local_map_comm by (intro x; apply native_stage_term_lift_comm); now rewrite Hw.
 - auto.
 - cbn [push_local terms local_decls map_local]. rewrite lookup_local_map_comm by (intro x; apply native_stage_term_lift_comm); now rewrite Hw.
 - right; split; [now apply cv|].
   exists (lift_stage 1 0 t). change (HasType (push_local (StageDomain D) C') (lift Stage 1 0 v) (lift Stage 1 0 (univ t))). eapply sw; eauto.
Qed.
Lemma local_change_lookup (sw:StageWeakeningHere) (cv:StageLiftConv) C C' :
 LocalChange C C' -> LookupChanged C C'.
Proof.
 induction 1; [eapply lookup_changed_base; eauto|].
 destruct d; eauto using lookup_changed_stage,lookup_changed_term.
Qed.
Lemma local_change_stage_check C C' D q : LocalChange C C' ->
 StageCheck C D q -> StageCheck C' D q.
Proof. intros H; apply (proj1 (stage_check_stage_layer_eq C C' D q (local_change_stage _ _ H))). Qed.
Lemma local_change_stage_le C C' s t : LocalChange C C' -> StageLe C s t -> StageLe C' s t.
Proof. intro H; pose proof (local_change_stage _ _ H) as E; destruct C,C'; simpl in E; subst; exact (fun H=>H). Qed.
Lemma local_change_cumul C C' A B : LocalChange C C' -> Cumul C A B -> Cumul C' A B.
Proof. intros H [HC|[s [t [Ha [Hle Hb]]]]]; [left; assumption|right; exists s,t; eauto using local_change_stage_le]. Qed.
Lemma local_change_head (sw:StageWeakeningHere) (cv:StageLiftConv) C C' hd T :
 LocalChange C C' -> HeadType C hd T -> HasType C' (Node [] hd) T.
Proof.
 intros H Hhead. pose proof (local_change_target _ _ H) as HW.
 destruct hd as [[|] s|[x|i]]; cbn in Hhead; [contradiction| | |].
 - apply h_head; [exact HW|].
   pose proof (local_change_stage _ _ H) as E; destruct C,C'; simpl in E; subst; exact Hhead.
 - pose proof (local_change_free _ _ H) as [Ef Ec].
   apply h_head; [exact HW|]. cbn. now rewrite <- Ef, <- Ec.
 - destruct (local_change_lookup sw cv _ _ H i _ Hhead) as [T' [HT' [->|[HC [s HT]]]]].
   + apply h_head; auto.
   + eapply ty_cumul; [apply h_head; eauto|left; exact HC|exact HT].
Qed.
Lemma local_change_identity_transport_laws (sw:StageWeakeningHere) (cv:StageLiftConv) :
  IdentityTransportLaws LocalChange.
Proof.
  constructor.
  - intros; eauto using local_change_target.
  - intros; eauto using change_push.
  - intros; eauto using local_change_stage_check.
  - intros; eauto using local_change_head.
  - intros; eauto using local_change_stage_le.
  - intros; eauto using local_change_cumul.
  - intros; right; eauto using local_change_project.
Qed.
Theorem local_change_typing_mutual (sw:StageWeakeningHere) (cv:StageLiftConv) :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C', LocalChange C C' -> Check C' d q) /\
 (forall C M T, HasType C M T -> forall C', LocalChange C C' -> HasType C' M T).
Proof.
  destruct (identity_typing_transport _ (local_change_identity_transport_laws sw cv)) as [HC HT].
  split; [intros; exact I|split; assumption].
Qed.
Theorem native_context_conversion (sw:StageWeakeningHere) (cv:StageLiftConv) C C' M T :
 LocalChange C C' -> HasType C M T -> HasType C' M T.
Proof. intros H HT; exact (proj2 (proj2 (local_change_typing_mutual sw cv)) C M T HT C' H). Qed.

From VTape Require Import NativeTermWeakening.
Theorem native_context_conversion_proven C C' M T :
 LocalChange C C' -> HasType C M T -> HasType C' M T.
Proof. exact (native_context_conversion native_stage_weakening_here (native_conv_lift_stage 0) C C' M T). Qed.
