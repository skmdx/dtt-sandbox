(** Conversion of a local declaration, including all subsequent binders.
    We store the well-formedness witnesses for extensions on the target
    side, rather than trying to recover an ambiguous two-axis history. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeTermWeakening NativeContextEmbedding NativeCumulativity NativeCoherence NativeContextProjection.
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
Theorem local_change_typing_mutual (sw:StageWeakeningHere) (cv:StageLiftConv) :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C', LocalChange C C' -> Check C' d q) /\
 (forall C M T, HasType C M T -> forall C', LocalChange C C' -> HasType C' M T).
Proof.
 apply typing_ind; try (intros; exact I).
 - intros C D q HC IH HS C' H. apply check_stg; eauto using local_change_target,local_change_stage_check.
 - intros C A q HT IH C' H. apply check_tm; auto.
 - intros C hd T HW IH HT C' H. eapply local_change_head; eauto.
 - intros C d M B sd sc HD IHD HB IHB HM IHM C' H.
   pose proof (IHD _ H) as HD'. pose proof (change_push _ _ _ _ H HD') as H'.
   eapply h_lam; eauto.
 - intros C d B sd s HD IHD Hle HB IHB C' H.
   pose proof (IHD _ H) as HD'. pose proof (change_push _ _ _ _ H HD') as H'.
   eapply h_pi; eauto using local_change_stage_le.
 - intros C d P M B B' HM IHM HD IHD Hsub C' H. eapply h_elim; eauto.
 - intros C mode E T s HW IH HT IHT HE IHE C' H.
   eapply h_seal; [eauto using local_change_target|rewrite <- (local_change_project _ _ H mode); exact HT|rewrite <- (local_change_project _ _ H mode); exact HE].
 - intros C M A B s HM IHM Hc HB IHB C' H.
   eapply ty_cumul; eauto using local_change_cumul.
Qed.
Theorem native_context_conversion (sw:StageWeakeningHere) (cv:StageLiftConv) C C' M T :
 LocalChange C C' -> HasType C M T -> HasType C' M T.
Proof. intros H HT; exact (proj2 (proj2 (local_change_typing_mutual sw cv)) C M T HT C' H). Qed.

From VTape Require Import NativeStageWeakening.
Theorem native_context_conversion_proven C C' M T :
 LocalChange C C' -> HasType C M T -> HasType C' M T.
Proof. exact (native_context_conversion native_stage_weakening_here (native_conv_lift_stage 0) C C' M T). Qed.
