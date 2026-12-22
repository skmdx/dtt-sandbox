From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma check_inl_context_wf C d s : Check C d (inl s) -> WfCtx C.
Proof. intro H; inversion H; subst; eauto using typing_context_wf. Qed.

Lemma typed_univ_expr_wf C M T :
 HasType C M T -> forall s, M=univ s -> StageWf C s.
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros u Hterm; try solve [destruct M; discriminate|destruct B; discriminate|destruct E; discriminate].
 - destruct hd as [[|] s|v]; inversion Hterm; subst. destruct h as [t [Hlt _]]. exact (proj1 Hlt).
 - eauto.
Qed.
Lemma univ_expr_wf C s T : HasType C (univ s) T -> StageWf C s.
Proof. intro H; eapply typed_univ_expr_wf; [exact H|reflexivity]. Qed.

Lemma stage_le_literal_tier C s k :
 StageWf C s ->
 (forall F B, ValidStageVal C F B -> ord_tier (eval_stage F B s) < k) ->
 StageLe C s (literal_limit k).
Proof.
 intros Hs H; split; [exact Hs|split; [apply literal_limit_wf|]].
 intros F B HV; left. specialize (H F B HV).
 cbn [literal_limit eval_stage ord_lim ord_add ord_tier base offset]; exact H.
Qed.
Theorem stage_common_limit C C' s t :
 WfCtx C -> WfCtx C' -> StageWf C s -> StageWf C' t ->
 exists k, StageLe C s (literal_limit k) /\ StageLe C' t (literal_limit k).
Proof.
 intros HC HC' Hs Ht.
 destruct (stage_wf_uniform_tier C s HC Hs) as [k Hk].
 destruct (stage_wf_uniform_tier C' t HC' Ht) as [l Hl].
 exists (Nat.max k l); split; apply stage_le_literal_tier; auto;
 intros F B HV; [specialize (Hk F B HV)|specialize (Hl F B HV)]; lia.
Qed.

Lemma stage_wf_univ_raw C s : StageWf C s -> raw_wf (univ s).
Proof.
 intros [H _]. exists (depth_stage C),0. exact H.
Qed.
Lemma stage_wf_univ_conv_refl C s : StageWf C s -> Conv (univ s) (univ s).
Proof.
 intros H. pose proof (stage_wf_univ_raw C s H) as Hraw.
 repeat split; auto. exists (univ s); repeat split; auto using steps_refl.
Qed.
Lemma stage_le_cumul_native C s t : StageLe C s t -> Cumul C (univ s) (univ t).
Proof.
 intros H; right. exists s,t; split; [apply (stage_wf_univ_conv_refl C s (proj1 H))|].
 split; [exact H|apply (stage_wf_univ_conv_refl C t (proj1 (proj2 H)))].
Qed.
Lemma literal_limit_typed C k : WfCtx C ->
 HasType C (univ (literal_limit k)) (univ (literal_limit (S k))).
Proof.
 intros HC. apply h_head; [exact HC|].
 exists (literal_limit (S k)); split; [|reflexivity].
 split; [apply literal_limit_wf|split; [apply literal_limit_wf|]].
 intros F B HV. unfold literal_limit,eval_stage,ord_lt,ord_le,ord_add,ord_lim; simpl; lia.
Qed.

Theorem lambda_product_valid_from_ranks C d B sd sc :
 Check C d (inl sd) -> HasType (push_local d C) B (univ sc) ->
 StageWf C sd -> StageWf (push_local d C) sc ->
 exists s, HasType C (domain_cell Pi d |>> B) (univ s).
Proof.
 intros HD HB Hsd Hsc.
 pose proof (check_inl_context_wf _ _ _ HD) as HC.
 pose proof (typing_context_wf _ _ _ HB) as HCb.
 destruct (stage_common_limit C (push_local d C) sd sc HC HCb Hsd Hsc) as [k [HDk HBk]].
 exists (literal_limit k). eapply (h_pi C d B sd (literal_limit k)); [exact HD|exact HDk|].
 assert (E : lift Stage (domain_delta d) 0 (univ (literal_limit k)) = univ (literal_limit k)) by (destruct d; reflexivity).
 rewrite E. eapply ty_cumul.
 - exact HB.
 - now apply stage_le_cumul_native.
 - apply literal_limit_typed; exact HCb.
Qed.

(** * Type validity reduces to concrete context lookup validity, typed
    substitution at a universe, and seal projection weakening. The ordinal
    bounds and introduction/inversion cases have no opaque hypotheses. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeTypingInversion NativeCumulativity.
Import Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition stage_successor (s : StageExpr) := mkStage (base s) (S (offset s)).
Lemma stage_successor_wf C s : StageWf C s -> StageWf C (stage_successor s).
Proof. destruct s; exact (fun H=>H). Qed.
Lemma stage_successor_lt C s : StageWf C s -> StageLt C s (stage_successor s).
Proof.
 intro H. split; [exact H|split; [now apply stage_successor_wf|]].
 intros F B HV. destruct s as [[n|[x|i]] off];
 unfold eval_stage,stage_successor,ord_lt,ord_le,ord_add,ord_lim; simpl; try lia.
Qed.
Lemma universe_wellformed_from_stage C s : WfCtx C -> StageWf C s ->
 exists t, HasType C (univ s) (univ t).
Proof.
 intros HC Hs. exists (stage_successor s). apply h_head; [exact HC|].
 exists (stage_successor s); split; [now apply stage_successor_lt|reflexivity].
Qed.

Definition NativeLookupValidity :=
 forall C v T, WfCtx C -> HeadType C (TermCoord v) T ->
 exists s, HasType C T (univ s).
Definition NativeTypeSubstValidity :=
 forall C d P B s B', Check C d (inr P) ->
 HasType (push_local d C) B (univ s) ->
 sub (domain_axis d) P 0 B=Some B' -> exists t, HasType C B' (univ t).
Definition NativeSealTypeWeakening :=
 forall C mode T s, WfCtx C -> HasType (project_ctx (Seal mode) C) T (univ s) ->
 HasType C T (univ s).
Definition NativeTypeValidity :=
 forall C M T, HasType C M T -> exists s, HasType C T (univ s).
Definition CheckRankWf C (d : Domain) (q : Query) :=
 match q with inl s => StageWf C s | inr _ => True end.

Theorem native_type_validity_mutual
 (lookupvalid : NativeLookupValidity)
 (subvalid : NativeTypeSubstValidity)
 (sealweak : NativeSealTypeWeakening) :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> CheckRankWf C d q) /\
 NativeTypeValidity.
Proof.
 apply typing_ind.
 - exact (fun _ _=>I).
 - intros; exact I.
 - intros; exact I.
 - intros C d q HC IH HS. destruct q as [s|P]; [|exact I].
   destruct HS as [-> [[Hup _] _]]. exact Hup.
 - intros C A q HT IH. destruct q as [s|P]; [|exact I].
   cbn [query_type] in IH. destruct IH as [t Ht]. eapply univ_expr_wf; exact Ht.
 - intros C hd T HC IH HH. destruct hd as [[|] s|v]; try contradiction.
   + destruct HH as [t [Hlt ->]]. apply universe_wellformed_from_stage; [exact HC|exact (proj1 (proj2 Hlt))].
   + eapply lookupvalid; eauto.
 - intros C d M B sd sc HD IHD HB IHB HM IHM.
   apply (lambda_product_valid_from_ranks C d B sd sc HD HB IHD).
   destruct IHB as [s Hs]. eapply univ_expr_wf; exact Hs.
 - intros C d B sd s HD IHD Hle HB IHB.
   apply universe_wellformed_from_stage; [eapply check_inl_context_wf; exact HD|exact (proj1 (proj2 Hle))].
 - intros C d P M B B' HM IHM HD IHD Hsub.
   destruct IHM as [s HPi]. apply pi_formation in HPi as [sd [sc [_ [_ HB]]]].
   change (HasType (push_local d C) B (univ (lift_stage (domain_delta d) 0 sc))) in HB.
   eapply subvalid; eauto.
 - intros C mode E T s HC IHC HT IHT HE IHE.
   exists s. eapply sealweak; eauto.
 - intros C M A B s HM IHM HC HB IHB. exists s; exact HB.
Qed.
Corollary native_type_validity
 (lookupvalid : NativeLookupValidity)
 (subvalid : NativeTypeSubstValidity)
 (sealweak : NativeSealTypeWeakening) :
 NativeTypeValidity.
Proof. exact (proj2 (proj2 (native_type_validity_mutual lookupvalid subvalid sealweak))). Qed.
