(** * Type validity reduces to concrete context lookup validity, typed
    substitution at a universe, and seal projection weakening. The ordinal
    bounds and introduction/inversion cases have no opaque hypotheses. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeTypeValidityBounds
 NativeTypingInversion NativeCumulativity.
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

