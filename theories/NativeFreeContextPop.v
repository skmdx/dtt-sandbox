From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeStageDecision NativeStageValuation
 NativeContextProjection NativeContextEmbedding NativeNormalValidityDecision
 NativeFormationDecision NativeStrictReduction NativeContractEnumeration NativeStageContextDecision.
Import ListNotations Algebraic.
Local Open Scope nat_scope.
Definition free_ctx (F:list(D*StageDecl)) sf (G:list(D*tm)) tf :=
 mkContext (mkLayer F sf []) (mkLayer G tf []).
Lemma pad_context_embedding C rs rt : ContextEmbedding C (pad_ctx rs rt C).
Proof. constructor; simpl; intros; auto using d_lt_shift_native. Qed.
Lemma free_ctx_pad F sf G tf rs rt :
 pad_ctx rs rt (free_ctx F sf G tf) =
 free_ctx F (d_shift sf (Z.of_nat rs)) G (d_shift tf (Z.of_nat rt)).
Proof. reflexivity. Qed.
Definition FreeStagePop F sf G tf : Prop :=
 match F with
 | []=>False
 | (x,d)::rest=>d_lt x sf /\ WfCtx (free_ctx rest x G tf) /\ Inhabited (free_ctx rest x G tf) d
 end.
Definition FreeTermPop F sf G tf : Prop :=
 match G with
 | []=>False
 | (x,A)::rest=>d_lt x tf /\ WfCtx (free_ctx F sf rest x) /\ ValidTarget (free_ctx F sf rest x) A
 end.
Lemma free_stage_pop_sound F sf G tf : FreeStagePop F sf G tf -> WfCtx (free_ctx F sf G tf).
Proof.
 destruct F as [|[x d] F]; cbn [FreeStagePop]; [contradiction|].
 intros [Hlt [HW HD]].
 destruct (stage_only_free_pad_amount _ _ Hlt) as [rs E].
 pose proof (ctx_free_pad (free_ctx F x G tf) (StageDomain d) (upper d) rs 0 HW eq_refl eq_refl
   (check_stg _ d (inl (upper d)) HW (conj eq_refl HD))) as H.
 change (WfCtx (free_ctx ((x,d)::F) (d_shift (d_shift x 1%Z) (Z.of_nat rs)) G (d_shift tf 0%Z))) in H.
 rewrite E,stage_only_cursor_zero in H; exact H.
Qed.
Lemma free_term_pop_sound F sf G tf : FreeTermPop F sf G tf -> WfCtx (free_ctx F sf G tf).
Proof.
 destruct G as [|[x A] G]; cbn [FreeTermPop]; [contradiction|].
 intros [Hlt [HW [r HA]]].
 destruct (stage_only_free_pad_amount _ _ Hlt) as [rt E].
 pose proof (ctx_free_pad (free_ctx F sf G x) (TermDomain A) r 0 rt HW eq_refl eq_refl
  (check_tm _ A (inl r) HA)) as H.
 change (WfCtx (free_ctx F (d_shift sf 0%Z) ((x,A)::G) (d_shift (d_shift x 1%Z) (Z.of_nat rt)))) in H.
 rewrite E,stage_only_cursor_zero in H; exact H.
Qed.
Lemma free_pop_complete C :
 WfCtx C -> depth_stage C=0 -> depth_term C=0 ->
 let F:=free_decls (stages C) in let sf:=next_free (stages C) in
 let G:=free_decls (terms C) in let tf:=next_free (terms C) in
 (F=[] /\ G=[]) \/ FreeStagePop F sf G tf \/ FreeTermPop F sf G tf.
Proof.
 intro H; destruct H; intros HdepthS HdepthT.
 - now left.
 - destruct C as [[F sf L] [G tf K]].
   change (length L=0) in H0; change (length K=0) in H1.
   apply length_zero_iff_nil in H0,H1; subst L K.
   change (WfCtx (free_ctx F sf G tf)) in H.
   destruct d as [d|A].
   + right; left. cbn [push_free pad_ctx append_free pad_layer free_decls stages terms next_free FreeStagePop].
     split; [apply d_lt_next_native|].
     pose proof (native_wfctx_pad_empty_locals (free_ctx F sf G tf) 0 rt H eq_refl eq_refl) as Hpad.
     pose proof (pad_context_embedding (free_ctx F sf G tf) 0 rt) as HE.
     assert (Hc : Check (pad_ctx 0 rt (free_ctx F sf G tf)) (StageDomain d) (inl s)).
     { eapply native_embedding_check; eauto. }
     rewrite free_ctx_pad,stage_only_cursor_zero in Hpad,Hc.
     split; [exact Hpad|eapply checked_stage_inhabited; exact Hc].
   + right; right. cbn [push_free pad_ctx append_free pad_layer free_decls stages terms next_free FreeTermPop].
     split; [apply d_lt_next_native|].
     pose proof (native_wfctx_pad_empty_locals (free_ctx F sf G tf) rs 0 H eq_refl eq_refl) as Hpad.
     pose proof (pad_context_embedding (free_ctx F sf G tf) rs 0) as HE.
     assert (Hc : Check (pad_ctx rs 0 (free_ctx F sf G tf)) (TermDomain A) (inl s)).
     { eapply native_embedding_check; eauto. }
     rewrite free_ctx_pad,stage_only_cursor_zero in Hpad,Hc.
     split; [exact Hpad|]. inversion Hc; subst; exists s; assumption.
 - destruct d; discriminate.
Qed.
Lemma free_ctx_pop_iff F sf G tf :
 WfCtx (free_ctx F sf G tf) <-> (F=[] /\ G=[]) \/ FreeStagePop F sf G tf \/ FreeTermPop F sf G tf.
Proof.
 split.
 - intro H; exact (free_pop_complete _ H eq_refl eq_refl).
 - intros [[-> ->]|[H|H]]; [apply ctx_emp|now apply free_stage_pop_sound|now apply free_term_pop_sound].
Qed.

Print Assumptions free_ctx_pop_iff.
