(** Projecting a well-formed context through any seal preserves well-formedness. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.

Lemma stage_check_stage_layer_eq C C' D q :
  stages C=stages C' -> StageCheck C D q <-> StageCheck C' D q.
Proof. destruct C,C'; simpl; intro E; subst; reflexivity. Qed.

Lemma native_pad_ctx_assoc C rs rt qs qt :
  pad_ctx qs qt (pad_ctx rs rt C)=pad_ctx (rs+qs) (rt+qt) C.
Proof.
  destruct C as [[sf [sc] sl] [tf [tc] tl]].
  unfold pad_ctx,pad_layer,d_shift; simpl; f_equal; f_equal; f_equal; lia.
Qed.
Lemma native_wfctx_pad_empty_locals C rs rt :
  WfCtx C -> depth_stage C=0 -> depth_term C=0 -> WfCtx (pad_ctx rs rt C).
Proof.
  intros H; destruct H; intros Hs Ht.
  - apply ctx_emp.
  - rewrite native_pad_ctx_assoc; eapply ctx_free_pad; eauto.
  - destruct d; discriminate.
Qed.
Lemma project_emp_none C : project_ctx (Seal None) C = emp_ctx d0 d0.
Proof. destruct C; reflexivity. Qed.

Theorem native_project_wf C : WfCtx C -> forall mode, WfCtx (project_ctx (Seal mode) C).
Proof.
  intro H. induction H using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
  - intros [[ks kt]|]; try destruct ks,kt; apply ctx_emp.
  - intros [[ks kt]|]; [|rewrite project_emp_none; apply ctx_emp].
    destruct C as [[sg si sl] [tg ti tl]].
    change (length sl=0%nat) in e. change (length tl=0%nat) in e0.
    apply length_zero_iff_nil in e,e0; subst sl tl.
    destruct d as [D|A].
    + assert (HP : WfCtx (project_ctx (Seal (Some (ks,kt))) (mkContext (mkLayer sg si []) (mkLayer tg ti [])))) by apply IHWfCtx.
      assert (HE : stages (mkContext (mkLayer sg si []) (mkLayer tg ti [])) =
          stages (project_ctx (Seal (Some (ks,kt))) (mkContext (mkLayer sg si []) (mkLayer tg ti [])))).
      { destruct ks,kt; reflexivity. }
      assert (HD : Check (project_ctx (Seal (Some (ks,kt))) (mkContext (mkLayer sg si []) (mkLayer tg ti [])))
         (StageDomain D) (inl s)).
      { inversion c; subst. apply check_stg; [exact HP|].
        apply (proj1 (stage_check_stage_layer_eq _ _ _ _ HE)); assumption. }
      destruct ks,kt.
      all: first [exact (ctx_free_pad _ (StageDomain D) s rs rt HP eq_refl eq_refl HD) |
                  exact (ctx_free_pad _ (StageDomain D) s rs 0 HP eq_refl eq_refl HD)].
    + destruct kt.
      * destruct ks; eapply ctx_free_pad; eauto; reflexivity.
      * change (WfCtx (pad_ctx rs 0 (project_ctx (Seal (Some (ks,false))) (mkContext (mkLayer sg si []) (mkLayer tg ti []))))).
        apply native_wfctx_pad_empty_locals; [apply IHWfCtx|destruct ks; reflexivity|reflexivity].
  - intros [[ks kt]|]; [|rewrite project_emp_none; apply ctx_emp].
    destruct d as [D|A].
    + destruct ks.
      * assert (HP : WfCtx (project_ctx (Seal (Some (true,kt))) C)) by apply IHWfCtx.
        change (WfCtx (push_local (StageDomain D) (project_ctx (Seal (Some (true,kt))) C))).
        eapply ctx_local; [exact HP|].
        inversion c; subst; apply check_stg; [exact HP|].
        assert (HE : stages C = stages (project_ctx (Seal (Some (true,kt))) C)) by (destruct kt,C as [[] []]; reflexivity).
        apply (proj1 (stage_check_stage_layer_eq _ _ _ _ HE)); exact H3.
      * change (WfCtx (project_ctx (Seal (Some (false,kt))) C)); apply IHWfCtx.
    + change (WfCtx (project_ctx (Seal (Some (ks,kt))) C)); apply IHWfCtx.
Qed.
