From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStrictReduction AlgebraicRegression.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).
Definition ContractPlus M N := exists K, Contract1 M K /\ ContractSteps K N.

Lemma strict_parallel_plus M N : Step M N -> M <> N -> ContractPlus M N.
Proof.
 intros HS Hneq. pose proof (parallel_sequentializes _ _ HS) as H.
 inversion H; subst; [contradiction|eexists; eauto].
Qed.
Lemma contract_steps_preserve_plus_acc M N :
 ContractSteps M N -> Acc (fun N M => ContractPlus M N) M ->
 Acc (fun N M => ContractPlus M N) N.
Proof.
 induction 1 as [M|M K N Hstep Hrest IH]; intros H; [exact H|].
 apply IH. eapply Acc_inv; [exact H|]. exists K; split; [exact Hstep|constructor].
Qed.
Lemma contract_sn_plus_acc M : ContractSN M -> Acc (fun N M => ContractPlus M N) M.
Proof.
 intro H; induction H as [M HA IH].
 constructor. intros N [K [HK Hsteps]].
 eapply contract_steps_preserve_plus_acc; [exact Hsteps|apply IH; exact HK].
Qed.
Definition StrictParallel M N := Step M N /\ M <> N.
Lemma contract_sn_strict_parallel M :
 ContractSN M -> Acc (fun N M => StrictParallel M N) M.
Proof.
 intro H; apply contract_sn_plus_acc in H.
 induction H as [M HA IH]. constructor. intros N [Hstep Hneq].
 apply IH. now apply strict_parallel_plus.
Qed.

Definition strict_stage_decl := mkDecl false (level 1) [].
Definition strict_stage_ctx := push_local (StageDomain strict_stage_decl) empty.
Definition stage_var0 := mkStage (StageVar (BVar 0)) 0.

Lemma strict_stage_decl_inhabited : Inhabited empty strict_stage_decl.
Proof.
 split.
 - split; [apply level_wf|constructor].
 - intros F B HV; exists ord_zero. unfold sat_decl,strict_stage_decl; cbn [limiting upper lowers].
   split; [discriminate|split; [|constructor]].
   unfold ord_lt,ord_le,ord_add,eval_stage,level,ord_lim,ord_zero; simpl; lia.
Qed.
Lemma strict_stage_dom : Check empty (StageDomain strict_stage_decl) (inl (level 1)).
Proof. apply check_stg; [apply ctx_emp|split; [reflexivity|apply strict_stage_decl_inhabited]]. Qed.
Lemma strict_stage_ctx_wf : WfCtx strict_stage_ctx.
Proof. unfold strict_stage_ctx; eapply ctx_local; [apply ctx_emp|apply strict_stage_dom]. Qed.
Lemma strict_stage_var_lt : StageLt strict_stage_ctx stage_var0 (level 1).
Proof.
 split; [split; [reflexivity|exact I]|split; [apply level_wf|]].
 intros F B HV. destruct HV as [_ Hlocal].
 specialize (Hlocal 0 strict_stage_decl).
 assert (Hdepth : 0 < depth_stage strict_stage_ctx) by (cbv [strict_stage_ctx depth_stage empty emp_ctx push_local append_local map_local local_decls stages terms]; simpl; lia).
 specialize (Hlocal Hdepth eq_refl).
 destruct Hlocal as [_ [Hlt _]].
 change (ord_lt (ord_add (B 0) 0) (eval_stage F B (level 1))).
 destruct (B 0) as [tier fin] eqn:E. unfold ord_add at 1; simpl. rewrite Nat.add_0_r.
 exact Hlt.
Qed.
Lemma strict_stage_fun_typed :
 HasType empty strict_stage_fun (domain_cell Pi (StageDomain strict_stage_decl) |>> U 1).
Proof.
 change (HasType empty (domain_cell Lambda (StageDomain strict_stage_decl) |>> univ stage_var0)
                    (domain_cell Pi (StageDomain strict_stage_decl) |>> U 1)).
 apply (h_lam empty (StageDomain strict_stage_decl) (univ stage_var0) (U 1) (level 1) (level 2)).
 - exact strict_stage_dom.
 - apply univ_type; [apply strict_stage_ctx_wf|lia].
 - apply h_head; [apply strict_stage_ctx_wf|].
   exists (level 1); split; [apply strict_stage_var_lt|reflexivity].
Qed.
Lemma strict_stage_arg : Check empty (StageDomain strict_stage_decl) (inr (stage (level 0))).
Proof.
 apply check_stg; [apply ctx_emp|]. exists (level 0); split; [reflexivity|].
 split; [apply level_wf|split; [apply strict_stage_decl_inhabited|]].
 intros F B HV. unfold sat_decl,strict_stage_decl; cbn [limiting upper lowers].
 split; [discriminate|split; [|constructor]].
 unfold ord_lt,ord_le,ord_add,eval_stage,level,ord_lim,ord_zero; simpl; lia.
Qed.
Example strict_stage_beta_typed :
 HasType empty (cell_apply Stage (stage (level 0)) |>> strict_stage_fun) (U 1).
Proof. exact (h_elim empty (StageDomain strict_stage_decl) (stage (level 0)) strict_stage_fun (U 1) (U 1) strict_stage_fun_typed strict_stage_arg eq_refl). Qed.

