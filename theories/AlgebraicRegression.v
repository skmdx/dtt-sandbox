(** * Independent regression suite; no reference import. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition level k := mkStage (Ordinal 0) k.
Definition U k := univ (level k).
Definition ID := cell_term Pi (U 1) |>> U 1.
Definition P := cell_term Lambda (U 1) |>> var (BVar 0).
Definition S := cell_apply Term (U 0) |>>
  cell_apply Term P |>>
  cell_term Lambda ID |>>
  cell_apply Term (U 1) |>>
  cell_term Lambda (U 2) |>>
  var (BVar 1).
Definition empty := emp_ctx d0 d0.

Lemma level_wf C k : StageWf C (level k).
Proof. split; reflexivity || exact I. Qed.
Lemma level_le C k l : k <= l -> StageLe C (level k) (level l).
Proof.
  intro H; repeat split; try apply level_wf.
  intros F B _; unfold eval_stage,ord_le,ord_add,ord_lim,level; simpl; right; lia.
Qed.
Lemma level_lt C k l : k < l -> StageLt C (level k) (level l).
Proof.
  intro H; repeat split; try apply level_wf.
  intros F B _; unfold eval_stage,ord_lt,ord_le,ord_add,ord_lim,level; simpl; right; lia.
Qed.
Lemma univ_type C k l : WfCtx C -> k < l -> HasType C (U k) (U l).
Proof. intros H L; apply h_head; [exact H|exists (level l); split; [apply level_lt; exact L|reflexivity]]. Qed.
Lemma dom_type C A s : HasType C A (univ s) -> Check C (TermDomain A) (inl s).
Proof. exact (check_tm C A (inl s)). Qed.
Lemma extend C d s : WfCtx C -> Check C d (inl s) -> WfCtx (push_local d C).
Proof. apply ctx_local. Qed.
Lemma term_var C i T : WfCtx C ->
  lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some T ->
  HasType C (var (BVar i)) T.
Proof. exact (h_head C (TermCoord (BVar i)) T). Qed.
Lemma app_type C A M B P0 B' : HasType C M (cell_term Pi A |>> B) ->
  HasType C P0 A -> sub Term P0 0 B = Some B' ->
  HasType C (cell_apply Term P0 |>> M) B'.
Proof. intros H H0 H1; exact (h_elim C (TermDomain A) P0 M B B' H (check_tm C A (inr P0) H0) H1). Qed.
Lemma lam_type C A M B sd sb :
  HasType C A (univ sd) -> HasType (push_local (TermDomain A) C) B (univ sb) ->
  HasType (push_local (TermDomain A) C) M B ->
  HasType C (cell_term Lambda A |>> M) (cell_term Pi A |>> B).
Proof. intros HA HB HM; exact (h_lam C (TermDomain A) M B sd sb (dom_type C A sd HA) HB HM). Qed.

Lemma ID_typed C : WfCtx C -> HasType C ID (U 2).
Proof.
  intro Hw.
  assert (HA : HasType C (U 1) (U 2)) by (apply univ_type; auto; lia).
  pose proof (dom_type C (U 1) (level 2) HA) as HD.
  eapply (h_pi C (TermDomain (U 1)) (U 1) (level 2) (level 2));
    [exact HD|apply level_le; lia|].
  change (HasType (push_local (TermDomain (U 1)) C) (U 1) (U 2)).
  apply univ_type; [eapply extend; eauto|lia].
Qed.

Theorem algebraic_S_typed : HasType empty S (U 1).
Proof.
  set (C0 := empty).
  assert (Hw0 : WfCtx C0) by apply ctx_emp.
  assert (HU0 : HasType C0 (U 0) (U 1)) by (apply univ_type; auto; lia).
  assert (HA0 : HasType C0 (U 1) (U 2)) by (apply univ_type; auto; lia).
  assert (HD0 : HasType C0 ID (U 2)) by (apply ID_typed; exact Hw0).
  pose proof (dom_type C0 (U 1) (level 2) HA0) as HdomA.
  pose proof (extend C0 _ _ Hw0 HdomA) as HwA.
  assert (HA_in_A : HasType (push_local (TermDomain (U 1)) C0) (U 1) (U 2))
    by (apply univ_type; auto; lia).
  assert (HP : HasType C0 P ID).
  { unfold P,ID; eapply lam_type; [exact HA0|exact HA_in_A|].
    apply term_var; [exact HwA|reflexivity]. }
  pose proof (dom_type C0 ID (level 2) HD0) as Hd.
  set (Cf := push_local (TermDomain ID) C0).
  assert (Hwf : WfCtx Cf) by exact (extend C0 _ _ Hw0 Hd).
  assert (HD_f : HasType Cf ID (U 2)) by (apply ID_typed, Hwf).
  assert (HB_f : HasType Cf (U 2) (U 3)) by (apply univ_type; auto; lia).
  assert (HA_f : HasType Cf (U 1) (U 2)) by (apply univ_type; auto; lia).
  pose proof (dom_type Cf (U 2) (level 3) HB_f) as HdomB.
  set (Cy := push_local (TermDomain (U 2)) Cf).
  assert (Hwy : WfCtx Cy) by exact (extend Cf _ _ Hwf HdomB).
  assert (HD_y : HasType Cy ID (U 2)) by (apply ID_typed, Hwy).
  assert (Hy : HasType Cf (cell_term Lambda (U 2) |>> var (BVar 1))
                               (cell_term Pi (U 2) |>> ID)).
  { eapply lam_type; [exact HB_f|exact HD_y|]. apply term_var; [exact Hwy|reflexivity]. }
  assert (Happ_y : HasType Cf (cell_apply Term (U 1) |>> cell_term Lambda (U 2) |>> var (BVar 1)) ID).
  { eapply app_type; [exact Hy|exact HA_f|reflexivity]. }
  assert (Hlam_f : HasType C0 (cell_term Lambda ID |>> cell_apply Term (U 1) |>>
             cell_term Lambda (U 2) |>> var (BVar 1)) (cell_term Pi ID |>> ID)).
  { eapply lam_type; [exact HD0|exact HD_f|exact Happ_y]. }
  assert (Happ_P : HasType C0 (cell_apply Term P |>> cell_term Lambda ID |>> cell_apply Term (U 1) |>>
             cell_term Lambda (U 2) |>> var (BVar 1)) ID).
  { eapply app_type; [exact Hlam_f|exact HP|reflexivity]. }
  unfold S. eapply app_type; [exact Happ_P|exact HU0|reflexivity].
Qed.

(** The following helper tactic only constructs native derivations for
    concrete finite examples, with ample outer depth witnesses. *)
Ltac native_side :=
  unfold side_ok, raw_wf; split; [exists 10,10; reflexivity |];
  split; [repeat constructor; exists 10,10; reflexivity | discriminate].
Ltac native_refl :=
  first [apply step_leaf |
    match goal with |- Step (mkCell ?sh ?xs |>> ?m) (mkCell ?sh ?xs |>> ?m) =>
      apply (step_cell sh xs xs m m (mkCell sh xs |>> m));
      [reflexivity|native_side|repeat constructor; native_refl|native_refl|left; reflexivity]
    end].
Lemma congr_cell sh xs m m' :
  arity_ok sh (length xs) = true -> side_ok sh xs m ->
  Forall2 Step xs xs -> Step m m' -> Step (mkCell sh xs |>> m) (mkCell sh xs |>> m').
Proof. intros; eapply step_cell; eauto; left; reflexivity. Qed.
Lemma beta_term p A M R :
  side_ok (Negative Term) [p] (cell_term Lambda A |>> M) ->
  Step p p -> Step (cell_term Lambda A |>> M) (cell_term Lambda A |>> M) ->
  sub Term p 0 M = Some R ->
  Step (cell_apply Term p |>> cell_term Lambda A |>> M) R.
Proof.
  intros H Hp HM E.
  eapply (step_cell (Negative Term) [p] [p] (cell_term Lambda A |>> M) (cell_term Lambda A |>> M));
    [reflexivity|exact H|constructor; [exact Hp|constructor]|exact HM|].
  right; right; exists Term,p,p,M; repeat split; try reflexivity;
    [rewrite peel_prepend; discriminate|rewrite peel_prepend; reflexivity|exact E].
Qed.
Ltac concrete_cong :=
  eapply congr_cell; [reflexivity|native_side|repeat constructor; unfold U, P, ID, var, cell_term, cell_apply; native_refl|].
Ltac concrete_beta :=
  eapply beta_term; [native_side|unfold U,P,ID,var,cell_term,cell_apply; native_refl|
                    unfold U,P,ID,var,cell_term,cell_apply; native_refl|reflexivity].

Theorem algebraic_S_inner_reduces : Steps S (U 0).
Proof.
  unfold S,cell_apply,cell_term.
  eapply steps_next with (u := cell_apply Term (U 0) |>> cell_apply Term P |>> cell_term Lambda ID |>> var (BVar 0)).
  - repeat concrete_cong; concrete_beta.
  - eapply steps_next with (u := cell_apply Term (U 0) |>> P).
    + unfold cell_apply; concrete_cong; concrete_beta.
    + eapply steps_next with (u := U 0); [unfold P; concrete_beta|apply steps_refl].
Qed.
Theorem algebraic_S_outer_reduces : Steps S (U 0).
Proof.
  unfold S,cell_apply,cell_term.
  eapply steps_next with (u := cell_apply Term (U 0) |>> cell_apply Term (U 1) |>> cell_term Lambda (U 2) |>> cell_term Lambda (U 1) |>> var (BVar 0)).
  - concrete_cong; concrete_beta.
  - eapply steps_next with (u := cell_apply Term (U 0) |>> P).
    + unfold cell_apply; concrete_cong; concrete_beta.
    + eapply steps_next with (u := U 0); [unfold P; concrete_beta|apply steps_refl].
Qed.

Example native_scope : scoped Term (depth4 1 0 1 0) S = true.
Proof. reflexivity. Qed.
Example native_sub_capture_regression :
  sub Term P 0 (cell_term Lambda (U 2) |>> var (BVar 1)) =
  Some (cell_term Lambda (U 2) |>> cell_term Lambda (U 1) |>> var (BVar 0)).
Proof. reflexivity. Qed.
Example native_unlift_cancels :
  unlift Term 0 (lift Term 1 0 (var (BVar 3))) = Some (var (BVar 3)).
Proof. reflexivity. Qed.
Example native_seal_blocks_local :
  scoped Term (depth4 1 0 1 5) (cell_seal (Some (false,true)) |>> var (BVar 0)) = false.
Proof. reflexivity. Qed.
Example native_checked_rejects_bad_arity :
  sub Term (U 0) 0 (mkCell (Negative Term) [] |>> var (BVar 0)) = None.
Proof. reflexivity. Qed.

Definition sealed_identity_app :=
  cell_apply Term (cell_seal (Some (true,false)) |>> U 0) |>>
  cell_seal (Some (true,false)) |>> P.
Example native_fused_seal :
  op_step sealed_identity_app = Some (cell_seal (Some (true,false)) |>> U 0).
Proof. reflexivity. Qed.
Example native_development_erases_seals :
  develop sealed_identity_app = Some (U 0).
Proof. reflexivity. Qed.
Example native_free_substitution :
  subst_free Term (fun _ => U 0) (var (FVar d0)) = Some (U 0).
Proof. reflexivity. Qed.
Example native_free_substitution_respects_hidden_axis :
  subst_free Term (fun _ => U 0) (cell_seal None |>> var (FVar d0)) =
    Some (cell_seal None |>> var (FVar d0)).
Proof. reflexivity. Qed.
