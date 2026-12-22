(** * Concrete head evaluation regressions, independent of the reference. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel AlgebraicRegression NativeCanonicityProgress SurfaceElaboration SurfaceRegression.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Example native_head_eval_capture :
  head_eval 8 AlgebraicRegression.S = Some (U 0).
Proof. reflexivity. Qed.

Example native_head_eval_sealed :
  head_eval 8 sealed_identity_app = Some (U 0).
Proof. reflexivity. Qed.

Example native_head_eval_zero_fuel :
  head_eval 0 AlgebraicRegression.S = None.
Proof. reflexivity. Qed.

Example native_head_eval_already_canonical :
  head_eval 0 (U 0) = Some (U 0).
Proof. reflexivity. Qed.

Definition stage_dom := mkDecl false (level 2) [].
Definition stage_domain := StageDomain stage_dom.
Definition stage_bvar0 := mkStage (StageVar (BVar 0)) 0.
Definition stage_abstract :=
  domain_cell Lambda stage_domain |>> univ stage_bvar0.
Definition stage_applied :=
  cell_apply Stage (stage (level 0)) |>> stage_abstract.

Lemma stage_domain_wf : StageDeclWf empty stage_dom.
Proof. split; [apply level_wf|constructor]. Qed.

Lemma stage_domain_inhabited : Inhabited empty stage_dom.
Proof.
  split; [exact stage_domain_wf|].
  intros F B _. exists ord_zero. unfold sat_decl, stage_dom, limiting, upper, lowers.
  split; [discriminate|]. split; [|constructor].
  unfold ord_lt, ord_le, ord_add, eval_stage, ord_zero, level, ord_lim; simpl.
  right; lia.
Qed.

Lemma stage_domain_check : Check empty stage_domain (inl (level 2)).
Proof.
  apply check_stg; [constructor|].
  split; [reflexivity|apply stage_domain_inhabited].
Qed.

Lemma stage_arg_check : Check empty stage_domain (inr (stage (level 0))).
Proof.
  apply check_stg; [constructor|]. exists (level 0); split; [reflexivity|].
  split; [apply level_wf|split; [exact stage_domain_wf|]].
  intros F B _. unfold sat_decl, stage_dom, limiting, upper, lowers.
  split; [discriminate|]. split; [|constructor].
  unfold ord_lt, ord_le, ord_add, eval_stage, ord_zero, level, ord_lim; simpl.
  right; lia.
Qed.

Lemma stage_bound_in_context :
  StageLt (push_local stage_domain empty) stage_bvar0 (level 2).
Proof.
  split; [split; [reflexivity|exact I]|split; [apply level_wf|]].
  intros F B [_ HV].
  specialize (HV 0 stage_dom (Nat.lt_0_succ 0) eq_refl).
  destruct HV as [_ [Hlt _]].
  change (ord_lt (ord_add (B 0) 0) (eval_stage F B (level 2))).
  assert (E : ord_add (B 0) 0 = B 0) by (destruct (B 0); simpl; unfold ord_add; simpl; f_equal; lia).
  now rewrite E.
Qed.

Theorem stage_abstract_typed :
  HasType empty stage_abstract (domain_cell Pi stage_domain |>> U 2).
Proof.
  unfold stage_abstract. apply (h_lam empty stage_domain (univ stage_bvar0) (U 2) (level 2) (level 3)).
  - exact stage_domain_check.
  - apply univ_type; [eapply ctx_local; [constructor|exact stage_domain_check]|lia].
  - apply h_head; [eapply ctx_local; [constructor|exact stage_domain_check]|].
    exists (level 2); split; [exact stage_bound_in_context|reflexivity].
Qed.

Theorem stage_applied_typed : HasType empty stage_applied (U 2).
Proof.
  unfold stage_applied. apply (h_elim empty stage_domain (stage (level 0)) stage_abstract (U 2) (U 2));
    [exact stage_abstract_typed|exact stage_arg_check|reflexivity].
Qed.

Theorem native_head_eval_stage : head_eval 1 stage_applied = Some (U 0).
Proof. reflexivity. Qed.

Example native_head_eval_surface :
  head_eval 8 (elaborate poly_inst) = Some (U 0).
Proof. reflexivity. Qed.
