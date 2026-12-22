(** Regression examples constructed directly in the algebraic syntax. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Issue1Regression AlgebraicScope AlgebraicSyntax AlgebraicEncoding AlgebraicEquivalence AlgebraicBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition U k := univ (mkStage (Ordinal 0) k).
Definition D := cell_term Pi (U 1) |>> U 1.
Definition P := cell_term Lambda (U 1) |>> var (BVar 0).
Definition S := cell_apply Term (U 0) |>>
  cell_apply Term P |>>
  cell_term Lambda D |>>
  cell_apply Term (U 1) |>>
  cell_term Lambda (U 2) |>>
  var (BVar 1).
Definition empty := AlgebraicBridge.emp_ctx d0 d0.

Theorem algebraic_S_erase : erase S = lift_reg_S.
Proof. reflexivity. Qed.
Theorem algebraic_S_typed : AlgebraicBridge.HasType empty S (U 1).
Proof. exact lift_reg_S_typed. Qed.
Theorem algebraic_S_reduces : Steps S (U 0).
Proof. apply steps_equiv; exact fixed_S_path_inner_to_U0. Qed.
Theorem algebraic_S_outer_reduces : Steps S (U 0).
Proof. apply steps_equiv; exact fixed_S_path_outer_to_U0. Qed.
Theorem algebraic_S_scoped : scoped Term (depth4 1 0 1 0) S = true.
Proof. reflexivity. Qed.

(** Native one-step proof, independent of the old header equalities. *)
Theorem algebraic_identity_beta :
  Step (cell_apply Term (U 0) |>> P) (U 0).
Proof.
  apply (step_cell (Negative Term) [U 0] [U 0] P P (U 0)).
  - reflexivity.
  - unfold side_ok, raw_wf; split; [exists 0,0; reflexivity|].
    split; [constructor; [exists 0,0; reflexivity|constructor] | discriminate].
  - constructor; [apply step_leaf|constructor].
  - apply (step_cell (Positive Trm Lambda) [U 1] [U 1]
      (var (BVar 0)) (var (BVar 0)) P).
    + reflexivity.
    + unfold side_ok, raw_wf; split; [exists 0,1; reflexivity|].
      split; [constructor; [exists 0,0; reflexivity|constructor]|discriminate].
    + constructor; [apply step_leaf|constructor].
    + apply step_leaf.
    + left; reflexivity.
  - right; right. exists Term, (U 0), (U 0), (var (BVar 0)).
    repeat split; try reflexivity; discriminate.
Qed.

(** No sixth identity seal; an otherwise valid-looking old header with full
    mask and no charge fails the checked import. Nor can a bad coordinate be
    silently normalized into a different term. *)
Example rejects_invalid_header :
  import_checked (CoreSpec.prepend_cell (CoreSpec.cell_seal 1 1 1 1) lift_reg_U0) = None.
Proof. reflexivity. Qed.
Example rejects_invalid_coord :
  import_checked (CoreSpec.Node [] (CoreSpec.mkCoord 2 0 0%Z 0)) = None.
Proof. reflexivity. Qed.
Example native_seal_blocks_local :
  scoped Term (depth4 1 0 1 5) (cell_seal (Some (false,true)) |>> var (BVar 0)) = false.
Proof. reflexivity. Qed.
Example shifted_stage_binder :
  lift Stage 1 0 (cell_stage Lambda false (mkStage (Ordinal 2) 0) [] |>>
    univ (mkStage (StageVar (BVar 1)) 0)) =
  cell_stage Lambda false (mkStage (Ordinal 2) 0) [] |>>
    univ (mkStage (StageVar (BVar 2)) 0).
Proof. reflexivity. Qed.
