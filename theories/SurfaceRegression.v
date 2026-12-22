(** Source-level regression: all expressions are ordinary de Bruijn terms. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import SurfaceDTT SurfaceElaboration AlgebraicKernel.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition poly_id (k : nat) : S.Expr :=
  S.Lam (S.TypeAt k) (S.Lam (S.Var 0) (S.Var 0)).
Definition poly_id_type (k : nat) : S.Expr :=
  S.Pi (S.TypeAt k) (S.Pi (S.Var 0) (S.Var 1)).

Theorem poly_id_source_type k : S.HasType [] (poly_id k) (poly_id_type k).
Proof.
  assert (Hw0 : S.WfCtx []) by apply S.ctx_nil.
  assert (HU : S.HasType [] (S.TypeAt k) (S.TypeAt (Datatypes.S k)))
    by (apply S.ty_type; [exact Hw0|lia]).
  set (G1 := [S.TypeAt k]).
  assert (Hw1 : S.WfCtx G1) by (unfold G1; eapply S.ctx_cons; exact HU).
  assert (HA : S.HasType G1 (S.Var 0) (S.TypeAt k)) by (apply S.ty_var; [exact Hw1|reflexivity]).
  set (G2 := S.Var 0 :: G1).
  assert (Hw2 : S.WfCtx G2) by (unfold G2; eapply S.ctx_cons; exact HA).
  assert (HB : S.HasType G2 (S.Var 1) (S.TypeAt k)) by (apply S.ty_var; [exact Hw2|reflexivity]).
  assert (HM : S.HasType G2 (S.Var 0) (S.Var 1)) by (apply S.ty_var; [exact Hw2|reflexivity]).
  assert (Hlam : S.HasType G1 (S.Lam (S.Var 0) (S.Var 0)) (S.Pi (S.Var 0) (S.Var 1))).
  { eapply S.ty_lam; [exact HA|exact HB|exact HM]. }
  assert (Hpi : S.HasType G1 (S.Pi (S.Var 0) (S.Var 1)) (S.TypeAt k)).
  { rewrite <- Nat.max_id with (n := k); eapply S.ty_pi; [exact HA|exact HB]. }
  unfold poly_id,poly_id_type; eapply S.ty_lam; [exact HU|exact Hpi|exact Hlam].
Qed.

Theorem poly_id_elaborates k :
  K.HasType (elaborate_ctx []) (elaborate (poly_id k)) (elaborate (poly_id_type k)).
Proof. apply elaborate_has_type, poly_id_source_type. Qed.

Example poly_id_tape k :
  elaborate (poly_id k) =
    cell_term Lambda (univ (level k)) |>>
    cell_term Lambda (var (BVar 0)) |>>
    var (BVar 0).
Proof. reflexivity. Qed.
Example poly_id_type_tape k :
  elaborate (poly_id_type k) =
    cell_term Pi (univ (level k)) |>>
    cell_term Pi (var (BVar 0)) |>>
    var (BVar 1).
Proof. reflexivity. Qed.

(** Instantiate A at Type1 (which inhabits Type2), then x at Type0. *)
Definition poly_inst : S.Expr :=
  S.App (S.App (poly_id 2) (S.TypeAt 1)) (S.TypeAt 0).
Theorem poly_inst_source_type : S.HasType [] poly_inst (S.TypeAt 1).
Proof.
  assert (HA : S.HasType [] (S.TypeAt 1) (S.TypeAt 2))
    by (apply S.ty_type; [apply S.ctx_nil|lia]).
  assert (HP : S.HasType [] (S.TypeAt 0) (S.TypeAt 1))
    by (apply S.ty_type; [apply S.ctx_nil|lia]).
  assert (Happ : S.HasType [] (S.App (poly_id 2) (S.TypeAt 1))
     (S.Pi (S.TypeAt 1) (S.TypeAt 1))).
  { change (S.HasType [] (S.App (poly_id 2) (S.TypeAt 1))
      (S.sub (S.TypeAt 1) 0 (S.Pi (S.Var 0) (S.Var 1)))).
    eapply S.ty_app; [exact (poly_id_source_type 2)|exact HA]. }
  unfold poly_inst; change (S.HasType [] (S.App (S.App (poly_id 2) (S.TypeAt 1)) (S.TypeAt 0))
      (S.sub (S.TypeAt 0) 0 (S.TypeAt 1))).
  eapply S.ty_app; [exact Happ|exact HP].
Qed.
Theorem poly_inst_elaborates :
  K.HasType (elaborate_ctx []) (elaborate poly_inst) (univ (level 1)).
Proof. exact (elaborate_has_type _ _ _ poly_inst_source_type). Qed.

Theorem poly_inst_steps : S.Steps 0 poly_inst (S.TypeAt 0).
Proof.
  unfold poly_inst,poly_id.
  eapply S.steps_step with (u := S.App (S.Lam (S.TypeAt 1) (S.Var 0)) (S.TypeAt 0)).
  - apply S.pr_app.
    + change (S.Parallel 0 (S.App (S.Lam (S.TypeAt 2) (S.Lam (S.Var 0) (S.Var 0))) (S.TypeAt 1))
          (S.sub (S.TypeAt 1) 0 (S.Lam (S.Var 0) (S.Var 0)))).
      eapply S.pr_beta; apply S.parallel_refl; reflexivity.
    + apply S.parallel_refl; reflexivity.
  - eapply S.steps_step with (u := S.TypeAt 0).
    + change (S.Parallel 0 (S.App (S.Lam (S.TypeAt 1) (S.Var 0)) (S.TypeAt 0))
         (S.sub (S.TypeAt 0) 0 (S.Var 0))).
      eapply S.pr_beta; apply S.parallel_refl; reflexivity.
    + constructor.
Qed.
Theorem poly_inst_native_steps :
  K.Steps (elaborate poly_inst) (univ (level 0)).
Proof. exact (elaborate_steps _ _ _ poly_inst_steps). Qed.

(** The dependent arrows and reverse application order are not cosmetic:
    replacing x below a binder must lift the free occurrence in its image. *)
Example capture_avoidance :
  K.sub Term (elaborate (S.Var 0)) 0 (elaborate (S.Lam (S.TypeAt 0) (S.Var 1))) =
  Some (elaborate (S.Lam (S.TypeAt 0) (S.Var 1))).
Proof. reflexivity. Qed.
Example scoped_open_term :
  elaborate_checked 2 (S.App (S.Var 1) (S.Var 0)) =
  Some (cell_apply Term (var (BVar 0)) |>> var (BVar 1)).
Proof. reflexivity. Qed.
Example rejects_bad_index :
  elaborate_checked 1 (S.App (S.Var 1) (S.Var 0)) = None.
Proof. reflexivity. Qed.
Example reify_poly : quote (elaborate poly_inst) = Some poly_inst.
Proof. reflexivity. Qed.
Example reifier_rejects_stage_binder :
  quote (cell_stage Lambda false (mkStage (Ordinal 1) 0) [] |>> univ (level 0)) = None.
Proof. reflexivity. Qed.
Example reifier_rejects_seal :
  quote (cell_seal None |>> univ (level 0)) = None.
Proof. reflexivity. Qed.
Example let_sugar :
  elaborate (S.let_in (S.TypeAt 1) (S.TypeAt 0) (S.Var 0)) =
    cell_apply Term (univ (level 0)) |>> cell_term Lambda (univ (level 1)) |>> var (BVar 0).
Proof. reflexivity. Qed.

Theorem poly_id_eta_elaborates k :
  K.DefEq (elaborate_ctx [])
    (elaborate (S.eta_expand (S.TypeAt k) (poly_id k)))
    (elaborate (poly_id k)) (elaborate (poly_id_type k)).
Proof.
  apply elaborate_defeq.
  exact (S.eq_eta_dir [] (S.TypeAt k) (poly_id k) (S.Pi (S.Var 0) (S.Var 1)) true
    (poly_id_source_type k)).
Qed.
Example program_accepts_context :
  elaborate_program [S.TypeAt 1] (S.Var 0) =
    Some (elaborate_ctx [S.TypeAt 1], var (BVar 0)).
Proof. reflexivity. Qed.
Example program_rejects_bad_context :
  elaborate_program [S.Var 0] (S.Var 0) = None.
Proof. reflexivity. Qed.
