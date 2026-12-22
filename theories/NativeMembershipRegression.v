(** A stage domain can be valuation-wise inhabited with no uniform element
    expressible in the stage syntax.  Two arbitrary finite stages x,y give
    the open interval max(x,y)<s<omega. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeMembership.
Import ListNotations Algebraic.

Definition ex_x := mkD 0%Z.
Definition ex_y := mkD 1%Z.
Definition ex_omega := mkStage (Ordinal 1) 0.
Definition ex_finite := mkDecl false ex_omega [].
Definition ex_empty := emp_ctx ex_x ex_x.
Definition ex_one := pad_ctx 0 0 (push_free (StageDomain ex_finite) ex_empty).
Definition ex_two := pad_ctx 0 0 (push_free (StageDomain ex_finite) ex_one).
Definition ex_sx := mkStage (StageVar (FVar ex_x)) 0.
Definition ex_sy := mkStage (StageVar (FVar ex_y)) 0.
Definition ex_domain := mkDecl false ex_omega [ex_sx; ex_sy].

Lemma ex_finite_formation C : WfCtx C -> Formation C Stage ex_finite ex_omega.
Proof.
  intro H; split; [exact H|split; [reflexivity|]].
  split.
  - split; [split; [reflexivity|exact I]|constructor].
  - intros F B _; exists (Ord 0 0); split; [discriminate|].
    split; [left; simpl; lia|constructor].
Qed.

Lemma ex_two_wf : WfCtx ex_two.
Proof.
  assert (H0 : WfCtx ex_empty) by constructor.
  assert (H1 : WfCtx ex_one).
  { unfold ex_one. eapply ctx_free_pad with (s:=ex_omega); try reflexivity; [exact H0|].
    exact (proj1 (formation_check ex_empty Stage ex_finite ex_omega) (ex_finite_formation _ H0)). }
  unfold ex_two. eapply ctx_free_pad with (s:=ex_omega); try reflexivity; [exact H1|].
  exact (proj1 (formation_check ex_one Stage ex_finite ex_omega) (ex_finite_formation _ H1)).
Qed.

Lemma ex_domain_wf : StageDeclWf ex_two ex_domain.
Proof.
  split; [split; [reflexivity|exact I]|].
  constructor; [|constructor; [|constructor]]; split; try reflexivity;
    exists ex_finite; split; [vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|reflexivity].
Qed.

Lemma ex_val_finite F B : ValidStageVal ex_two F B ->
  ord_tier (F ex_x)=0 /\ ord_tier (F ex_y)=0.
Proof.
  intros [HF _].
  assert (HX : d_lt ex_x (next_free (stages ex_two))) by (vm_compute; reflexivity).
  assert (HY : d_lt ex_y (next_free (stages ex_two))) by (vm_compute; reflexivity).
  pose proof (HF ex_x ex_finite HX eq_refl) as [_ [H1 _]].
  pose proof (HF ex_y ex_finite HY eq_refl) as [_ [H2 _]].
  unfold ord_lt,ord_le,ord_add,eval_stage,ex_finite,ex_omega,ord_lim in *; simpl in *.
  split; lia.
Qed.

Theorem ex_domain_formation : Formation ex_two Stage ex_domain ex_omega.
Proof.
  split; [exact ex_two_wf|split; [reflexivity|]].
  split; [exact ex_domain_wf|].
  intros F B HV. destruct (ex_val_finite F B HV) as [HX HY].
  exists (Ord 0 (S (Nat.max (ord_fin (F ex_x)) (ord_fin (F ex_y))))).
  split; [discriminate|]. split; [left; simpl; lia|].
  constructor; [|constructor; [|constructor]]; unfold eval_stage,ex_sx,ex_sy,ord_lt,ord_le,ord_add; simpl;
    right; split; try assumption; lia.
Qed.

Definition ex_val (x y:nat) (k:D) := if d_eqb k ex_x then Ord 0 x else Ord 0 y.
Definition ex_loc (_:nat) := ord_zero.

Lemma ex_val_valid x y : ValidStageVal ex_two (ex_val x y) ex_loc.
Proof.
  split.
  - intros k d _ HL.
    change ((if d_eqb k ex_y then Some ex_finite else if d_eqb k ex_x then Some ex_finite else None)=Some d) in HL.
    destruct (d_eqb k ex_y), (d_eqb k ex_x) eqn:E; try discriminate;
      inversion HL; subst d; unfold sat_decl,ex_val; rewrite E; simpl.
    all: split; [discriminate|].
    all: split; [left; simpl; lia|apply Forall_nil].
  - intros i d Hlen _; change (i<0)%nat in Hlen; lia.
Qed.

Lemma ex_lower_x F B p : sat_decl F B p ex_domain -> ord_lt (eval_stage F B ex_sx) p.
Proof. intros [_ [_ HL]]; inversion HL; assumption. Qed.
Lemma ex_lower_y F B p : sat_decl F B p ex_domain -> ord_lt (eval_stage F B ex_sy) p.
Proof. intros [_ [_ HL]]; apply Forall_forall with (x:=ex_sy) in HL; [exact HL|simpl; auto]. Qed.

Theorem ex_domain_no_member p : ~ Member ex_two Stage ex_domain p.
Proof.
  intros [_ [[Hscope Hfree] [_ Hsat]]].
  destruct p as [[n|[k|i]] off].
  - specialize (Hsat (ex_val off off) ex_loc (ex_val_valid off off)).
    destruct n.
    + pose proof (ex_lower_x _ _ _ Hsat) as HL.
      unfold eval_stage,ex_sx,ex_val,ord_lt,ord_le,ord_add,ord_lim in HL; simpl in HL; lia.
    + destruct Hsat as [_ [Hup _]].
      unfold eval_stage,ex_domain,ex_omega,ord_lt,ord_le,ord_add,ord_lim in Hup; simpl in Hup; lia.
  - destruct Hfree as [d [_ HL]].
    change ((if d_eqb k ex_y then Some ex_finite else if d_eqb k ex_x then Some ex_finite else None)=Some d) in HL.
    destruct (d_eqb k ex_y) eqn:EY.
    + apply d_eqb_true_native in EY; subst k.
      specialize (Hsat (ex_val off 0) ex_loc (ex_val_valid off 0)).
      pose proof (ex_lower_x _ _ _ Hsat) as Hbad.
      unfold eval_stage,ex_sx,ex_val,ord_lt,ord_le,ord_add in Hbad; simpl in Hbad; lia.
    + destruct (d_eqb k ex_x) eqn:EX; [|discriminate].
      apply d_eqb_true_native in EX; subst k.
      specialize (Hsat (ex_val 0 off) ex_loc (ex_val_valid 0 off)).
      pose proof (ex_lower_y _ _ _ Hsat) as Hbad.
      unfold eval_stage,ex_sy,ex_val,ord_lt,ord_le,ord_add in Hbad; simpl in Hbad; lia.
  - change ((i <? 0)=true) in Hscope; apply Nat.ltb_lt in Hscope; lia.
Qed.


(** A family of declarations does not encode the fresh-key cursor.
    Keep the allocator in the concrete context representation. *)
From VTape Require Import NativeGradeAlgebra.
Example equal_empty_declarations_different_cursor :
  family_eq (context_family (emp_ctx d0 d0))
    (context_family (pad_ctx 0 1 (emp_ctx d0 d0))).
Proof. intros [[]|[]]; reflexivity. Qed.
Example padding_changes_fresh_reference :
  extension_reference (emp_ctx d0 d0) (FreeDeclaration 0 0) Term <>
  extension_reference (pad_ctx 0 1 (emp_ctx d0 d0)) (FreeDeclaration 0 0) Term.
Proof. discriminate. Qed.
