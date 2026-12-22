(** * Closing the two local axes by sequences of closed images.
    This is a foundation for logical-relations environments for the native
    kernel; it does not assert typing preservation or normalization. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope
  NativeCanonicityShapes NativeCanonicityProgress NativeTypingScopeTransfer.
Import ListNotations Algebraic.

Definition ordinal_stage (v : ord_w2) : StageExpr :=
  mkStage (Ordinal (ord_tier v)) (ord_fin v).
Fixpoint instantiate_local (a : Axis) (cutoff : nat) (rho : list tm) (t : tm) : option tm :=
  match rho with
  | [] => Some t
  | p::ps => bind_opt (sub a p cutoff t) (instantiate_local a cutoff ps)
  end.

Definition closed_terms (rho : list tm) :=
  Forall (fun p => scoped Term (depth4 0 0 0 0) p = true) rho.
Definition stage_images (rho : list ord_w2) :=
  map (fun v => stage (ordinal_stage v)) rho.
Definition close_locals (sv : list ord_w2) (tv : list tm) (t : tm) : option tm :=
  bind_opt (instantiate_local Stage 0 (stage_images sv) t) (instantiate_local Term 0 tv).

Theorem instantiate_term_closed rho t :
  closed_terms rho -> forall s m u,
  scoped Term (depth4 s m u (length rho)) t = true ->
  exists v, instantiate_local Term 0 rho t = Some v /\
    scoped Term (depth4 s m u 0) v = true.
Proof.
  unfold closed_terms. intro H; revert t.
  induction H as [|p ps Hp Hps IH]; intros t s m u Ht.
  - exists t; auto.
  - cbn [length] in Ht.
    destruct (sub_structural_total Term p t) as [v [Ev _]].
    + eapply scoped_structural; exact Hp.
    + eapply scoped_structural; exact Ht.
    + assert (Harg : scoped Term (depth4 s m u (length ps)) p = true).
      { eapply scoped_mono_native; [|exact Hp]. intros [[]|[]]; cbn [depth4]; lia. }
      pose proof (native_sub_term_scoped _ _ _ _ _ _ _ Harg Ht Ev) as Hv.
      destruct (IH v s m u Hv) as [w [Ew Hw]].
      exists w; split; [cbn [instantiate_local]; rewrite Ev; exact Ew|exact Hw].
Qed.

Theorem instantiate_stage_closed rho t : forall s u n,
  scoped Term (depth4 s (length rho) u n) t = true ->
  exists v, instantiate_local Stage 0 (stage_images rho) t = Some v /\
    scoped Term (depth4 s 0 u n) v = true.
Proof.
  revert t; induction rho as [|p ps IH]; intros t s u n Ht.
  - exists t; auto.
  - cbn [length] in Ht.
    destruct (sub_structural_total Stage (stage (ordinal_stage p)) t) as [v [Ev _]].
    + eexists; reflexivity.
    + eapply scoped_structural; exact Ht.
    + assert (Harg : scoped Stage (depth4 s (length ps) u n) (stage (ordinal_stage p)) = true) by reflexivity.
      pose proof (native_sub_stage_scoped _ _ _ _ _ _ _ Harg Ht Ev) as Hv.
      destruct (IH v s u n Hv) as [w [Ew Hw]].
      exists w; split; [cbn [stage_images map instantiate_local]; rewrite Ev; exact Ew|exact Hw].
Qed.

Theorem close_locals_scoped sv tv t :
  closed_terms tv ->
  scoped Term (depth4 0 (length sv) 0 (length tv)) t = true ->
  exists v, close_locals sv tv t = Some v /\ scoped Term (depth4 0 0 0 0) v = true.
Proof.
  intros Htv Ht.
  destruct (instantiate_stage_closed sv t 0 0 (length tv) Ht) as [u [Eu Hu]].
  destruct (instantiate_term_closed tv u Htv 0 0 0 Hu) as [v [Ev Hv]].
  exists v; split; [unfold close_locals; rewrite Eu; exact Ev|exact Hv].
Qed.

Definition stage_leaf (use : StageUse) (s : StageExpr) := Node [] (StageCoord use s).
Definition local_values (rho : list ord_w2) i := nth i rho ord_zero.

Lemma instantiate_ordinal_leaf rho use v :
  instantiate_local Stage 0 (stage_images rho) (stage_leaf use (ordinal_stage v)) =
  Some (stage_leaf use (ordinal_stage v)).
Proof.
  induction rho; simpl; auto.
Qed.

Theorem instantiate_stage_leaf_eval rho use s F :
  stage_scoped (depth4 0 (length rho) 0 0) s = true ->
  instantiate_local Stage 0 (stage_images rho) (stage_leaf use s) =
  Some (stage_leaf use (ordinal_stage (eval_stage F (local_values rho) s))).
Proof.
  revert s; induction rho as [|v rho IH]; intros [[tier|[x|i]] off] Hs.
  - cbn [eval_stage base offset ord_lim ord_add ordinal_stage]. reflexivity.
  - discriminate.
  - discriminate.
  - change (instantiate_local Stage 0 (stage_images (v::rho))
      (stage_leaf use (ordinal_stage (Ord tier off))) =
      Some (stage_leaf use (ordinal_stage (eval_stage F (local_values (v::rho)) (mkStage (Ordinal tier) off))))).
    rewrite instantiate_ordinal_leaf. reflexivity.
  - discriminate.
  - destruct i as [|i].
    + destruct use.
      * change (instantiate_local Stage 0 (stage_images rho)
          (stage_leaf Atom (ordinal_stage (ord_add v off))) =
          Some (stage_leaf Atom (ordinal_stage (ord_add v off)))).
        apply instantiate_ordinal_leaf.
      * change (instantiate_local Stage 0 (stage_images rho)
          (stage_leaf Universe (ordinal_stage (ord_add v off))) =
          Some (stage_leaf Universe (ordinal_stage (ord_add v off)))).
        apply instantiate_ordinal_leaf.
    + assert (E : sub Stage (stage (ordinal_stage v)) 0
          (stage_leaf use (mkStage (StageVar (BVar (S i))) off)) =
          Some (stage_leaf use (mkStage (StageVar (BVar i)) off))).
      { unfold stage_leaf, sub, sub_at, sub_at_raw; destruct use; cbn [edit sub_leaf local_index selected_depth set_local_index checked bind_opt]; simpl; try rewrite Nat.sub_0_r; reflexivity. }
      cbn [stage_images map instantiate_local]. rewrite E.
      apply IH. exact Hs.
Qed.

From VTape Require Import NativeKernelEquivalence NativeOperationsEquivalence AlgebraicEquivalence AlgebraicEncoding.
From VTape Require ScopeSub.
Import Encoding.

Lemma sub_closed_identity a p t :
  scoped Term (depth4 0 0 0 0) t = true -> sub a p 0 t = Some t.
Proof.
  intro H. rewrite sub_reference. apply checked_import_exact.
  split; [eapply scoped_structural; exact H|].
  pose proof (proj1 (native_scoped_equiv t Term (depth4 0 0 0 0)) H) as E.
  destruct a; cbn [AlgebraicBridge.sub AlgebraicBridge.sub_at axis_eqb axis_num].
  - symmetry. exact (ScopeSub.sub_at_2_scoped_id (erase p) (erase t) 0 0 0 0 0 0 0 E (Nat.le_refl 0)).
  - symmetry. exact (ScopeSub.sub_at_4_scoped_id (erase p) (erase t) 0 0 0 0 0 0 0 E (Nat.le_refl 0)).
Qed.

Lemma instantiate_closed_identity a rho t :
  scoped Term (depth4 0 0 0 0) t = true -> instantiate_local a 0 rho t = Some t.
Proof.
  intro H; induction rho; simpl; auto.
  rewrite sub_closed_identity by exact H. exact IHrho.
Qed.

Lemma native_lift_zero a k t : lift a 0 k t = t.
Proof.
  assert (E : erase (lift a 0 k t) = erase t) by (rewrite native_lift_erase; apply ScopeSub.lift_zero).
  apply (f_equal read) in E. now rewrite !read_erase in E.
Qed.

Lemma sub_term_var0_closed p :
  scoped Term (depth4 0 0 0 0) p = true -> sub Term p 0 (var (BVar 0)) = Some p.
Proof.
  intro Hp. unfold sub,sub_at,sub_at_raw; cbn [axis_eqb].
  change (checked (splice (TermCoord (BVar 0)) (lift Stage 0 0 (lift Term 0 0 p))) = Some p).
  rewrite !native_lift_zero.
  assert (E : splice (TermCoord (BVar 0)) p = Some p) by (destruct p; reflexivity).
  rewrite E. unfold checked; cbn [bind_opt].
  rewrite (scoped_structural _ _ _ Hp); reflexivity.
Qed.

Theorem instantiate_term_var rho i p :
  closed_terms rho -> nth_error rho i = Some p ->
  instantiate_local Term 0 rho (var (BVar i)) = Some p.
Proof.
  intro Hr; revert i p; induction Hr as [|q ps Hq Hps IH]; intros [|i] p E; simpl in E; try discriminate.
  - inversion E; subst q; cbn [instantiate_local].
    rewrite sub_term_var0_closed by exact Hq.
    apply instantiate_closed_identity; exact Hq.
  - cbn [instantiate_local].
    assert (H : sub Term q 0 (var (BVar (S i))) = Some (var (BVar i))).
    { unfold sub,sub_at,sub_at_raw,checked,bind_opt,var; cbn [edit sub_leaf local_index selected_depth set_local_index]; simpl; now rewrite Nat.sub_0_r. }
    rewrite H. now apply IH.
Qed.

From VTape Require Import Canonicity NativeReducibility.
From VTape Require Confluence AlgebraicBridge.

Lemma native_sub_preserves_raw a p M N :
  NativeClosed a p -> raw_wf M -> sub a p 0 M = Some N -> raw_wf N.
Proof.
  intros HP HM E.
  apply AlgebraicBridge.raw_wf_equiv in HM.
  apply (proj2 (AlgebraicBridge.raw_wf_equiv N)).
  rewrite sub_reference in E; apply AlgebraicBridge.sub_erase in E as [_ E].
  rewrite E. destruct a; cbn [axis_num].
  - apply (proj1 (native_scoped_equiv p Stage (depth4 0 0 0 0))) in HP.
    rewrite ScopeSub.sub_2_eq. eapply ScopeSub.wf_raw_sub_at_2; [exact HP|exact HM].
  - assert (Hr : raw_wf p).
    { eapply scoped_to_raw; [|exact HP]. intros []; apply Nat.le_0_l. }
    apply AlgebraicBridge.raw_wf_equiv in Hr. rewrite ScopeSub.sub_4_eq.
    now apply ScopeSub.wf_raw_sub_at_4.
Qed.

Lemma native_sub_step_closed a p M N U V :
  NativeClosed a p -> Step M N ->
  sub a p 0 M = Some U -> sub a p 0 N = Some V -> Step U V.
Proof.
  intros HP HS HU HV.
  assert (Hpp : Step p p) by (apply (scoped_reflexive_native p a (depth4 0 0 0 0)); [intros []; apply Nat.le_0_l|exact HP]).
  apply native_step_equiv in HS,Hpp. apply native_step_equiv.
  rewrite sub_reference in HU,HV.
  apply AlgebraicBridge.sub_erase in HU as [_ HU].
  apply AlgebraicBridge.sub_erase in HV as [_ HV].
  rewrite HU,HV. destruct a; cbn [axis_num].
  - assert (Hp' : scoped Stage (depth4 1 0 0 0) p = true).
    { eapply scoped_mono_native; [|exact HP]. intros [[]|[]]; simpl; lia. }
    apply (proj1 (native_scoped_equiv p Stage (depth4 1 0 0 0))) in Hp'.
    eapply Confluence.pstep_sub_2; [exact Hp'|exact Hpp|exact HS].
  - assert (Hr : raw_wf p).
    { apply (scoped_to_raw p (depth4 0 0 0 0)); [intros []; apply Nat.le_0_l|exact HP]. }
    apply AlgebraicBridge.raw_wf_equiv in Hr. eapply Confluence.pstep_sub_4; eauto.
Qed.

Lemma native_sub_steps_closed a p M N :
  NativeClosed a p -> raw_wf M -> Steps M N ->
  forall U V, sub a p 0 M = Some U -> sub a p 0 N = Some V -> Steps U V.
Proof.
  intros HP HM HS. induction HS; intros U V HU HV.
  - rewrite HU in HV; inversion HV; constructor.
  - assert (Hraw : raw_wf u) by (eapply native_step_preserves_raw; eauto).
    destruct (sub_scoped_raw_total a p u) as [W [HW _]].
    { exists (depth4 0 0 0 0); exact HP. }
    { exact Hraw. }
    eapply steps_next; [eapply native_sub_step_closed; eauto|eapply IHHS; eauto].
Qed.

Theorem native_sub_conv_closed a p M N U V :
  NativeClosed a p -> Conv M N ->
  sub a p 0 M = Some U -> sub a p 0 N = Some V -> Conv U V.
Proof.
  intros HP [HM [HN [W [HW [HMW HNW]]]]] HU HV.
  destruct (sub_scoped_raw_total a p W) as [Z [HZ _]].
  { exists (depth4 0 0 0 0); exact HP. }
  { exact HW. }
  split; [exact (native_sub_preserves_raw a p M U HP HM HU)|split; [exact (native_sub_preserves_raw a p N V HP HN HV)|]].
  exists Z; split; [exact (native_sub_preserves_raw a p W Z HP HW HZ)|].
  split; [exact (native_sub_steps_closed a p M W HP HM HMW U Z HU HZ)|exact (native_sub_steps_closed a p N W HP HN HNW V Z HV HZ)].
Qed.

Lemma stage_images_closed sv : Forall (NativeClosed Stage) (stage_images sv).
Proof. induction sv; constructor; auto; reflexivity. Qed.

Theorem instantiate_local_conv a rho :
  Forall (NativeClosed a) rho ->
  forall M N U V, Conv M N ->
  instantiate_local a 0 rho M = Some U ->
  instantiate_local a 0 rho N = Some V -> Conv U V.
Proof.
  induction 1 as [|p ps Hp Hps IH]; intros M N U V HC HU HV; cbn [instantiate_local] in HU,HV.
  - inversion HU; inversion HV; subst; exact HC.
  - destruct (sub a p 0 M) as [M'|] eqn:EM;
      destruct (sub a p 0 N) as [N'|] eqn:EN; cbn [bind_opt] in HU,HV; try discriminate.
    apply (IH M' N' U V); auto.
    exact (native_sub_conv_closed a p M N M' N' Hp HC EM EN).
Qed.

Theorem close_locals_conv sv tv M N U V :
  closed_terms tv -> Conv M N ->
  close_locals sv tv M = Some U -> close_locals sv tv N = Some V -> Conv U V.
Proof.
  intros HT HC HU HV. unfold close_locals in HU,HV.
  destruct (instantiate_local Stage 0 (stage_images sv) M) as [M'|] eqn:EM;
    destruct (instantiate_local Stage 0 (stage_images sv) N) as [N'|] eqn:EN;
    cbn [bind_opt] in HU,HV; try discriminate.
  pose proof (instantiate_local_conv Stage (stage_images sv) (stage_images_closed sv) M N M' N' HC EM EN) as H.
  exact (instantiate_local_conv Term tv HT M' N' U V H HU HV).
Qed.
