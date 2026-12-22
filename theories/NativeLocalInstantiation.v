(** * Closing the two local axes by sequences of closed images.
    This is a foundation for logical-relations environments for the native
    kernel; it does not assert typing preservation or normalization. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeComprehension NativeBoundary NativeCanonicityShapes NativeCanonicity NativeTypingScope.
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
      { unfold stage_leaf, sub, sub_at, sub_at_raw; destruct use; cbn [edit Algebraic.tape_para sub_leaf local_index selected_depth set_local_index checked bind_opt]; simpl; try rewrite Nat.sub_0_r; reflexivity. }
      cbn [stage_images map instantiate_local]. rewrite E.
      apply IH. exact Hs.
Qed.

From VTape Require Import NativeParallelDevelopment.

Lemma sub_closed_identity a p t :
  scoped Term (depth4 0 0 0 0) t = true -> sub a p 0 t = Some t.
Proof. intro H; eapply native_sub_scoped_identity; [exact H|destruct a; reflexivity]. Qed.

Lemma instantiate_closed_identity a rho t :
  scoped Term (depth4 0 0 0 0) t = true -> instantiate_local a 0 rho t = Some t.
Proof.
  intro H; induction rho; simpl; auto.
  rewrite sub_closed_identity by exact H. exact IHrho.
Qed.

Lemma native_lift_zero a k t : lift a 0 k t = t.
Proof. apply boundary_lift_zero. Qed.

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
    { unfold sub,sub_at,sub_at_raw,checked,bind_opt,var; cbn [edit Algebraic.tape_para sub_leaf local_index selected_depth set_local_index]; simpl; now rewrite Nat.sub_0_r. }
    rewrite H. now apply IH.
Qed.

From VTape Require Import NativeReducibility.

From VTape Require Import NativeTypingScope.
Lemma native_sub_preserves_raw a p M N :
  NativeClosed a p -> raw_wf M -> sub a p 0 M = Some N -> raw_wf N.
Proof.
 intros HP HM E. eapply native_raw_sub_direct; [|exact HM|exact E].
 exists 0,0. eapply scoped_mono_native; [|exact HP].
 intros [[]|[]]; cbn [depth4]; lia.
Qed.

Lemma native_sub_step_closed a p M N U V :
  NativeClosed a p -> Step M N ->
  sub a p 0 M = Some U -> sub a p 0 N = Some V -> Step U V.
Proof.
 intros HP HS HU HV.
 assert (Hport:ScopedPort a p).
 { exists 0,0. eapply scoped_mono_native; [|exact HP].
   intros [[]|[]]; simpl; lia. }
 exact (native_parallel_sub_compat a p p M N U V 0 Hport (port_refl _ _ Hport) HS HU HV).
Qed.

Lemma native_sub_steps_closed a p M N :
  NativeClosed a p -> raw_wf M -> Steps M N ->
  forall U V, sub a p 0 M = Some U -> sub a p 0 N = Some V -> Steps U V.
Proof.
  intros HP HM HS. induction HS; intros U V HU HV.
  - rewrite HU in HV; inversion HV; constructor.
  - assert (Hraw : raw_wf u) by (exact (port_step Term t u HM H)).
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

(** Closure commutes with tape constructors. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeReducibility NativeCanonicityShapes NativeCanonicity.
From VTape Require Import NativeParallelDevelopment.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma native_sub_at_other_depth a p d2 d4 :
  NativeClosed a p ->
  forall t,
    sub_at a p d2 d4 t =
    sub a p (match a with Stage => d2 | Term => d4 end) t.
Proof.
  intros Hp t.
  exact (native_sub_at_other_depth_generic a p 0 0 0 d2 d4 t Hp).
Qed.

Lemma sub_structural_total_at a p t k :
  NativeClosed a p -> structuralb t = true ->
  exists u, sub a p k t = Some u /\ structuralb u = true.
Proof.
  intros HP HT. unfold sub,sub_at,sub_at_raw.
  assert (Hleaf : forall st hd, exists u, sub_leaf a p st hd = Some u /\ structuralb u = true).
  { destruct a.
    - destruct p as [cs hd]; destruct cs; [|discriminate].
      destruct hd as [[] s|v]; try discriminate. apply sub_leaf_stage_total.
    - apply sub_leaf_term_total. eapply scoped_structural; exact HP. }
  destruct (edit_total_structural (advance_sub a) (sub_leaf a p) Hleaf t
    (if axis_eqb a Stage then k else 0, if axis_eqb a Term then k else 0) HT) as [u [Eu Hu]].
  exists u; unfold checked; rewrite Eu; cbn [bind_opt]; rewrite Hu; auto.
Qed.

Definition sub_depths a k : LocalDepth :=
  (if axis_eqb a Stage then k else 0, if axis_eqb a Term then k else 0).
Lemma checked_some t u : checked t = Some u -> t = Some u /\ structuralb u = true.
Proof.
  exact (NativeParallelDevelopment.checked_some_exact t u).
Qed.
Lemma sub_raw_some a p k t u : sub a p k t = Some u ->
  edit (advance_sub a) (sub_leaf a p) (sub_depths a k) t = Some u /\ structuralb u = true.
Proof. intro H; apply (checked_some _ _ H). Qed.

Lemma map_opt_sub_raw a p k xs ys : map_opt (sub a p k) xs = Some ys ->
  map_opt (edit (advance_sub a) (sub_leaf a p) (sub_depths a k)) xs = Some ys /\
  length ys = length xs /\ forallb structuralb ys = true.
Proof.
  intro H.
  change (map_opt (fun u => checked (edit (advance_sub a) (sub_leaf a p) (sub_depths a k) u)) xs=Some ys) in H.
  destruct (map_opt_checked_some _ _ _ H) as [E [Hys El]].
  repeat split; auto.
Qed.

Lemma sub_depths_selected a k : selected_depth a (sub_depths a k) = k.
Proof. destruct a; reflexivity. Qed.
Lemma advance_sub_selected a sh k st :
  advance_sub a sh (sub_depths a k) = Some st ->
  selected_depth a st = k + increment (shape_action sh) (Local a).
Proof.
  unfold advance_sub. destruct (keep (shape_action sh) (Local a)) eqn:H; [|discriminate].
  intro E; inversion E; subst st.
  destruct a.
  - change (run_action (shape_action sh) (depth4 0 k 0 0) (Local Stage) =
      k + increment (shape_action sh) (Local Stage)).
    unfold run_action; rewrite H; simpl; lia.
  - change (run_action (shape_action sh) (depth4 0 0 0 k) (Local Term) =
      k + increment (shape_action sh) (Local Term)).
    unfold run_action; rewrite H; simpl; lia.
Qed.

Lemma sub_prepend_closed_general a p k c M ys N :
  NativeClosed a p ->
  arity_ok (shape c) (length (args c)) = true ->
  (keep (shape_action (shape c)) (Local a) = false -> structuralb M = true) ->
  map_opt (sub a p k) (args c) = Some ys ->
  (if keep (shape_action (shape c)) (Local a)
    then sub a p (k + increment (shape_action (shape c)) (Local a)) M
    else Some M) = Some N ->
  sub a p k (c |>> M) = Some (with_args ys c |>> N).
Proof.
  intros HP HA HM Hargs Hbody.
  eapply native_sub_prepend_single; [|exact HA|exact HM|exact Hargs|exact Hbody].
  exact (locally_stage_closed_single_depth a p 0 0 0 HP).
Qed.

Lemma sub_prepend_closed a p k c M ys N :
  NativeClosed a p ->
  structuralb (c |>> M) = true ->
  map_opt (sub a p k) (args c) = Some ys ->
  (if keep (shape_action (shape c)) (Local a)
    then sub a p (k + increment (shape_action (shape c)) (Local a)) M
    else Some M) = Some N ->
  sub a p k (c |>> M) = Some (with_args ys c |>> N).
Proof.
  intros HP Hs Ha Hm; rewrite structuralb_prepend in Hs.
  apply andb_true_iff in Hs as [Hs HM]; apply andb_true_iff in Hs as [Harity _].
  eapply sub_prepend_closed_general; eauto.
Qed.

Lemma map_opt_raw_to_sub a p k xs ys :
  map_opt (edit (advance_sub a) (sub_leaf a p) (sub_depths a k)) xs = Some ys ->
  forallb structuralb ys = true -> map_opt (sub a p k) xs = Some ys.
Proof.
  exact (map_opt_checked_inv (edit (advance_sub a) (sub_leaf a p) (sub_depths a k)) xs ys).
Qed.

Lemma sub_prepend_closed_inv a p k c M U :
  NativeClosed a p ->
  sub a p k (c |>> M) = Some U ->
  exists ys N,
    map_opt (sub a p k) (args c) = Some ys /\
    (if keep (shape_action (shape c)) (Local a)
      then sub a p (k + increment (shape_action (shape c)) (Local a)) M
      else Some M) = Some N /\
    U = with_args ys c |>> N.
Proof.
  intros HP H.
  eapply native_sub_prepend_single_inv; [|exact H].
  exact (locally_stage_closed_single_depth a p 0 0 0 HP).
Qed.

Lemma map_opt_bind_compose {A B C : Type} (f : A -> option B) (g : B -> option C) xs :
  map_opt (fun t => bind_opt (f t) g) xs = bind_opt (map_opt f xs) (map_opt g).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [map_opt]. destruct (f x) as [y|] eqn:E; [|reflexivity].
  cbn [bind_opt]. rewrite IH.
  destruct (map_opt f xs) as [ys|] eqn:F; cbn [bind_opt].
  - cbn [option_map bind_opt map_opt]; destruct (g y), (map_opt g ys); reflexivity.
  - destruct (g y); reflexivity.
Qed.

Lemma map_opt_some_id {A : Type} xs : map_opt (fun x : A => Some x) xs = Some xs.
Proof. induction xs; simpl; [reflexivity|now rewrite IHxs]. Qed.

Lemma map_opt_sub_length a p k xs ys :
  map_opt (sub a p k) xs = Some ys -> length ys = length xs.
Proof. intro H; exact (proj1 (proj2 (map_opt_sub_raw _ _ _ _ _ H))). Qed.

Lemma instantiate_prepend_active a rho k c M ys N :
  Forall (NativeClosed a) rho ->
  keep (shape_action (shape c)) (Local a) = true ->
  arity_ok (shape c) (length (args c)) = true ->
  map_opt (instantiate_local a k rho) (args c) = Some ys ->
  instantiate_local a (k + increment (shape_action (shape c)) (Local a)) rho M = Some N ->
  instantiate_local a k rho (c |>> M) = Some (with_args ys c |>> N).
Proof.
  intros Hr; revert c M ys N; induction Hr as [|p ps Hp Hps IH]; intros c M ys N Hkeep Harty Hargs Hbody.
  - change (map_opt (fun x => Some x) (args c) = Some ys) in Hargs.
    rewrite map_opt_some_id in Hargs; inversion Hargs; subst.
    change (Some M = Some N) in Hbody; inversion Hbody; subst.
    destruct c; reflexivity.
  - change (map_opt (fun t => bind_opt (sub a p k t) (instantiate_local a k ps)) (args c) = Some ys) in Hargs.
    rewrite map_opt_bind_compose in Hargs.
    destruct (map_opt (sub a p k) (args c)) as [zs|] eqn:Hzs; [|discriminate].
    cbn [bind_opt] in Hargs.
    cbn [instantiate_local] in Hbody.
    destruct (sub a p (k+increment (shape_action (shape c)) (Local a)) M) as [M'|] eqn:HM; [|discriminate].
    cbn [bind_opt] in Hbody |- *.
    cbn [instantiate_local].
    assert (G : sub a p k (c |>> M) = Some (with_args zs c |>> M')).
    { eapply sub_prepend_closed_general; [exact Hp|exact Harty|congruence|exact Hzs|now rewrite Hkeep]. }
    rewrite G; cbn [bind_opt].
    specialize (IH (with_args zs c) M' ys N).
    cbn [with_args shape args] in IH. rewrite (map_opt_sub_length _ _ _ _ _ Hzs) in IH.
    pose proof (IH Hkeep Harty Hargs Hbody) as Hfinal.
    exact Hfinal.
Qed.

Lemma instantiate_prepend_active_inv a rho k c M U :
  Forall (NativeClosed a) rho ->
  keep (shape_action (shape c)) (Local a) = true ->
  instantiate_local a k rho (c |>> M) = Some U ->
  exists ys N, map_opt (instantiate_local a k rho) (args c) = Some ys /\
    instantiate_local a (k+increment (shape_action (shape c)) (Local a)) rho M = Some N /\
    U = with_args ys c |>> N.
Proof.
  intros Hr; revert c M U; induction Hr as [|p ps Hp Hps IH]; intros c M U Hkeep H.
  - cbn [instantiate_local] in H; inversion H; subst U.
    exists (args c),M; split; [apply map_opt_some_id|split; [reflexivity|destruct c; reflexivity]].
  - cbn [instantiate_local] in H.
    destruct (sub a p k (c |>> M)) as [U'|] eqn:E; [|discriminate].
    destruct (sub_prepend_closed_inv _ _ _ _ _ _ Hp E) as [zs [M' [Hargs [Hbody ->]]]].
    rewrite Hkeep in Hbody. cbn [bind_opt] in H.
    destruct (IH (with_args zs c) M' U Hkeep H) as [ys [N [Hzs [HN ->]]]].
    cbn [with_args shape args] in *.
    exists ys,N; split.
    + change (map_opt (fun t => bind_opt (sub a p k t) (instantiate_local a k ps)) (args c) = Some ys).
      rewrite map_opt_bind_compose, Hargs. exact Hzs.
    + split; [cbn [instantiate_local]; rewrite Hbody; exact HN|reflexivity].
Qed.

Lemma instantiate_seal_keep a rho k mode M N :
  Forall (NativeClosed a) rho ->
  keep (shape_action (Seal mode)) (Local a) = true ->
  instantiate_local a k rho M = Some N ->
  instantiate_local a k rho (cell_seal mode |>> M) = Some (cell_seal mode |>> N).
Proof.
  intros Hr HK HM. apply (instantiate_prepend_active a rho k (cell_seal mode) M [] N Hr HK).
  - reflexivity.
  - reflexivity.
  - exact (eq_ind_r (fun i => instantiate_local a i rho M = Some N) HM (Nat.add_0_r k)).
Qed.

Lemma instantiate_seal_drop a rho k mode M :
  Forall (NativeClosed a) rho ->
  keep (shape_action (Seal mode)) (Local a) = false ->
  structuralb M = true ->
  instantiate_local a k rho (cell_seal mode |>> M) = Some (cell_seal mode |>> M).
Proof.
  intros Hr HK HM; induction Hr as [|p ps Hp Hps IH]; [reflexivity|].
  cbn [instantiate_local].
  assert (E : sub a p k (cell_seal mode |>> M) = Some (cell_seal mode |>> M)).
  { apply (sub_prepend_closed_general a p k (cell_seal mode) M [] M Hp); try reflexivity.
    - intro; exact HM.
    - change ((if keep (shape_action (Seal mode)) (Local a) then sub a p (k + increment (shape_action (Seal mode)) (Local a)) M else Some M) = Some M); now rewrite HK. }
  rewrite E; exact IH.
Qed.

Lemma map_opt_length {A B} (f : A -> option B) xs ys :
  map_opt f xs = Some ys -> length xs = length ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys H; cbn [map_opt bind_opt] in H.
  - inversion H; reflexivity.
  - destruct (f x) as [y|] eqn:E; [|discriminate].
    destruct (map_opt f xs) as [l|] eqn:F; [|discriminate].
    inversion H; subst ys. simpl. f_equal; apply IH; reflexivity.
Qed.

Definition close_cell_body sv tv (c : Cell tm) M :=
  bind_opt (instantiate_local Stage (increment (shape_action (shape c)) (Local Stage)) (stage_images sv) M)
    (instantiate_local Term (increment (shape_action (shape c)) (Local Term)) tv).

Lemma close_prepend_active sv tv c M ys N :
  closed_terms tv ->
  keep (shape_action (shape c)) (Local Stage) = true ->
  keep (shape_action (shape c)) (Local Term) = true ->
  arity_ok (shape c) (length (args c)) = true ->
  map_opt (close_locals sv tv) (args c) = Some ys ->
  close_cell_body sv tv c M = Some N ->
  close_locals sv tv (c |>> M) = Some (with_args ys c |>> N).
Proof.
  intros Htv Hstage Hterm Harity Hargs Hbody.
  unfold close_locals in Hargs. rewrite map_opt_bind_compose in Hargs.
  destruct (map_opt (instantiate_local Stage 0 (stage_images sv)) (args c)) as [zs|] eqn:E; [|discriminate].
  cbn [bind_opt] in Hargs.
  unfold close_cell_body in Hbody.
  destruct (instantiate_local Stage (increment (shape_action (shape c)) (Local Stage)) (stage_images sv) M) as [M'|] eqn:F; [|discriminate].
  cbn [bind_opt] in Hbody.
  unfold close_locals.
  pose proof (instantiate_prepend_active Stage (stage_images sv) 0 c M zs M'
    (stage_images_closed sv) Hstage Harity E F) as G.
  rewrite G; cbn [bind_opt].
  assert (Hlen : length (args c) = length zs) by exact (map_opt_length _ _ _ E).
  apply (instantiate_prepend_active Term tv 0 (with_args zs c) M' ys N Htv Hterm).
  - cbn [with_args shape args]; now rewrite <- Hlen.
  - exact Hargs.
  - exact Hbody.
Qed.

Lemma close_prepend_active_inv sv tv c M U :
  closed_terms tv ->
  keep (shape_action (shape c)) (Local Stage) = true ->
  keep (shape_action (shape c)) (Local Term) = true ->
  close_locals sv tv (c |>> M) = Some U ->
  exists ys N, map_opt (close_locals sv tv) (args c) = Some ys /\
    close_cell_body sv tv c M = Some N /\ U = with_args ys c |>> N.
Proof.
  intros Htv Hstage Hterm H. unfold close_locals in H.
  destruct (instantiate_local Stage 0 (stage_images sv) (c |>> M)) as [X|] eqn:E; [|discriminate].
  destruct (instantiate_prepend_active_inv Stage (stage_images sv) 0 c M X (stage_images_closed sv) Hstage E)
    as [zs [M' [Hargs [Hbody ->]]]].
  cbn [bind_opt] in H.
  destruct (instantiate_prepend_active_inv Term tv 0 (with_args zs c) M' U Htv Hterm H)
    as [ys [N [Hys [HN ->]]]].
  cbn [with_args shape args] in *.
  exists ys,N; split.
  - unfold close_locals; rewrite map_opt_bind_compose, Hargs. exact Hys.
  - split; [unfold close_cell_body; cbn [Nat.add] in Hbody; rewrite Hbody; exact HN|reflexivity].
Qed.

Lemma close_apply_congruence sv tv a P F p f :
  closed_terms tv -> close_locals sv tv P = Some p -> close_locals sv tv F = Some f ->
  close_locals sv tv (cell_apply a P |>> F) = Some (cell_apply a p |>> f).
Proof.
  intros HT HP HF. apply (close_prepend_active sv tv (cell_apply a P) F [p] f HT); try reflexivity.
  - cbn [cell_apply args map_opt bind_opt]. now rewrite HP.
  - exact HF.
Qed.

From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.

Definition inst_stage (p s : StageExpr) : StageExpr :=
 match base s with
 | StageVar (BVar 0) => mkStage (base p) (offset p + offset s)
 | StageVar (BVar (S i)) => mkStage (StageVar (BVar i)) (offset s)
 | _ => s
 end.

Definition inst_decl (p : StageExpr) (d : StageDecl) : StageDecl :=
 mkDecl (limiting d) (inst_stage p (upper d)) (map (inst_stage p) (lowers d)).

Lemma eval_stage_offset_add F B s k :
 eval_stage F B (mkStage (base s) (offset s + k)) =
 ord_add (eval_stage F B s) k.
Proof.
 destruct s as [[n|[x|i]] off]; unfold eval_stage,ord_add; simpl; f_equal; lia.
Qed.

Lemma eval_inst_stage F B p s :
 eval_stage F B (inst_stage p s) =
 eval_stage F (extend_local_val (eval_stage F B p) B) s.
Proof.
 destruct s as [[n|[x|[|i]]] off]; try reflexivity.
 change (eval_stage F B (mkStage (base p) (offset p + off)) =
         ord_add (eval_stage F B p) off).
 apply eval_stage_offset_add.
Qed.

Lemma sat_decl_inst_stage F B p w d :
 sat_decl F B w (inst_decl p d) <->
 sat_decl F (extend_local_val (eval_stage F B p) B) w d.
Proof.
 destruct d as [lim up lows]. unfold sat_decl,inst_decl; cbn [limiting upper lowers].
 rewrite eval_inst_stage.
 assert (E : Forall (fun low => ord_lt (eval_stage F B low) w) (map (inst_stage p) lows)
 <-> Forall (fun low => ord_lt (eval_stage F (extend_local_val (eval_stage F B p) B) low) w) lows).
 { rewrite Forall_map, !Forall_forall. split; intros H s Hs; specialize (H s Hs);
   try rewrite eval_inst_stage in H; try rewrite eval_inst_stage; exact H. }
 rewrite E; tauto.
Qed.

Lemma stage_wf_offset C s k : StageWf C s -> StageWf C (mkStage (base s) k).
Proof. destruct s; exact (fun H => H). Qed.

Lemma stage_wf_inst C d p s :
 StageWf C p -> StageWf (push_local (StageDomain d) C) s -> StageWf C (inst_stage p s).
Proof.
 intros Hp Hs. destruct s as [[n|[x|[|i]]] off].
 - exact Hs.
 - exact Hs.
 - apply stage_wf_offset; exact Hp.
 - unfold StageWf in *. cbn [inst_stage base]. destruct Hs as [H _].
   split; [|exact I].
   change (i <? depth_stage C = true)%nat.
   change (S i <? S (depth_stage C) = true)%nat in H.
   apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma stage_decl_wf_inst C d p e :
 StageWf C p -> StageDeclWf (push_local (StageDomain d) C) e -> StageDeclWf C (inst_decl p e).
Proof.
 intros Hp [Hup Hlo]. split; cbn [inst_decl upper lowers].
 - eapply stage_wf_inst; eauto.
 - rewrite Forall_map. apply Forall_forall; intros s Hs.
   eapply stage_wf_inst; [exact Hp|]. eapply Forall_forall; eauto.
Qed.

Lemma stage_le_inst C d p s t :
 StageIn C p d -> StageLe (push_local (StageDomain d) C) s t ->
 StageLe C (inst_stage p s) (inst_stage p t).
Proof.
 intros [Hp [_ Hin]] [Hs [Ht Hle]]. split; [eapply stage_wf_inst; eauto|].
 split; [eapply stage_wf_inst; eauto|].
 intros F B HV. rewrite !eval_inst_stage.
 apply Hle. apply valid_stage_local_extend; [exact HV|apply Hin; exact HV].
Qed.

Lemma stage_lt_inst C d p s t :
 StageIn C p d -> StageLt (push_local (StageDomain d) C) s t ->
 StageLt C (inst_stage p s) (inst_stage p t).
Proof.
 intros [Hp [_ Hin]] [Hs [Ht Hlt]]. split; [eapply stage_wf_inst; eauto|].
 split; [eapply stage_wf_inst; eauto|].
 intros F B HV. rewrite !eval_inst_stage.
 apply Hlt. apply valid_stage_local_extend; [exact HV|apply Hin; exact HV].
Qed.

Lemma stage_in_inst C d p s e :
 StageIn C p d -> StageIn (push_local (StageDomain d) C) s e ->
 StageIn C (inst_stage p s) (inst_decl p e).
Proof.
 intros [Hp [_ Hin]] [Hs [He Hs_in]]. split; [eapply stage_wf_inst; eauto|].
 split; [eapply stage_decl_wf_inst; eauto|].
 intros F B HV. rewrite eval_inst_stage. apply sat_decl_inst_stage, Hs_in.
 apply valid_stage_local_extend; [exact HV|apply Hin; exact HV].
Qed.

Lemma stage_inhabited_inst C d p e :
 StageIn C p d -> Inhabited (push_local (StageDomain d) C) e -> Inhabited C (inst_decl p e).
Proof.
 intros [Hp [_ Hin]] [He Hinh]. split; [eapply stage_decl_wf_inst; eauto|].
 intros F B HV. pose proof (valid_stage_local_extend _ _ _ _ _ HV (Hin F B HV)) as HV'.
 destruct (Hinh _ _ HV') as [v Hsat]. exists v; apply sat_decl_inst_stage; exact Hsat.
Qed.

Lemma sub_stage_atom_inst p s : sub Stage (stage p) 0 (stage s) = Some (stage (inst_stage p s)).
Proof.
 destruct s as [[n|[x|[|i]]] off]; try reflexivity.
 destruct p as [[n|[x|i]] offp]; try reflexivity.
 all: unfold sub,sub_at,sub_at_raw,lift_image,checked; simpl; f_equal; simpl; try reflexivity.
 all: rewrite ?Nat.add_0_r, ?Nat.sub_0_r; reflexivity.
Qed.
Lemma sub_universe_inst p s : sub Stage (stage p) 0 (univ s) = Some (univ (inst_stage p s)).
Proof.
 destruct s as [[n|[x|[|i]]] off]; try reflexivity.
 destruct p as [[n|[x|i]] offp]; try reflexivity.
 all: unfold sub,sub_at,sub_at_raw,lift_image,checked; simpl; f_equal; simpl; try reflexivity.
 all: rewrite ?Nat.add_0_r, ?Nat.sub_0_r; reflexivity.
Qed.


Definition closed_stage (sv : list ord_w2) (s : StageExpr) :=
 eval_stage (fun _ => ord_zero) (local_values sv) s.
Definition close_stage sv s := ordinal_stage (closed_stage sv s).
Definition close_decl sv d :=
 mkDecl (limiting d) (close_stage sv (upper d)) (map (close_stage sv) (lowers d)).

Lemma eval_ordinal_stage F B v :
 eval_stage F B (ordinal_stage v) = v.
Proof. destruct v; reflexivity. Qed.
Lemma eval_close_stage sv s F B :
 eval_stage F B (close_stage sv s) = closed_stage sv s.
Proof. unfold close_stage; apply eval_ordinal_stage. Qed.

Lemma sat_decl_close_decl sv v d :
 sat_decl (fun _ => ord_zero) (fun _ => ord_zero) v (close_decl sv d) <->
 sat_decl (fun _ => ord_zero) (local_values sv) v d.
Proof.
 destruct d as [lim up lows]. unfold sat_decl,close_decl; cbn [upper lowers limiting].
 rewrite eval_close_stage. unfold closed_stage at 1.
 assert (E : Forall (fun low => ord_lt (eval_stage (fun _ => ord_zero) (fun _ => ord_zero) low) v) (map (close_stage sv) lows) <->
 Forall (fun low => ord_lt (eval_stage (fun _ => ord_zero) (local_values sv) low) v) lows).
 { rewrite Forall_map, !Forall_forall. split; intros H s Hs; specialize (H s Hs);
   try rewrite eval_close_stage in H; try rewrite eval_close_stage; exact H. }
 rewrite E; tauto.
Qed.

Lemma closed_stage_lift sv v s :
 closed_stage (v::sv) (lift_stage 1 0 s) = closed_stage sv s.
Proof.
 unfold closed_stage.
 apply eval_lift_local_val.
Qed.

Lemma ord_lt_implies_le_native v w : ord_lt v w -> ord_le v w.
Proof. destruct v,w. unfold ord_lt, ord_le,ord_add; simpl; lia. Qed.
Lemma ord_add_monotone_native v w k : ord_le v w -> ord_le (ord_add v k) (ord_add w k).
Proof. destruct v,w. unfold ord_le,ord_add; simpl; lia. Qed.

Lemma stage_rank_bound sv d s :
 exists rank, forall v, sat_decl (fun _=>ord_zero) (fun _=>ord_zero) v (close_decl sv d) ->
 ord_le (closed_stage (v::sv) s) rank.
Proof.
 destruct s as [[tier|[x|[|i]]] off].
 - exists (Ord tier off). intros v H; unfold ord_le,closed_stage,eval_stage,ord_add,ord_lim; simpl; lia.
 - exists (ord_add ord_zero off). intros v H; unfold ord_le,closed_stage,eval_stage,ord_add; simpl; lia.
 - exists (ord_add (closed_stage sv (upper d)) off). intros v H.
   apply sat_decl_close_decl in H. destruct H as [_ [Hlt _]].
   change (ord_le (ord_add v off) (ord_add (closed_stage sv (upper d)) off)).
   apply ord_add_monotone_native, ord_lt_implies_le_native; exact Hlt.
 - exists (ord_add (local_values sv i) off). intros v H.
   change (ord_le (ord_add (local_values sv i) off) (ord_add (local_values sv i) off)).
   unfold ord_le; lia.
Qed.

Lemma stage_close_le C sv s t :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> StageLe C s t ->
 ord_le (closed_stage sv s) (closed_stage sv t).
Proof. intros HV [_ [_ Hle]]; apply Hle; exact HV. Qed.
Lemma stage_close_lt C sv s t :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> StageLt C s t ->
 ord_lt (closed_stage sv s) (closed_stage sv t).
Proof. intros HV [_ [_ Hlt]]; apply Hlt; exact HV. Qed.
Lemma stage_close_in C sv s d :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> StageIn C s d ->
 sat_decl (fun _=>ord_zero) (fun _=>ord_zero) (closed_stage sv s) (close_decl sv d).
Proof. intros HV [_ [_ Hs]]; apply sat_decl_close_decl, Hs; exact HV. Qed.
Lemma stage_close_inhabited C sv d :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> Inhabited C d ->
 exists v, sat_decl (fun _=>ord_zero) (fun _=>ord_zero) v (close_decl sv d).
Proof. intros HV [_ Hinh]. destruct (Hinh _ _ HV) as [v Hsat]. exists v; now apply sat_decl_close_decl. Qed.
Lemma stage_close_push_stage C sv d v :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) ->
 sat_decl (fun _=>ord_zero) (fun _=>ord_zero) v (close_decl sv d) ->
 ValidStageVal (push_local (StageDomain d) C) (fun _=>ord_zero) (local_values (v::sv)).
Proof.
 intros HV Hsat; apply sat_decl_close_decl in Hsat.
 change (ValidStageVal (push_local (StageDomain d) C) (fun _=>ord_zero) (extend_local_val v (local_values sv))).
 apply valid_stage_local_extend; auto.
Qed.
Lemma stage_close_push_term C sv A :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) ->
 ValidStageVal (push_local (TermDomain A) C) (fun _=>ord_zero) (local_values sv).
Proof. exact (fun H => H). Qed.

Definition project_stage_values (mode : SealMode) (sv : list ord_w2) :=
 if seal_mask mode (Local Stage) then sv else [].
Lemma stage_close_project C sv mode :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) ->
 ValidStageVal (project_ctx (Seal mode) C) (fun _=>ord_zero) (local_values (project_stage_values mode sv)).
Proof.
 intros [Hfree Hlocal].
 destruct mode as [[s t]|]; [destruct s,t|]; split; try exact Hfree; try exact Hlocal;
 intros i d E F; try discriminate.
Qed.
Lemma stage_close_project_eval C sv mode s :
 StageWf (project_ctx (Seal mode) C) s ->
 closed_stage (project_stage_values mode sv) s = closed_stage sv s.
Proof.
 intros [H _]. destruct mode as [[k t]|]; [destruct k,t|]; try reflexivity;
 destruct s as [[n|[x|i]] off]; try reflexivity; discriminate.
Qed.

Lemma close_decl_lift sv v d :
 close_decl (v::sv) (lift_decl 1 0 d) = close_decl sv d.
Proof.
 destruct d as [lim up lows]. unfold close_decl,lift_decl; cbn [limiting upper lowers].
 unfold close_stage. rewrite closed_stage_lift, map_map. f_equal.
 apply map_ext; intros s. now rewrite closed_stage_lift.
Qed.
Lemma close_decl_project C sv mode d :
 StageDeclWf (project_ctx (Seal mode) C) d ->
 close_decl (project_stage_values mode sv) d = close_decl sv d.
Proof.
 destruct d as [lim up lows]. intros [Hup Hlo].
 unfold close_decl,close_stage; cbn [limiting upper lowers] in *.
 rewrite (stage_close_project_eval _ _ _ _ Hup). f_equal.
 apply map_ext_in; intros s Hs.
 assert (Hw : StageWf (project_ctx (Seal mode) C) s) by (eapply Forall_forall; eauto).
 now rewrite (stage_close_project_eval _ _ _ _ Hw).
Qed.
Lemma stage_wf_no_free_scoped C (sv : list ord_w2) s :
 free_decls (stages C) = [] -> length sv = depth_stage C -> StageWf C s ->
 stage_scoped (depth4 0 (length sv) 0 0) s = true.
Proof.
 intros Hfree Hlen [H Hw]. destruct s as [[n|[x|i]] off].
 - reflexivity.
 - destruct Hw as [d [_ Hlookup]]. rewrite Hfree in Hlookup; discriminate.
 - rewrite Hlen; exact H.
Qed.
Lemma instantiate_term_stage_leaf tv use s :
 instantiate_local Term 0 tv (stage_leaf use s) = Some (stage_leaf use s).
Proof. induction tv; simpl; auto. Qed.
Lemma close_locals_stage_leaf sv tv use s :
 stage_scoped (depth4 0 (length sv) 0 0) s = true ->
 close_locals sv tv (stage_leaf use s) = Some (stage_leaf use (close_stage sv s)).
Proof.
 intros H. unfold close_locals,close_stage,closed_stage.
 rewrite (instantiate_stage_leaf_eval _ _ _ (fun _=>ord_zero) H).
 apply instantiate_term_stage_leaf.
Qed.
Lemma close_locals_stage_wf C sv tv use s :
 free_decls (stages C) = [] -> length sv = depth_stage C -> StageWf C s ->
 close_locals sv tv (stage_leaf use s) = Some (stage_leaf use (close_stage sv s)).
Proof. intros; apply close_locals_stage_leaf; eapply stage_wf_no_free_scoped; eauto. Qed.

(** Closing substitutions and the two local binder axes. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeComprehension NativeBoundary NativeCanonicity NativeCanonicityShapes NativeParallelDevelopment NativeReducibility.
From VTape Require Import NativeRawAssignmentFusion NativeParallelDevelopment.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition close_at sv tv ks kt t :=
  bind_opt (instantiate_local Stage ks (stage_images sv) t) (instantiate_local Term kt tv).

Definition Image (a : Axis) (p : tm) :=
  match a with Stage => exists s, p = stage s | Term => structuralb p = true end.
Definition bump a b := bit (axis_eqb a b).

Lemma closed_image a p : NativeClosed a p -> Image a p.
Proof.
  destruct a; intros H.
  - destruct p as [cs [[|] s|v]]; destruct cs; try discriminate. now exists s.
  - eapply scoped_structural; exact H.
Qed.

Lemma native_sub_at_total a p d2 d4 t :
  Image a p -> structuralb t = true ->
  exists u, sub_at a p d2 d4 t = Some u /\ structuralb u = true.
Proof.
  intros Hp Ht. unfold sub_at,sub_at_raw.
  assert (Hleaf : forall st hd, exists u, sub_leaf a p st hd = Some u /\ structuralb u = true).
  { destruct a; [destruct Hp as [s ->]; apply sub_leaf_stage_total|apply sub_leaf_term_total; exact Hp]. }
  destruct (edit_total_structural (advance_sub a) (sub_leaf a p) Hleaf t (d2,d4) Ht) as [u [Eu Hu]].
  exists u; unfold checked; rewrite Eu; cbn [bind_opt]; rewrite Hu; auto.
Qed.

Lemma native_sub_cutoff_total a p k t : Image a p -> structuralb t = true ->
  exists u, sub a p k t = Some u /\ structuralb u = true.
Proof. unfold sub. apply native_sub_at_total. Qed.

Lemma native_lift_closed a b p k c :
  NativeClosed b p -> lift a k c p = p.
Proof.
  intro H. eapply boundary_lift_absent; [exact H|destruct a; cbn [depth4]; lia].
Qed.

Lemma stage_image_scope p : Image Stage p ->
  exists m, scoped Stage (depth4 1 m 0 0) p = true.
Proof.
  intros [s ->]; destruct s as [[n|[x|i]] off].
  - exists 0; reflexivity.
  - exists 0; reflexivity.
  - exists (S i). change ((i <? S i) = true). apply Nat.ltb_lt; lia.
Qed.
Lemma image_structural a p : Image a p -> structuralb p = true.
Proof. destruct a; [intros [s ->]; reflexivity|auto]. Qed.
Lemma native_sub_image a b p q k q' :
  Image a p -> Image b q -> sub a p k q = Some q' -> Image b q'.
Proof.
  intros Hp Hq E. destruct b.
  - destruct Hq as [s ->]. destruct a.
    + destruct Hp as [z ->]. destruct s as [[n|[x|i]] off].
      * simpl in E; inversion E; eexists; reflexivity.
      * simpl in E; inversion E; eexists; reflexivity.
      * unfold sub,sub_at,sub_at_raw,checked,stage in E; cbn [axis_eqb edit Algebraic.tape_para sub_leaf local_index selected_depth] in E; simpl in E.
        destruct (i <? k); [inversion E; eexists; reflexivity|].
        destruct (i =? k); [destruct z as [[n|v] off']|]; inversion E; eexists; reflexivity.
    + simpl in E. inversion E. eexists; reflexivity.
  - exact (proj2 (sub_at_checked_raw _ _ _ _ _ _ E)).
Qed.


Lemma native_closed_beta_square a b p q M k :
  NativeClosed a p -> Image b q -> structuralb M = true ->
  bind_opt (sub b q 0 M) (sub a p k) =
  bind_opt (sub a p k q) (fun Q =>
    bind_opt (sub a p (k+bump a b) M) (sub b Q 0)).
Proof.
  intros HP HQ HM.
  eapply native_raw_single_substitution_beta.
  - exact (locally_stage_closed_single_depth a p 0 0 0 HP).
  - exact (closed_image a p HP).
  - exact HQ.
  - exact HM.
Qed.

Lemma instantiate_local_total a rho k M :
  Forall (NativeClosed a) rho -> structuralb M = true ->
  exists N, instantiate_local a k rho M = Some N /\ structuralb N = true.
Proof.
  intros Hr; revert M; induction Hr as [|p ps Hp Hps IH]; intros M HM; simpl.
  - eauto.
  - destruct (native_sub_cutoff_total a p k M (closed_image a p Hp) HM) as [M' [EM HM']].
    rewrite EM; exact (IH M' HM').
Qed.

Lemma instantiate_local_image a b rho k q Q :
  Forall (NativeClosed a) rho -> Image b q ->
  instantiate_local a k rho q = Some Q -> Image b Q.
Proof.
  intros Hr; revert q; induction Hr as [|p ps Hp Hps IH]; intros q Hq E; simpl in E.
  - inversion E; subst; exact Hq.
  - destruct (sub a p k q) as [q'|] eqn:Eq; simpl in E; try discriminate.
    exact (IH q' (native_sub_image a b p q k q' (closed_image a p Hp) Hq Eq) E).
Qed.

Theorem instantiate_local_beta_comm a b rho k q M :
  Forall (NativeClosed a) rho -> Image b q -> structuralb M = true ->
  bind_opt (sub b q 0 M) (instantiate_local a k rho) =
  bind_opt (instantiate_local a k rho q) (fun Q =>
    bind_opt (instantiate_local a (k+bump a b) rho M) (sub b Q 0)).
Proof.
  intros Hr; revert q M; induction Hr as [|p ps Hp Hps IH]; intros q M Hq HM.
  - simpl. destruct (sub b q 0 M); reflexivity.
  - pose proof (closed_image a p Hp) as Hpi.
    destruct (native_sub_cutoff_total b q 0 M Hq HM) as [M1 [EM1 HM1]].
    destruct (native_sub_cutoff_total a p k q Hpi (image_structural b q Hq)) as [q' [Eq' Hq'w]].
    pose proof (native_sub_image a b p q k q' Hpi Hq Eq') as Hq'i.
    destruct (native_sub_cutoff_total a p (k+bump a b) M Hpi HM) as [M2 [EM2 HM2]].
    pose proof (native_closed_beta_square a b p q M k Hp Hq HM) as E.
    rewrite EM1,Eq',EM2 in E; cbn [bind_opt] in E.
    cbn [instantiate_local]. rewrite EM1,Eq',EM2; cbn [bind_opt]. rewrite E.
    apply IH; assumption.
Qed.

Theorem close_at_beta_comm sv tv b q M :
  closed_terms tv -> Image b q -> structuralb M = true ->
  bind_opt (sub b q 0 M) (close_at sv tv 0 0) =
  bind_opt (close_at sv tv 0 0 q) (fun Q =>
    bind_opt (close_at sv tv (bump Stage b) (bump Term b) M) (sub b Q 0)).
Proof.
  intros HT HQ HM.
  pose proof (stage_images_closed sv) as HS.
  change (Forall (NativeClosed Term) tv) in HT.
  destruct (native_sub_cutoff_total b q 0 M HQ HM) as [M1 [EM1 HM1]].
  destruct (instantiate_local_total Stage (stage_images sv) 0 q HS (image_structural b q HQ)) as [q' [Eq' Hq'w]].
  pose proof (instantiate_local_image Stage b _ 0 q q' HS HQ Eq') as Hq'i.
  destruct (instantiate_local_total Stage (stage_images sv) (bump Stage b) M HS HM) as [M2 [EM2 HM2]].
  pose proof (instantiate_local_beta_comm Stage b (stage_images sv) 0 q M HS HQ HM) as E.
  cbn [Nat.add] in E. rewrite EM1,Eq',EM2 in E; cbn [bind_opt] in E.
  unfold close_at. rewrite EM1,Eq',EM2; cbn [bind_opt].
  rewrite E.
  exact (instantiate_local_beta_comm Term b tv 0 q' M2 HT Hq'i HM2).
Qed.

Lemma sub_closed_identity_at a b p q k : NativeClosed b q -> sub a p k q = Some q.
Proof. intro H; eapply native_sub_scoped_identity; [exact H|destruct a; cbn [depth4]; lia]. Qed.

Lemma instantiate_closed_identity_at a b rho k q :
  NativeClosed b q -> instantiate_local a k rho q = Some q.
Proof.
  intro H; induction rho; simpl; auto.
  rewrite (sub_closed_identity_at a b a0 q k H). exact IHrho.
Qed.
Lemma close_at_identity b sv tv ks kt q :
  NativeClosed b q -> close_at sv tv ks kt q = Some q.
Proof.
  intro H; unfold close_at.
  rewrite (instantiate_closed_identity_at Stage b _ _ _ H).
  exact (instantiate_closed_identity_at Term b _ _ _ H).
Qed.

Theorem close_extend_term sv tv p M :
  closed_terms tv -> NativeClosed Term p -> structuralb M = true ->
  close_locals sv (p::tv) M =
    bind_opt (close_at sv tv 0 1 M) (sub Term p 0).
Proof.
  intros HT Hp HM.
  change (Forall (NativeClosed Term) tv) in HT.
  destruct (instantiate_local_total Stage (stage_images sv) 0 M (stage_images_closed sv) HM) as [M1 [EM HM1]].
  unfold close_locals,close_at. rewrite EM. cbn [bind_opt instantiate_local].
  pose proof (instantiate_local_beta_comm Term Term tv 0 p M1 HT (closed_image Term p Hp) HM1) as E.
  rewrite (instantiate_closed_identity_at Term Term tv 0 p Hp) in E. exact E.
Qed.

Theorem close_extend_stage sv tv v M :
  closed_terms tv -> structuralb M = true ->
  close_locals (v::sv) tv M =
    bind_opt (close_at sv tv 1 0 M) (sub Stage (stage (ordinal_stage v)) 0).
Proof.
  intros HT HM.
  assert (H : NativeClosed Stage (stage (ordinal_stage v))) by reflexivity.
  pose proof (close_at_beta_comm sv tv Stage (stage (ordinal_stage v)) M HT (closed_image Stage _ H) HM) as E.
  rewrite (close_at_identity Stage sv tv 0 0 _ H) in E.
  unfold close_locals. cbn [stage_images map instantiate_local].
  change (close_at sv tv 0 0) with (fun t => bind_opt (instantiate_local Stage 0 (stage_images sv) t) (instantiate_local Term 0 tv)) in E.
  destruct (sub Stage (stage (ordinal_stage v)) 0 M); exact E.
Qed.

Lemma native_sub_lift_cancel a p k M :
  structuralb M = true -> sub a p k (lift a 1 k M) = Some M.
Proof. apply native_sub_lift_cancel_direct. Qed.

Lemma native_sub_stage_lift_term p k c M :
  Image Stage p -> structuralb M=true ->
  sub Stage p k (lift Term 1 c M) =
  option_map (lift Term 1 c) (sub Stage p k M).
Proof.
 intros Hp HM.
 destruct Hp as [s ->].
 destruct (native_sub_cutoff_total Stage (stage s) k M (ex_intro _ s eq_refl) HM) as [U [EU HU]].
 pose proof (native_lift_sub_at_checked_square Term Stage (stage s) M U 1 c k 0
   (ex_intro _ s eq_refl) EU) as H.
 cbn [selected_depth fst snd axis_eqb bit] in H; rewrite !Nat.add_0_r in H.
 change (sub Stage (stage s) k (lift Term 1 c M)=Some (lift Term 1 c U)) in H.
 now rewrite EU,H.
Qed.

Lemma instantiate_stage_lift_term rho k c M :
  structuralb M=true ->
  instantiate_local Stage k (stage_images rho) (lift Term 1 c M) =
  option_map (lift Term 1 c) (instantiate_local Stage k (stage_images rho) M).
Proof.
  revert M; induction rho as [|v rho IH]; intros M HM; simpl; auto.
  pose proof (closed_image Stage (stage (ordinal_stage v)) eq_refl) as Hp.
  rewrite (native_sub_stage_lift_term _ _ _ _ Hp HM).
  destruct (native_sub_cutoff_total Stage (stage (ordinal_stage v)) k M Hp HM) as [N [EN HN]].
  rewrite EN; simpl. exact (IH N HN).
Qed.

Theorem close_lift_term_cons sv tv p M :
  structuralb M = true ->
  close_locals sv (p::tv) (lift Term 1 0 M) = close_locals sv tv M.
Proof.
  intros HM. unfold close_locals.
  rewrite instantiate_stage_lift_term by exact HM.
  destruct (instantiate_local_total Stage (stage_images sv) 0 M (stage_images_closed sv) HM) as [N [EN HN]].
  rewrite EN; cbn [option_map bind_opt instantiate_local].
  rewrite native_sub_lift_cancel by exact HN. reflexivity.
Qed.

Theorem close_lift_stage_cons sv tv v M :
  structuralb M = true ->
  close_locals (v::sv) tv (lift Stage 1 0 M) = close_locals sv tv M.
Proof.
  intro HM. unfold close_locals. cbn [stage_images map instantiate_local].
  rewrite native_sub_lift_cancel by exact HM. reflexivity.
Qed.
