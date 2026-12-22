(** * Local-image closure algebra for semantic strong normalization.
    Free term neutrals are admitted: images still have no local variables. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeClosureCongruence NativeInstantiationAlgebra NativeSNSubstitution
  NativeLocalInstantiation NativeStrongNormalization NativeCanonicityProgress NativeCanonicityShapes
  NativeCanonicityScope NativeTypingScopeTransfer NativeReducibility Internal.TapeEncoding Internal.EncodingEquivalence
  Internal.ReductionTransport Internal.OperationTransport.
From VTape Require Internal.TapeScope Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma sub_prepend_local_inv a p k c M U :
  LocalImage a p ->
  sub a p k (c |>> M) = Some U ->
  exists ys N,
    map_opt (sub a p k) (args c) = Some ys /\
    (if keep (shape_action (shape c)) (Local a)
      then sub a p (k + increment (shape_action (shape c)) (Local a)) M
      else Some M) = Some N /\
    U = with_args ys c |>> N.
Proof.
  intros HP H; apply sub_raw_some in H as [H HS].
  rewrite edit_prepend in H.
  destruct (map_opt (edit (advance_sub a) (sub_leaf a p) (sub_depths a k)) (args c)) as [ys|] eqn:E; [|discriminate].
  cbn [bind_opt] in H.
  destruct (keep (shape_action (shape c)) (Local a)) eqn:F.
  - assert (Hadv : exists st, advance_sub a (shape c) (sub_depths a k) = Some st).
    { unfold advance_sub; rewrite F; eauto. }
    destruct Hadv as [[d2 d4] Hadv]. rewrite Hadv in H.
    destruct (edit (advance_sub a) (sub_leaf a p) (d2,d4) M) as [N|] eqn:G; [|discriminate].
    inversion H; subst U. rewrite structuralb_prepend in HS.
    apply andb_true_iff in HS as [HS HN]; apply andb_true_iff in HS as [_ Hys].
    cbn [args with_args] in Hys.
    exists ys,N; split; [eapply map_opt_raw_to_sub; eauto|split; [|reflexivity]].
    pose proof (advance_sub_selected _ _ _ _ Hadv) as Hk.
    assert (Hsub : sub_at a p d2 d4 M = Some N).
    { unfold sub_at,sub_at_raw; rewrite G; unfold checked; cbn [bind_opt]; now rewrite HN. }
    rewrite native_sub_at_other_depth_local in Hsub by exact HP.
    destruct a.
    + change (d2 = k + increment (shape_action (shape c)) (Local Stage)) in Hk.
      rewrite <- Hk; exact Hsub.
    + change (d4 = k + increment (shape_action (shape c)) (Local Term)) in Hk.
      rewrite <- Hk; exact Hsub.
  - assert (Hadv : advance_sub a (shape c) (sub_depths a k) = None)
      by (unfold advance_sub; now rewrite F).
    rewrite Hadv in H. inversion H; subst U.
    rewrite structuralb_prepend in HS. apply andb_true_iff in HS as [HS _].
    apply andb_true_iff in HS as [_ Hys]; cbn [args with_args] in Hys.
    exists ys,M; split; [eapply map_opt_raw_to_sub; eauto|auto].
Qed.

Lemma instantiate_prepend_local a rho k c M ys N :
  Forall (LocalImage a) rho ->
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
    { eapply sub_prepend_local_general; [exact Hp|exact Harty|congruence|exact Hzs|now rewrite Hkeep]. }
    rewrite G; cbn [bind_opt].
    specialize (IH (with_args zs c) M' ys N).
    cbn [with_args shape args] in IH. rewrite (map_opt_sub_length _ _ _ _ _ Hzs) in IH.
    pose proof (IH Hkeep Harty Hargs Hbody) as Hfinal.
    exact Hfinal.
Qed.

Lemma instantiate_prepend_local_inv a rho k c M U :
  Forall (LocalImage a) rho ->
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
    destruct (sub_prepend_local_inv _ _ _ _ _ _ Hp E) as [zs [M' [Hargs [Hbody ->]]]].
    rewrite Hkeep in Hbody. cbn [bind_opt] in H.
    destruct (IH (with_args zs c) M' U Hkeep H) as [ys [N [Hzs [HN ->]]]].
    cbn [with_args shape args] in *.
    exists ys,N; split.
    + change (map_opt (fun t => bind_opt (sub a p k t) (instantiate_local a k ps)) (args c) = Some ys).
      rewrite map_opt_bind_compose, Hargs. exact Hzs.
    + split; [cbn [instantiate_local]; rewrite Hbody; exact HN|reflexivity].
Qed.

Lemma instantiate_seal_keep_local a rho k mode M N :
  Forall (LocalImage a) rho ->
  keep (shape_action (Seal mode)) (Local a) = true ->
  instantiate_local a k rho M = Some N ->
  instantiate_local a k rho (cell_seal mode |>> M) = Some (cell_seal mode |>> N).
Proof.
  intros Hr HK HM. apply (instantiate_prepend_local a rho k (cell_seal mode) M [] N Hr HK).
  - reflexivity.
  - reflexivity.
  - exact (eq_ind_r (fun i => instantiate_local a i rho M = Some N) HM (Nat.add_0_r k)).
Qed.

Lemma instantiate_seal_drop_local a rho k mode M :
  Forall (LocalImage a) rho ->
  keep (shape_action (Seal mode)) (Local a) = false ->
  structuralb M = true ->
  instantiate_local a k rho (cell_seal mode |>> M) = Some (cell_seal mode |>> M).
Proof.
  intros Hr HK HM; induction Hr as [|p ps Hp Hps IH]; [reflexivity|].
  cbn [instantiate_local].
  assert (E : sub a p k (cell_seal mode |>> M) = Some (cell_seal mode |>> M)).
  { apply (sub_prepend_local_general a p k (cell_seal mode) M [] M Hp); try reflexivity.
    - intro; exact HM.
    - change ((if keep (shape_action (Seal mode)) (Local a) then sub a p (k + increment (shape_action (Seal mode)) (Local a)) M else Some M) = Some M); now rewrite HK. }
  rewrite E; exact IH.
Qed.

Lemma close_prepend_local sv tv c M ys N :
  Forall (LocalImage Term) tv ->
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
  pose proof (instantiate_prepend_local Stage (stage_images sv) 0 c M zs M'
    (stage_images_local_images sv) Hstage Harity E F) as G.
  rewrite G; cbn [bind_opt].
  assert (Hlen : length (args c) = length zs) by exact (map_opt_length _ _ _ E).
  apply (instantiate_prepend_local Term tv 0 (with_args zs c) M' ys N Htv Hterm).
  - cbn [with_args shape args]; now rewrite <- Hlen.
  - exact Hargs.
  - exact Hbody.
Qed.

Lemma close_prepend_local_inv sv tv c M U :
  Forall (LocalImage Term) tv ->
  keep (shape_action (shape c)) (Local Stage) = true ->
  keep (shape_action (shape c)) (Local Term) = true ->
  close_locals sv tv (c |>> M) = Some U ->
  exists ys N, map_opt (close_locals sv tv) (args c) = Some ys /\
    close_cell_body sv tv c M = Some N /\ U = with_args ys c |>> N.
Proof.
  intros Htv Hstage Hterm H. unfold close_locals in H.
  destruct (instantiate_local Stage 0 (stage_images sv) (c |>> M)) as [X|] eqn:E; [|discriminate].
  destruct (instantiate_prepend_local_inv Stage (stage_images sv) 0 c M X (stage_images_local_images sv) Hstage E)
    as [zs [M' [Hargs [Hbody ->]]]].
  cbn [bind_opt] in H.
  destruct (instantiate_prepend_local_inv Term tv 0 (with_args zs c) M' U Htv Hterm H)
    as [ys [N [Hys [HN ->]]]].
  cbn [with_args shape args] in *.
  exists ys,N; split.
  - unfold close_locals; rewrite map_opt_bind_compose, Hargs. exact Hys.
  - split; [unfold close_cell_body; cbn [Nat.add] in Hbody; rewrite Hbody; exact HN|reflexivity].
Qed.

Lemma close_apply_local_congruence sv tv a P F p f :
  Forall (LocalImage Term) tv -> close_locals sv tv P = Some p -> close_locals sv tv F = Some f ->
  close_locals sv tv (cell_apply a P |>> F) = Some (cell_apply a p |>> f).
Proof.
  intros HT HP HF. apply (close_prepend_local sv tv (cell_apply a P) F [p] f HT); try reflexivity.
  - cbn [cell_apply args map_opt bind_opt]. now rewrite HP.
  - exact HF.
Qed.

Lemma instantiate_local_total_local a rho k M :
  Forall (LocalImage a) rho -> structuralb M = true ->
  exists N, instantiate_local a k rho M = Some N /\ structuralb N = true.
Proof.
  intros Hr; revert M; induction Hr as [|p ps Hp Hps IH]; intros M HM; simpl.
  - eauto.
  - destruct (native_sub_cutoff_total a p k M (local_image_image a p Hp) HM) as [M' [EM HM']].
    rewrite EM; exact (IH M' HM').
Qed.

Lemma instantiate_local_image_local a b rho k q Q :
  Forall (LocalImage a) rho -> Image b q ->
  instantiate_local a k rho q = Some Q -> Image b Q.
Proof.
  intros Hr; revert q; induction Hr as [|p ps Hp Hps IH]; intros q Hq E; simpl in E.
  - inversion E; subst; exact Hq.
  - destruct (sub a p k q) as [q'|] eqn:Eq; simpl in E; try discriminate.
    exact (IH q' (native_sub_image a b p q k q' (local_image_image a p Hp) Hq Eq) E).
Qed.

Theorem instantiate_local_beta_comm_local a b rho k q M :
  Forall (LocalImage a) rho -> Image b q -> structuralb M = true ->
  bind_opt (sub b q 0 M) (instantiate_local a k rho) =
  bind_opt (instantiate_local a k rho q) (fun Q =>
    bind_opt (instantiate_local a (k+bump a b) rho M) (sub b Q 0)).
Proof.
  intros Hr; revert q M; induction Hr as [|p ps Hp Hps IH]; intros q M Hq HM.
  - simpl. destruct (sub b q 0 M); reflexivity.
  - pose proof (local_image_image a p Hp) as Hpi.
    destruct (native_sub_cutoff_total b q 0 M Hq HM) as [M1 [EM1 HM1]].
    destruct (native_sub_cutoff_total a p k q Hpi (image_structural b q Hq)) as [q' [Eq' Hq'w]].
    pose proof (native_sub_image a b p q k q' Hpi Hq Eq') as Hq'i.
    destruct (native_sub_cutoff_total a p (k+bump a b) M Hpi HM) as [M2 [EM2 HM2]].
    pose proof (native_local_beta_square a b p q M k Hp Hq HM) as E.
    rewrite EM1,Eq',EM2 in E; cbn [bind_opt] in E.
    cbn [instantiate_local]. rewrite EM1,Eq',EM2; cbn [bind_opt]. rewrite E.
    apply IH; assumption.
Qed.

Theorem close_at_beta_comm_local sv tv b q M :
  Forall (LocalImage Term) tv -> Image b q -> structuralb M = true ->
  bind_opt (sub b q 0 M) (close_at sv tv 0 0) =
  bind_opt (close_at sv tv 0 0 q) (fun Q =>
    bind_opt (close_at sv tv (bump Stage b) (bump Term b) M) (sub b Q 0)).
Proof.
  intros HT HQ HM.
  pose proof (stage_images_local_images sv) as HS.
  destruct (native_sub_cutoff_total b q 0 M HQ HM) as [M1 [EM1 HM1]].
  destruct (instantiate_local_total_local Stage (stage_images sv) 0 q HS (image_structural b q HQ)) as [q' [Eq' Hq'w]].
  pose proof (instantiate_local_image_local Stage b _ 0 q q' HS HQ Eq') as Hq'i.
  destruct (instantiate_local_total_local Stage (stage_images sv) (bump Stage b) M HS HM) as [M2 [EM2 HM2]].
  pose proof (instantiate_local_beta_comm_local Stage b (stage_images sv) 0 q M HS HQ HM) as E.
  cbn [Nat.add] in E. rewrite EM1,Eq',EM2 in E; cbn [bind_opt] in E.
  unfold close_at. rewrite EM1,Eq',EM2; cbn [bind_opt].
  rewrite E.
  exact (instantiate_local_beta_comm_local Term b tv 0 q' M2 HT Hq'i HM2).
Qed.


Lemma instantiate_absent_scope a b rho k t fs ls ft lt :
  scoped b (depth4 fs ls ft lt) t = true ->
  (match a with Stage => ls | Term => lt end) <= k ->
  instantiate_local a k rho t = Some t.
Proof.
  intros H Hk; induction rho as [|p ps IH]; simpl; auto.
  rewrite (sub_absent_scope a b p k t fs ls ft lt H Hk); exact IH.
Qed.
Lemma instantiate_local_identity_at a b rho k q :
  LocalImage b q -> instantiate_local a k rho q = Some q.
Proof.
  intro H. eapply instantiate_absent_scope; [exact H|destruct a; simpl; lia].
Qed.
Lemma close_at_local_identity b sv tv ks kt q :
  LocalImage b q -> close_at sv tv ks kt q = Some q.
Proof.
  intro H; unfold close_at.
  rewrite (instantiate_local_identity_at Stage b _ _ _ H).
  exact (instantiate_local_identity_at Term b _ _ _ H).
Qed.
Theorem close_extend_term_local sv tv p M :
  Forall (LocalImage Term) tv -> LocalImage Term p -> structuralb M = true ->
  close_locals sv (p::tv) M = bind_opt (close_at sv tv 0 1 M) (sub Term p 0).
Proof.
  intros HT Hp HM.
  destruct (instantiate_local_total_local Stage (stage_images sv) 0 M (stage_images_local_images sv) HM) as [M1 [EM HM1]].
  unfold close_locals,close_at. rewrite EM. cbn [bind_opt instantiate_local].
  pose proof (instantiate_local_beta_comm_local Term Term tv 0 p M1 HT (local_image_image Term p Hp) HM1) as E.
  rewrite (instantiate_local_identity_at Term Term tv 0 p Hp) in E. exact E.
Qed.
Theorem close_extend_stage_local sv tv v M :
  Forall (LocalImage Term) tv -> structuralb M = true ->
  close_locals (v::sv) tv M = bind_opt (close_at sv tv 1 0 M) (sub Stage (stage (ordinal_stage v)) 0).
Proof.
  intros HT HM.
  assert (H : LocalImage Stage (stage (ordinal_stage v))) by reflexivity.
  pose proof (close_at_beta_comm_local sv tv Stage (stage (ordinal_stage v)) M HT (local_image_image Stage _ H) HM) as E.
  rewrite (close_at_local_identity Stage sv tv 0 0 _ H) in E.
  unfold close_locals. cbn [stage_images map instantiate_local].
  change (close_at sv tv 0 0) with (fun t => bind_opt (instantiate_local Stage 0 (stage_images sv) t) (instantiate_local Term 0 tv)) in E.
  destruct (sub Stage (stage (ordinal_stage v)) 0 M); exact E.
Qed.

Lemma openarg_local_image a p : OpenArg a p -> LocalImage a p.
Proof. intros H. eapply scoped_mono_native; [|exact H]. intros [[]|[]]; simpl; lia. Qed.
Lemma open_terms_local_images tv : Forall OpenTerm tv -> Forall (LocalImage Term) tv.
Proof. induction 1; constructor; auto using openarg_local_image. Qed.

Lemma sub_stage_at_scoped p M k fs m ft n U :
  scoped Stage (depth4 fs 0 0 0) p = true ->
  scoped Term (depth4 fs (S m) ft n) M = true -> k<=m ->
  sub Stage p k M = Some U -> scoped Term (depth4 fs m ft n) U = true.
Proof.
  intros HP HM Hk E.
  apply native_scoped_equiv in HP,HM. apply native_scoped_equiv.
  rewrite sub_reference in E; apply ReductionBridge.sub_erase in E as [_ E].
  rewrite E. cbn [ReductionBridge.axis_num]; rewrite TapeScope.sub_2_eq.
  cbn [depth4 sort_num] in *.
  pose proof (TapeScope.H_scoped_sub_at_2 (erase p) fs 0 HP (erase M) 0 k 0 (S m) ft n HM) as H.
  replace (Nat.max (S m-1) (0+k)) with m in H by lia. exact H.
Qed.
Lemma sub_open_term_at_scoped p M k m n U :
  OpenArg Term p -> scoped Term (depth4 0 m 1 (S n)) M = true -> k<=n ->
  sub Term p k M = Some U -> scoped Term (depth4 0 m 1 n) U = true.
Proof.
  intros HP HM Hk E. unfold OpenArg,open_depth in HP.
  apply native_scoped_equiv in HP,HM. apply native_scoped_equiv.
  rewrite sub_reference in E; apply ReductionBridge.sub_erase in E as [_ E].
  rewrite E. cbn [ReductionBridge.axis_num]; rewrite TapeScope.sub_4_eq.
  cbn [depth4 sort_num] in *.
  pose proof (TapeScope.H_scoped_sub_at_4 (erase p) 0 0 1 0 HP (erase M) 0 0 k m (S n) HM) as H.
  replace (Nat.max m (0+0)) with m in H by lia.
  replace (Nat.max (S n-1) (0+k)) with n in H by lia. exact H.
Qed.

Theorem instantiate_stage_scoped_at rho k M : forall fs ft n,
  scoped Term (depth4 fs (k+length rho) ft n) M = true ->
  exists U, instantiate_local Stage k (stage_images rho) M = Some U /\
    scoped Term (depth4 fs k ft n) U = true.
Proof.
  revert M; induction rho as [|v rho IH]; intros M fs ft n HM; simpl in HM.
  - rewrite Nat.add_0_r in HM; exists M; auto.
  - rewrite Nat.add_succ_r in HM.
    assert (Harg : scoped Stage (depth4 fs 0 0 0) (stage (ordinal_stage v)) = true) by reflexivity.
    destruct (native_sub_cutoff_total Stage (stage (ordinal_stage v)) k M (ex_intro _ _ eq_refl)
      (scoped_structural _ _ _ HM)) as [M' [EM Hw]].
    pose proof (sub_stage_at_scoped _ _ _ _ _ _ _ _ Harg HM (Nat.le_add_r _ _) EM) as HM'.
    destruct (IH M' fs ft n HM') as [U [EU HU]].
    exists U; split; [cbn [stage_images map instantiate_local]; rewrite EM; exact EU|exact HU].
Qed.
Theorem instantiate_open_term_scoped_at rho k M m :
  Forall OpenTerm rho ->
  scoped Term (depth4 0 m 1 (k+length rho)) M = true ->
  exists U, instantiate_local Term k rho M = Some U /\
    scoped Term (depth4 0 m 1 k) U = true.
Proof.
  intro Hr; revert M; induction Hr as [|p ps Hp Hps IH]; intros M HM; simpl in HM.
  - rewrite Nat.add_0_r in HM; exists M; auto.
  - rewrite Nat.add_succ_r in HM.
    destruct (native_sub_cutoff_total Term p k M (scoped_structural _ _ _ Hp)
      (scoped_structural _ _ _ HM)) as [M' [EM Hw]].
    pose proof (sub_open_term_at_scoped _ _ _ _ _ _ Hp HM (Nat.le_add_r _ _) EM) as HM'.
    destruct (IH M' HM') as [U [EU HU]].
    exists U; split; [cbn [instantiate_local]; rewrite EM; exact EU|exact HU].
Qed.
Theorem open_close_at_scoped sv tv ks kt M :
  Forall OpenTerm tv ->
  scoped Term (depth4 0 (ks+length sv) 1 (kt+length tv)) M=true ->
  exists U, close_at sv tv ks kt M=Some U /\ scoped Term (depth4 0 ks 1 kt) U=true.
Proof.
  intros HT HM.
  destruct (instantiate_stage_scoped_at sv ks M 0 1 (kt+length tv) HM) as [M' [EM Hsc]].
  destruct (instantiate_open_term_scoped_at tv kt M' ks HT Hsc) as [U [EU HU]].
  exists U; split; [unfold close_at; rewrite EM; exact EU|exact HU].
Qed.

Lemma sub_term_var0_structural p : structuralb p=true ->
  sub Term p 0 (var (BVar 0)) = Some p.
Proof.
  intros Hp. unfold sub,sub_at,sub_at_raw; cbn [axis_eqb].
  change (checked (splice (TermCoord (BVar 0)) (lift Stage 0 0 (lift Term 0 0 p))) = Some p).
  rewrite !native_lift_zero.
  assert (E : splice (TermCoord (BVar 0)) p = Some p) by (destruct p; reflexivity).
  rewrite E. unfold checked; cbn [bind_opt]. rewrite Hp; reflexivity.
Qed.
Lemma instantiate_term_var_local rho i p :
  Forall (LocalImage Term) rho -> nth_error rho i = Some p ->
  instantiate_local Term 0 rho (var (BVar i)) = Some p.
Proof.
  intro Hr; revert i p; induction Hr as [|q ps Hq Hps IH]; intros [|i] p E; simpl in E; try discriminate.
  - inversion E; subst q; cbn [instantiate_local].
    rewrite sub_term_var0_structural by exact (local_image_image Term p Hq).
    apply (instantiate_local_identity_at Term Term); exact Hq.
  - cbn [instantiate_local].
    assert (H : sub Term q 0 (var (BVar (S i))) = Some (var (BVar i))).
    { unfold sub,sub_at,sub_at_raw,checked,bind_opt,var; cbn [edit Algebraic.tape_para sub_leaf local_index selected_depth set_local_index]; simpl; now rewrite Nat.sub_0_r. }
    rewrite H. now apply IH.
Qed.
Lemma close_locals_var_local sv tv i p :
  Forall (LocalImage Term) tv -> nth_error tv i = Some p ->
  close_locals sv tv (var (BVar i))=Some p.
Proof.
  intros HT E. unfold close_locals.
  assert (H : instantiate_local Stage 0 (stage_images sv) (var (BVar i))=Some (var (BVar i))).
  { eapply (instantiate_absent_scope Stage Term _ _ _ 0 0 0 (S i)); [change ((i <? S i)=true); apply Nat.ltb_lt; lia|lia]. }
  rewrite H; apply instantiate_term_var_local; auto.
Qed.

From VTape Require Import Canonicity.
From VTape Require Internal.TapeConfluence.

Lemma sub_local_step_at a p k M N U V :
  LocalImage a p -> Step M N ->
  sub a p k M=Some U -> sub a p k N=Some V -> Step U V.
Proof.
  intros HP HS HU HV.
  assert (Hpp : Step p p) by (apply (scoped_reflexive_native p a (depth4 1 0 1 0)); [intros []; apply Nat.le_refl|exact HP]).
  apply native_step_equiv in HS,Hpp. apply native_step_equiv.
  rewrite sub_reference in HU,HV.
  apply ReductionBridge.sub_erase in HU as [_ HU].
  apply ReductionBridge.sub_erase in HV as [_ HV].
  rewrite HU,HV. destruct a; cbn [axis_num].
  - eapply TapeConfluence.pstep_sub_2; [exact (local_image_stage_ref p HP)|exact Hpp|exact HS].
  - assert (Hr : raw_wf p) by (exists 0,0; exact HP).
    apply ReductionBridge.raw_wf_equiv in Hr; eapply TapeConfluence.pstep_sub_4; eauto.
Qed.
Lemma sub_local_steps_at a p k M N :
  LocalImage a p -> raw_wf M -> Steps M N ->
  forall U V, sub a p k M=Some U -> sub a p k N=Some V -> Steps U V.
Proof.
  intros HP HM HS. induction HS; intros U V HU HV.
  - rewrite HU in HV; inversion HV; constructor.
  - assert (Hraw : raw_wf u) by (eapply native_step_preserves_raw; eauto).
    destruct (native_sub_cutoff_total a p k u (local_image_image a p HP) (raw_wf_structural _ Hraw)) as [W [HW _]].
    eapply steps_next; [eapply sub_local_step_at; eauto|eapply IHHS; eauto].
Qed.
Lemma sub_local_conv_at a p k M N U V :
  LocalImage a p -> Conv M N ->
  sub a p k M=Some U -> sub a p k N=Some V -> Conv U V.
Proof.
  intros HP [HM [HN [W [HW [HMW HNW]]]]] HU HV.
  destruct (native_sub_cutoff_total a p k W (local_image_image a p HP) (raw_wf_structural _ HW)) as [Z [HZ _]].
  split; [exact (sub_local_preserves_raw a p k M U HP HM HU)|split; [exact (sub_local_preserves_raw a p k N V HP HN HV)|]].
  exists Z; split; [exact (sub_local_preserves_raw a p k W Z HP HW HZ)|].
  split; [exact (sub_local_steps_at a p k M W HP HM HMW U Z HU HZ)|exact (sub_local_steps_at a p k N W HP HN HNW V Z HV HZ)].
Qed.
Lemma instantiate_local_conv_at a rho k :
  Forall (LocalImage a) rho -> forall M N U V, Conv M N ->
    instantiate_local a k rho M=Some U -> instantiate_local a k rho N=Some V -> Conv U V.
Proof.
  induction 1 as [|p ps Hp Hps IH]; intros M N U V HC HU HV; cbn [instantiate_local] in HU,HV.
  - inversion HU; inversion HV; subst; exact HC.
  - destruct (sub a p k M) as [M'|] eqn:EM;
      destruct (sub a p k N) as [N'|] eqn:EN; cbn [bind_opt] in HU,HV; try discriminate.
    apply (IH M' N' U V); auto.
    exact (sub_local_conv_at a p k M N M' N' Hp HC EM EN).
Qed.
Theorem close_at_conv_local sv tv ks kt M N U V :
  Forall (LocalImage Term) tv -> Conv M N ->
  close_at sv tv ks kt M=Some U -> close_at sv tv ks kt N=Some V -> Conv U V.
Proof.
  intros HT HC HU HV. unfold close_at in HU,HV.
  destruct (instantiate_local Stage ks (stage_images sv) M) as [M'|] eqn:EM;
    destruct (instantiate_local Stage ks (stage_images sv) N) as [N'|] eqn:EN;
    cbn [bind_opt] in HU,HV; try discriminate.
  pose proof (instantiate_local_conv_at Stage (stage_images sv) ks (stage_images_local_images sv) M N M' N' HC EM EN) as H.
  exact (instantiate_local_conv_at Term tv kt HT M' N' U V H HU HV).
Qed.
Corollary close_locals_conv_local sv tv M N U V :
  Forall (LocalImage Term) tv -> Conv M N ->
  close_locals sv tv M=Some U -> close_locals sv tv N=Some V -> Conv U V.
Proof. exact (close_at_conv_local sv tv 0 0 M N U V). Qed.
