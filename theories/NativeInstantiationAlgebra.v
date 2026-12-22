(** Closing substitutions and the two local binder axes. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeCanonicityProgress
  NativeCanonicityShapes Internal.ReductionTransport Internal.OperationTransport
  Internal.EncodingEquivalence Internal.TapeEncoding NativeReducibility NativeClosureCongruence.
From VTape Require Internal.TapeScope Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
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
  intros H. apply (proj1 (native_scoped_equiv p b (depth4 0 0 0 0))) in H.
  assert (E : erase (lift a k c p) = erase p).
  { rewrite native_lift_erase. destruct a; cbn [axis_num].
    - exact (TapeScope.lift_2_scoped_id (erase p) (sort_num b) 0 0 0 0 k c H (Nat.le_0_l _)).
    - exact (TapeScope.lift_4_scoped_id (erase p) (sort_num b) 0 0 0 0 k c H (Nat.le_0_l _)). }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.

Lemma stage_image_scope p : Image Stage p ->
  exists m, scoped Stage (depth4 1 m 0 0) p = true.
Proof.
  intros [s ->]; destruct s as [[n|[x|i]] off].
  - exists 0; reflexivity.
  - exists 0; reflexivity.
  - exists (S i). change ((i <? S i) = true). apply Nat.ltb_lt; lia.
Qed.
Lemma stage_image_legacy p : Image Stage p ->
  exists m, O.H_scoped 1 1 m 0 0 (erase p) = 0.
Proof.
  intros H. destruct (stage_image_scope p H) as [m E].
  exists m. exact (proj1 (native_scoped_equiv p Stage (depth4 1 m 0 0)) E).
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
      * unfold sub,sub_at,sub_at_raw,checked,stage in E; cbn [axis_eqb edit sub_leaf local_index selected_depth] in E; simpl in E.
        destruct (i <? k); [inversion E; eexists; reflexivity|].
        destruct (i =? k); [destruct z as [[n|v] off']|]; inversion E; eexists; reflexivity.
    + simpl in E. inversion E. eexists; reflexivity.
  - rewrite sub_reference in E. apply ReductionBridge.sub_erase in E; tauto.
Qed.


Lemma legacy_closed_beta_comm a b p q M k :
  NativeClosed a p -> Image b q -> structuralb M = true ->
  O.sub (axis_num a) (erase p) k (O.sub (axis_num b) (erase q) 0 (erase M)) =
  O.sub (axis_num b) (O.sub (axis_num a) (erase p) k (erase q)) 0
    (O.sub (axis_num a) (erase p) (k+bump a b) (erase M)).
Proof.
  intros HP HQ HM.
  pose proof (image_structural a p (closed_image a p HP)) as HPw.
  pose proof (image_structural b q HQ) as HQw.
  apply structural_equiv in HPw,HQw,HM.
  destruct a,b; cbn [axis_num bump axis_eqb bit] in *.
  - pose proof (proj1 (native_scoped_equiv p Stage (depth4 0 0 0 0)) HP) as Hps.
    destruct (stage_image_legacy q HQ) as [m Hqs].
    pose proof (TapeScope.sub_at_sub_zero_2_2 _ 0 0 _ 1 m _ k 0 Hps Hqs HM) as E.
    repeat rewrite TapeScope.sub_2_eq in E. replace (k+1) with (S k) by lia. repeat rewrite TapeScope.sub_2_eq. exact E.
  - pose proof (proj1 (native_scoped_equiv p Stage (depth4 0 0 0 0)) HP) as Hps.
    pose proof (TapeScope.sub_at_sub_zero_2_4 _ 0 0 _ _ k 0 Hps HQw HM) as E.
    repeat rewrite TapeScope.sub_2_eq in E. replace (k+0) with k by lia. repeat rewrite TapeScope.sub_2_eq. exact E.
  - pose proof (proj1 (native_scoped_equiv p Term (depth4 0 0 0 0)) HP) as Hps.
    destruct (stage_image_legacy q HQ) as [m Hqs].
    pose proof (TapeScope.sub_at_sub_zero_4_2 _ _ 1 m _ 0 k HPw Hqs HM) as E.
    rewrite (ref_sub_term_other_depth (erase p) (erase M) Hps 1 0 k) in E.
    repeat rewrite TapeScope.sub_4_eq in E. replace (k+0) with k by lia. repeat rewrite TapeScope.sub_4_eq. exact E.
  - pose proof (TapeScope.sub_at_sub_zero_4_4 _ _ _ 0 k HPw HQw HM) as E.
    repeat rewrite TapeScope.sub_4_eq in E. replace (k+1) with (S k) by lia. repeat rewrite TapeScope.sub_4_eq. exact E.
Qed.

Lemma native_closed_beta_square a b p q M k :
  NativeClosed a p -> Image b q -> structuralb M = true ->
  bind_opt (sub b q 0 M) (sub a p k) =
  bind_opt (sub a p k q) (fun Q =>
    bind_opt (sub a p (k+bump a b) M) (sub b Q 0)).
Proof.
  intros HP HQ HM.
  pose proof (closed_image a p HP) as HPi.
  destruct (native_sub_cutoff_total b q 0 M HQ HM) as [M1 [EM1 HM1]].
  destruct (native_sub_cutoff_total a p k M1 HPi HM1) as [U [EU HU]].
  destruct (native_sub_cutoff_total a p k q HPi (image_structural b q HQ)) as [Q [EQ HQw]].
  pose proof (native_sub_image a b p q k Q HPi HQ EQ) as HQi.
  destruct (native_sub_cutoff_total a p (k+bump a b) M HPi HM) as [M2 [EM2 HM2]].
  destruct (native_sub_cutoff_total b Q 0 M2 HQi HM2) as [V [EV HV]].
  rewrite EM1, EQ, EM2. cbn [bind_opt]. rewrite EU,EV.
  assert (E : erase U = erase V).
  { rewrite sub_reference in EM1,EU,EQ,EM2,EV.
    apply ReductionBridge.sub_erase in EM1,EU,EQ,EM2,EV.
    destruct EM1 as [_ EM1],EU as [_ EU], EQ as [_ EQ], EM2 as [_ EM2], EV as [_ EV].
    rewrite EU,EV,EM1,EQ,EM2.
    exact (legacy_closed_beta_comm a b p q M k HP HQ HM). }
  apply (f_equal read) in E; rewrite !read_erase in E; congruence.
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
Proof.
  intro H. rewrite sub_reference. apply ReductionBridge.sub_erase; split.
  - eapply scoped_structural; exact H.
  - apply (proj1 (native_scoped_equiv q b (depth4 0 0 0 0))) in H.
    symmetry. destruct a; cbn [ReductionBridge.axis_num].
    + rewrite TapeScope.sub_2_eq.
      exact (TapeScope.sub_at_2_scoped_id (erase p) (erase q) (sort_num b) 0 0 0 0 k 0 H (Nat.le_0_l _)).
    + rewrite TapeScope.sub_4_eq.
      exact (TapeScope.sub_at_4_scoped_id (erase p) (erase q) (sort_num b) 0 0 0 0 0 k H (Nat.le_0_l _)).
Qed.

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
Proof.
  intro HM. rewrite sub_reference. apply ReductionBridge.sub_erase; split; [exact HM|].
  rewrite native_lift_erase. symmetry.
  apply TapeScope.sub_lift_cancel.
  - destruct a; simpl; auto.
  - now apply structural_equiv.
Qed.

Lemma native_sub_stage_lift_term p k c M :
  Image Stage p -> structuralb M=true ->
  sub Stage p k (lift Term 1 c M) =
  option_map (lift Term 1 c) (sub Stage p k M).
Proof.
  intros Hp HM.
  destruct (native_sub_cutoff_total Stage p k M Hp HM) as [M' [EM HM']].
  destruct (native_sub_cutoff_total Stage p k (lift Term 1 c M) Hp (lift_structural_native M Term 1 c HM))
    as [N [EN HN]].
  rewrite EM,EN. simpl.
  assert (E : erase N = erase (lift Term 1 c M')).
  { rewrite sub_reference in EM,EN.
    apply ReductionBridge.sub_erase in EM,EN.
    destruct EM as [_ EM],EN as [_ EN].
    rewrite EN,!native_lift_erase,EM; cbn [axis_num ReductionBridge.axis_num].
    destruct (stage_image_legacy p Hp) as [m Hps].
    symmetry. rewrite !TapeScope.sub_2_eq.
    apply (TapeScope.lift_4_sub_at_2 _ 1 m _ Hps).
    now apply structural_equiv. }
  apply (f_equal read) in E; rewrite !read_erase in E; congruence.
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

