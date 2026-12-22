(** Closure commutes with tape constructors. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeOrdinalTower
  NativeReducibility NativeCanonicityScope NativeCanonicityProgress NativeCanonicityShapes
  Internal.OperationTransport Internal.ReductionTransport Internal.TapeEncoding Internal.EncodingEquivalence.
From VTape Require Internal.TapeScope Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma ref_sub_term_other_depth p t :
  O.H_scoped 0 0 0 0 0 p = 0 ->
  forall x y k, O.sub_at 4 p x k t = O.sub_at 4 p y k t.
Proof.
  intro Hp.
  induction t as [hd|c M IHargs IHM] using TapeScope.tm_tape_ind; intros x y k.
  - cbn [O.sub_at Nat.eqb]. destruct (Nat.eqb (O.co_axis hd) 4); [|reflexivity].
    destruct (Z.ltb (O.co_index hd) (Z.of_nat k)); [reflexivity|].
    destruct (Z.eqb (O.co_index hd) (Z.of_nat k)); [|reflexivity].
    assert (HL : O.H_scoped 0 0 0 0 k (O.lift 4 k 0 p) = 0).
    { apply (TapeScope.H_scoped_lift_4 p 0 0 0 0 0 k 0 Hp). }
    rewrite (TapeScope.lift_2_scoped_id _ 0 0 0 0 k x 0 HL (Nat.le_refl 0)).
    rewrite (TapeScope.lift_2_scoped_id _ 0 0 0 0 k y 0 HL (Nat.le_refl 0)). reflexivity.
  - rewrite !TapeScope.sub_at_prepend.
    assert (E : map (O.sub_at 4 p x k) (O.c_args c) =
      map (O.sub_at 4 p y k) (O.c_args c)).
    { induction IHargs as [|u us Hu Hus IH]; simpl; [reflexivity|f_equal; auto]. }
    rewrite E. f_equal. destruct (Nat.eqb (O.cell_mask 4 c) 0); [reflexivity|apply IHM].
Qed.

Lemma native_sub_at_other_depth a p d2 d4 :
  NativeClosed a p ->
  forall t,
    sub_at a p d2 d4 t =
    sub a p (match a with Stage => d2 | Term => d4 end) t.
Proof.
  intros Hp t. unfold sub. rewrite !sub_at_reference.
  unfold ReductionBridge.sub_at.
  destruct a.
  - cbn [axis_eqb axis_num ReductionBridge.axis_num]. rewrite (TapeScope.sub_at_2_d4_irrel _ _ d2 d4 0). reflexivity.
  - cbn [axis_eqb axis_num ReductionBridge.axis_num].
    assert (H : O.H_scoped 0 0 0 0 0 (erase p) = 0)
      by exact (proj1 (native_scoped_equiv p Term (depth4 0 0 0 0)) Hp).
    rewrite (ref_sub_term_other_depth (erase p) (erase t) H d2 0 d4). reflexivity.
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
  unfold checked, bind_opt; destruct t; [|discriminate].
  destruct (structuralb t) eqn:E; [|discriminate]; intro H; inversion H; subst; auto.
Qed.
Lemma sub_raw_some a p k t u : sub a p k t = Some u ->
  edit (advance_sub a) (sub_leaf a p) (sub_depths a k) t = Some u /\ structuralb u = true.
Proof. intro H; apply (checked_some _ _ H). Qed.

Lemma map_opt_sub_raw a p k xs ys : map_opt (sub a p k) xs = Some ys ->
  map_opt (edit (advance_sub a) (sub_leaf a p) (sub_depths a k)) xs = Some ys /\
  length ys = length xs /\ forallb structuralb ys = true.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys H.
  - inversion H; auto.
  - cbn [map_opt bind_opt] in H.
    destruct (sub a p k x) as [y|] eqn:E; [|discriminate].
    destruct (map_opt (sub a p k) xs) as [l|] eqn:F; [|discriminate].
    inversion H; subst ys.
    destruct (sub_raw_some _ _ _ _ _ E) as [Er Ewf].
    destruct (IH l eq_refl) as [Fr [Fl Fwf]].
    cbn [map_opt bind_opt]. rewrite Er,Fr; simpl; rewrite Ewf,Fwf; auto.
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
  intros Hp Harity HM Ha Hm.
  destruct (map_opt_sub_raw _ _ _ _ _ Ha) as [Har [Hl Hys]].
  change (checked (edit (advance_sub a) (sub_leaf a p) (sub_depths a k) (c |>> M)) =
    Some (with_args ys c |>> N)).
  rewrite edit_prepend, Har. cbn [bind_opt].
  destruct (keep (shape_action (shape c)) (Local a)) eqn:E.
  - assert (Hadv : exists st, advance_sub a (shape c) (sub_depths a k) = Some st).
    { unfold advance_sub; rewrite E; eauto. }
    destruct Hadv as [[d2 d4] Hadv]. rewrite Hadv.
    pose proof (advance_sub_selected _ _ _ _ Hadv) as Hk.
    assert (Hsub : sub_at a p d2 d4 M = Some N).
    { rewrite native_sub_at_other_depth by exact Hp.
      change (selected_depth a (d2,d4) = k + increment (shape_action (shape c)) (Local a)) in Hk.
      destruct a; simpl in Hk; now rewrite Hk. }
    destruct (checked_some _ _ Hsub) as [Hmr Hnr].
    change (checked (option_map (prepend (with_args ys c)) (edit (advance_sub a) (sub_leaf a p) (d2,d4) M)) = Some (with_args ys c |>> N)).
    change (edit (advance_sub a) (sub_leaf a p) (d2,d4) M = Some N) in Hmr.
    rewrite Hmr. unfold checked; cbn [option_map bind_opt]. rewrite structuralb_prepend.
    cbn [with_args shape args]. rewrite Hl,Harity,Hys,Hnr. reflexivity.
  - assert (Hadv : advance_sub a (shape c) (sub_depths a k) = None)
      by (unfold advance_sub; now rewrite E).
    rewrite Hadv. inversion Hm; subst N.
    unfold checked; cbn [bind_opt]. rewrite structuralb_prepend.
    cbn [with_args shape args]. now rewrite Hl,Harity,Hys,(HM eq_refl).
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
  revert ys; induction xs as [|x xs IH]; intros ys H Hs.
  - inversion H; reflexivity.
  - cbn [map_opt bind_opt] in H.
    destruct (edit (advance_sub a) (sub_leaf a p) (sub_depths a k) x) as [y|] eqn:E; [|discriminate].
    destruct (map_opt (edit (advance_sub a) (sub_leaf a p) (sub_depths a k)) xs) as [l|] eqn:F; [|discriminate].
    inversion H; subst. cbn [forallb] in Hs; apply andb_true_iff in Hs as [Hy Hl].
    cbn [map_opt bind_opt]. assert (G : sub a p k x = Some y).
    { change (checked (edit (advance_sub a) (sub_leaf a p) (sub_depths a k) x) = Some y).
      rewrite E; unfold checked; cbn [bind_opt]; now rewrite Hy. }
    rewrite G. cbn [bind_opt]. rewrite (IH l eq_refl Hl); reflexivity.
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
    rewrite native_sub_at_other_depth in Hsub by exact HP.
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
