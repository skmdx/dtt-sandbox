From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeComprehension NativeCanonicityShapes NativeCanonicity NativeLocalInstantiation NativeReducibility NativeStrictReduction.
From VTape Require Import NativeRawAssignmentFusion NativeParallelDevelopment.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition LocalImage (a : Axis) (p : tm) := scoped a (depth4 1 0 1 0) p = true.

Lemma local_image_image a p : LocalImage a p -> Image a p.
Proof.
 destruct a; intros H.
 - destruct p as [cs [[|] s|v]]; destruct cs; try discriminate. now exists s.
 - eapply scoped_structural; exact H.
Qed.
Lemma native_sub_at_other_depth_local a p d2 d4 :
 LocalImage a p -> forall t,
 sub_at a p d2 d4 t = sub a p (match a with Stage => d2 | Term => d4 end) t.
Proof.
 intros Hp t.
 exact (native_sub_at_other_depth_generic a p 1 1 0 d2 d4 t Hp).
Qed.

Lemma sub_prepend_local_general a p k c M ys N :
 LocalImage a p ->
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
 exact (locally_stage_closed_single_depth a p 1 1 0 HP).
Qed.
Lemma sub_prepend_local a p k c M ys N :
 LocalImage a p -> structuralb (c |>> M) = true ->
 map_opt (sub a p k) (args c) = Some ys ->
 (if keep (shape_action (shape c)) (Local a)
   then sub a p (k + increment (shape_action (shape c)) (Local a)) M
   else Some M) = Some N ->
 sub a p k (c |>> M) = Some (with_args ys c |>> N).
Proof.
 intros HP Hs Ha Hm; rewrite structuralb_prepend in Hs.
 apply andb_true_iff in Hs as [Hs HM]; apply andb_true_iff in Hs as [Harity _].
 eapply sub_prepend_local_general; eauto.
Qed.

Lemma native_local_beta_square a b p q M k :
 LocalImage a p -> Image b q -> structuralb M = true ->
 bind_opt (sub b q 0 M) (sub a p k) =
 bind_opt (sub a p k q) (fun Q => bind_opt (sub a p (k+bump a b) M) (sub b Q 0)).
Proof.
 intros HP HQ HM.
 eapply native_raw_single_substitution_beta.
 - exact (locally_stage_closed_single_depth a p 1 1 0 HP).
 - exact (local_image_image a p HP).
 - exact HQ.
 - exact HM.
Qed.

Lemma sub_absent_scope a b p k t fs ls ft lt :
 scoped b (depth4 fs ls ft lt) t = true ->
 (match a with Stage => ls | Term => lt end) <= k ->
 sub a p k t = Some t.
Proof. intros H Hk; eapply native_sub_scoped_identity; [exact H|destruct a; exact Hk]. Qed.

From VTape Require Import NativeStrongNormalization.

Lemma scoped_image a x p : scoped a x p = true -> Image a p.
Proof.
 destruct a; intros H.
 - destruct p as [cs [[|] s|v]]; destruct cs; try discriminate. now exists s.
 - eapply scoped_structural; exact H.
Qed.

Lemma local_sub_total a p k M : LocalImage a p -> structuralb M = true ->
 exists U, sub a p k M = Some U /\ structuralb U = true.
Proof. intros HP. apply native_sub_cutoff_total,local_image_image,HP. Qed.
Lemma local_map_sub_total a p k xs :
 LocalImage a p -> forallb structuralb xs = true ->
 exists ys, map_opt (sub a p k) xs = Some ys.
Proof.
 intros HP Hxs. destruct (map_opt_total_structural (sub a p k) xs) as [ys [Hys _]]; [|exact Hxs|eauto].
 apply Forall_forall. intros t Ht E. eapply local_sub_total; eauto.
Qed.
Lemma local_map_sub_app a p k xs ys :
 map_opt (sub a p k) (xs ++ ys) =
 bind_opt (map_opt (sub a p k) xs) (fun xs' => option_map (app xs') (map_opt (sub a p k) ys)).
Proof.
 induction xs; simpl; [destruct (map_opt (sub a p k) ys); reflexivity|].
 destruct (sub a p k a0); simpl; [|reflexivity].
 rewrite IHxs. destruct (map_opt (sub a p k) xs), (map_opt (sub a p k) ys); reflexivity.
Qed.
Lemma local_map_sub_single_ctx a p k pre post M pre' post' N :
 map_opt (sub a p k) pre = Some pre' -> map_opt (sub a p k) post = Some post' ->
 sub a p k M = Some N ->
 map_opt (sub a p k) (pre ++ M :: post) = Some (pre' ++ N :: post').
Proof. intros Hpre Hpost HM. rewrite local_map_sub_app, Hpre. cbn [map_opt bind_opt]. rewrite HM,Hpost. reflexivity. Qed.

Lemma sub_scope_absent a b p k t x :
 scoped b x t = true -> x (Local a) <= k -> sub a p k t = Some t.
Proof.
 intros H E. eapply (sub_absent_scope a b p k t (x (Free Stage)) (x (Local Stage)) (x (Free Term)) (x (Local Term))).
 - eapply scoped_mono_native; [|exact H]. intros [[]|[]]; simpl; lia.
 - destruct a; exact E.
Qed.
Lemma shape_block_local_zero sh a x :
 keep (shape_action sh) (Local a) = false ->
 run_action (shape_action sh) x (Local a) = 0.
Proof.
 destruct sh as [m|b r|b]; try discriminate. intros E.
 unfold run_action; rewrite E. reflexivity.
Qed.
Lemma increment_positive_local a b r :
 increment (shape_action (Positive b r)) (Local a) = bump a (binder_axis b).
Proof. destruct a,b; reflexivity. Qed.
Lemma keep_positive_local a b r : keep (shape_action (Positive b r)) (Local a) = true.
Proof. reflexivity. Qed.
Lemma increment_negative_local a b : increment (shape_action (Negative b)) (Local a) = 0.
Proof. reflexivity. Qed.
Lemma keep_negative_local a b : keep (shape_action (Negative b)) (Local a) = true.
Proof. reflexivity. Qed.

Lemma sub_local_application a p k b q M q' M' :
 LocalImage a p -> structuralb (cell_apply b q |>> M) = true ->
 sub a p k q = Some q' -> sub a p k M = Some M' ->
 sub a p k (cell_apply b q |>> M) = Some (cell_apply b q' |>> M').
Proof.
 intros HP Hstruct Hq HM.
 change (sub a p k (mkCell (Negative b) [q] |>> M) = Some (with_args [q'] (mkCell (Negative b) [q]) |>> M')).
 apply sub_prepend_local; [exact HP|exact Hstruct| |].
 - cbn [args map_opt bind_opt]. rewrite Hq; reflexivity.
 - cbn [shape]. rewrite keep_negative_local,increment_negative_local,Nat.add_0_r; exact HM.
Qed.
Lemma sub_local_positive a p k b r xs M xs' M' :
 LocalImage a p -> structuralb (mkCell (Positive b r) xs |>> M) = true ->
 map_opt (sub a p k) xs = Some xs' -> sub a p (k+bump a (binder_axis b)) M = Some M' ->
 sub a p k (mkCell (Positive b r) xs |>> M) = Some (mkCell (Positive b r) xs' |>> M').
Proof.
 intros HP Hstruct Hxs HM.
 change (sub a p k (mkCell (Positive b r) xs |>> M) =
   Some (with_args xs' (mkCell (Positive b r) xs) |>> M')).
 apply sub_prepend_local; [exact HP|exact Hstruct|exact Hxs|].
 cbn [shape]. rewrite keep_positive_local,increment_positive_local; exact HM.
Qed.

Theorem direct_contract_sub_local M N :
 DirectContract M N -> forall a p k b x U V,
 LocalImage a p -> scoped b x M = true ->
 sub a p k M = Some U -> sub a p k N = Some V ->
 DirectContract U V.
Proof.
 induction 1 as [mode M|bin xs q M N Hbeta|c M N Hstep IH|sh pre post m n M Hstep IH];
 intros a p k b x U V HP Hsc HU HV; destruct b; try solve [destruct M; discriminate].
 - pose proof (scoped_structural _ _ _ Hsc) as Hst.
   rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [_ HM].
   destruct (keep (shape_action (Seal mode)) (Local a)) eqn:Hkeep.
   + assert (F : sub a p k (cell_seal mode |>> M) = Some (cell_seal mode |>> V)).
     { change (sub a p k (cell_seal mode |>> M) = Some (with_args [] (cell_seal mode) |>> V)).
       apply sub_prepend_local; [exact HP|exact Hst|reflexivity|].
       cbn [shape cell_seal]; rewrite Hkeep. change (sub a p (k+0) M = Some V). now rewrite Nat.add_0_r. }
     rewrite F in HU; inversion HU; subst; apply dc_seal.
   + assert (E : sub a p k M = Some M).
     { eapply sub_scope_absent; [exact HM|].
       change (run_action (shape_action (Seal mode)) x (Local a) <= k).
       rewrite shape_block_local_zero by exact Hkeep; lia. }
     rewrite E in HV; inversion HV; subst V.
     assert (F : sub a p k (cell_seal mode |>> M) = Some (cell_seal mode |>> M)).
     { change (sub a p k (cell_seal mode |>> M) = Some (with_args [] (cell_seal mode) |>> M)).
       apply sub_prepend_local; [exact HP|exact Hst|reflexivity|].
       cbn [shape cell_seal]. rewrite Hkeep. reflexivity. }
     rewrite F in HU; inversion HU; subst; apply dc_seal.
 - pose proof (scoped_structural _ _ _ Hsc) as Hst.
   apply scoped_application_native in Hsc as [Hq Hfun].
   pose proof (scoped_structural _ _ _ Hfun) as Hfst.
   rewrite structuralb_prepend in Hfst.
   apply andb_true_iff in Hfst as [Hcell Hbst].
   apply andb_true_iff in Hcell as [Ha Hxs].
   cbn [args shape] in Hxs,Ha.
   assert (Hqim : Image (binder_axis bin) q) by (eapply scoped_image; exact Hq).
   destruct (local_sub_total a p k q HP (image_structural _ _ Hqim)) as [q' [Eq _]].
   destruct (local_map_sub_total a p k xs HP Hxs) as [xs' Exs].
   destruct (local_sub_total a p (k+bump a (binder_axis bin)) M HP Hbst) as [M' [EM _]].
   assert (Efun : sub a p k (mkCell (Positive bin Lambda) xs |>> M) =
                 Some (mkCell (Positive bin Lambda) xs' |>> M')).
   { apply sub_local_positive; auto. rewrite structuralb_prepend. cbn [args shape]. now rewrite Ha,Hxs,Hbst. }
   assert (Eapp : sub a p k (cell_apply (binder_axis bin) q |>> (mkCell (Positive bin Lambda) xs |>> M)) =
                  Some (cell_apply (binder_axis bin) q' |>> (mkCell (Positive bin Lambda) xs' |>> M'))).
   { eapply sub_local_application; eauto. }
   rewrite Eapp in HU; inversion HU; subst U.
   apply dc_beta.
   pose proof (native_local_beta_square a (binder_axis bin) p q M k HP Hqim Hbst) as E.
   rewrite Hbeta, Eq, EM in E; cbn [bind_opt] in E; now rewrite <- E.
 - pose proof (scoped_structural _ _ _ Hsc) as Hst.
   pose proof (contract1_preserves_structural _ _ (direct_sound _ _ (dc_tail c _ _ Hstep)) Hst) as Hst'.
   rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [_ HM].
   pose proof Hst as H. rewrite structuralb_prepend in H.
   apply andb_true_iff in H as [Hcell HMst]. apply andb_true_iff in Hcell as [_ Hxs].
   destruct (local_map_sub_total a p k (args c) HP Hxs) as [ys Eys].
   destruct (keep (shape_action (shape c)) (Local a)) eqn:Hkeep.
   + destruct (local_sub_total a p (k+increment (shape_action (shape c)) (Local a)) M HP HMst) as [M' [EM _]].
     assert (HNst : structuralb N = true) by (eapply contract1_preserves_structural; [apply direct_sound; exact Hstep|exact HMst]).
     destruct (local_sub_total a p (k+increment (shape_action (shape c)) (Local a)) N HP HNst) as [N' [EN _]].
     assert (E1 : sub a p k (c |>> M) = Some (with_args ys c |>> M')).
     { apply sub_prepend_local; auto. now rewrite Hkeep. }
     assert (E2 : sub a p k (c |>> N) = Some (with_args ys c |>> N')).
     { apply sub_prepend_local; auto. now rewrite Hkeep. }
     rewrite E1 in HU; inversion HU; subst U. rewrite E2 in HV; inversion HV; subst V.
     apply dc_tail. eapply IH; eauto.
   + assert (E1 : sub a p k (c |>> M) = Some (with_args ys c |>> M)).
     { apply sub_prepend_local; auto. now rewrite Hkeep. }
     assert (E2 : sub a p k (c |>> N) = Some (with_args ys c |>> N)).
     { apply sub_prepend_local; auto. now rewrite Hkeep. }
     rewrite E1 in HU; inversion HU; subst U. rewrite E2 in HV; inversion HV; subst V. apply dc_tail; exact Hstep.
 - pose proof (scoped_structural _ _ _ Hsc) as Hst.
   pose proof (contract1_preserves_structural _ _ (direct_sound _ _ (dc_arg sh pre post _ _ M Hstep)) Hst) as Hst'.
   rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [H _].
   apply andb_true_iff in H as [_ Hargs]. cbn [shape args] in Hargs.
   rewrite forallb_app in Hargs. apply andb_true_iff in Hargs as [Hpre Hrest].
   cbn [forallb] in Hrest. apply andb_true_iff in Hrest as [Hm Hpost].
   pose proof Hst as HH. rewrite structuralb_prepend in HH.
   apply andb_true_iff in HH as [Hcell HMst]; apply andb_true_iff in Hcell as [_ Hxs].
   cbn [args] in Hxs. rewrite forallb_app in Hxs. apply andb_true_iff in Hxs as [Hprest Hrest].
   cbn [forallb] in Hrest. apply andb_true_iff in Hrest as [Hmst Hpostst].
   destruct (local_map_sub_total a p k pre HP Hprest) as [pre' Epre].
   destruct (local_map_sub_total a p k post HP Hpostst) as [post' Epost].
   destruct (local_sub_total a p k m HP Hmst) as [m' [Em _]].
   assert (Hnst : structuralb n = true) by (eapply contract1_preserves_structural; [apply direct_sound; exact Hstep|exact Hmst]).
   destruct (local_sub_total a p k n HP Hnst) as [n' [En _]].
   assert (Eargs1 : map_opt (sub a p k) (pre++m::post) = Some (pre'++m'::post')) by (eapply local_map_sub_single_ctx; eauto).
   assert (Eargs2 : map_opt (sub a p k) (pre++n::post) = Some (pre'++n'::post')) by (eapply local_map_sub_single_ctx; eauto).
   assert (EM : exists M', (if keep (shape_action sh) (Local a)
                      then sub a p (k+increment (shape_action sh) (Local a)) M else Some M) = Some M').
   { destruct (keep (shape_action sh) (Local a)); [destruct (local_sub_total a p (k+increment (shape_action sh) (Local a)) M HP HMst) as [R [ER _]]; eauto|eauto]. }
   destruct EM as [M' EM].
   assert (E1 : sub a p k (mkCell sh (pre++m::post) |>> M) = Some (mkCell sh (pre'++m'::post') |>> M')).
   { change (sub a p k (mkCell sh (pre++m::post) |>> M) = Some (with_args (pre'++m'::post') (mkCell sh (pre++m::post)) |>> M')).
     apply sub_prepend_local; assumption. }
   assert (E2 : sub a p k (mkCell sh (pre++n::post) |>> M) = Some (mkCell sh (pre'++n'::post') |>> M')).
   { change (sub a p k (mkCell sh (pre++n::post) |>> M) = Some (with_args (pre'++n'::post') (mkCell sh (pre++n::post)) |>> M')).
     apply sub_prepend_local; assumption. }
   rewrite E1 in HU; inversion HU; subst U. rewrite E2 in HV; inversion HV; subst V.
   apply dc_arg. eapply IH; eauto.
Qed.

From VTape Require Import Canonicity.

Theorem direct_sn_sub_local_reflect a p k M U b x :
 LocalImage a p -> free_small x -> scoped b x M = true ->
 sub a p k M = Some U -> DirectSN U -> DirectSN M.
Proof.
 intros HP Hsmall Hscope E Hsn. revert M Hscope E.
 induction Hsn as [U Hsn IH]; intros M Hscope E.
 constructor; intros N Hdc.
 assert (Hstep : Step M N).
 { eapply contract1_sound; [exact (direct_sound _ _ Hdc)|exact Hsmall|exact Hscope]. }
 assert (HscopeN : scoped b x N = true) by (eapply native_step_preserves_scoped; eauto).
 destruct (local_sub_total a p k N HP (scoped_structural _ _ _ HscopeN)) as [V [EV _]].
 apply (IH V).
 - eapply direct_contract_sub_local; eauto.
 - exact HscopeN.
 - exact EV.
Qed.

Theorem sn_sub_local_reflect a p k M U b x :
 LocalImage a p -> free_small x -> scoped b x M = true ->
 sub a p k M = Some U -> CandidateSN U -> CandidateSN M.
Proof.
 intros HP Hsmall Hscope E Hsn. apply direct_sn_full; [eapply scoped_structural; exact Hscope|].
 eapply direct_sn_sub_local_reflect; eauto using full_sn_direct.
Qed.

Corollary sn_sub_local_reflect_raw a p k M U :
 LocalImage a p -> raw_wf M -> sub a p k M = Some U ->
 CandidateSN U -> CandidateSN M.
Proof.
 intros HP [ls [lt Hscope]] HE HS.
 apply (sn_sub_local_reflect a p k M U Term (depth4 1 ls 1 lt)); [exact HP|intros []; apply Nat.le_refl|exact Hscope|exact HE|exact HS].
Qed.
Lemma local_image_free_term x : LocalImage Term (var (FVar x)).
Proof. reflexivity. Qed.
Lemma local_image_literal_stage v : LocalImage Stage (stage (ordinal_stage v)).
Proof. reflexivity. Qed.
Lemma local_image_closed a p : NativeClosed a p -> LocalImage a p.
Proof. intro H; eapply scoped_mono_native; [|exact H]. intros [[]|[]]; simpl; lia. Qed.

From VTape Require Import NativeTypingScope.
Lemma sub_local_preserves_raw a p k M U :
 LocalImage a p -> raw_wf M -> sub a p k M = Some U -> raw_wf U.
Proof.
 intros HP HM E. eapply native_raw_sub_direct; [exists 0,0; exact HP|exact HM|exact E].
Qed.

Theorem sn_instantiate_local_reflect a rho k M U :
 Forall (LocalImage a) rho -> raw_wf M -> instantiate_local a k rho M = Some U ->
 CandidateSN U -> CandidateSN M.
Proof.
 intros Hr. revert M U; induction Hr as [|p ps HP Hps IH]; intros M U HM E Hsn; simpl in E.
 - inversion E; subst; exact Hsn.
 - destruct (sub a p k M) as [N|] eqn:EN; simpl in E; try discriminate.
   eapply sn_sub_local_reflect_raw; [exact HP|exact HM|exact EN|].
   eapply IH; [eapply sub_local_preserves_raw; eauto|exact E|exact Hsn].
Qed.

Lemma stage_images_local_images sv : Forall (LocalImage Stage) (stage_images sv).
Proof. induction sv; simpl; constructor; auto using local_image_literal_stage. Qed.
Lemma instantiate_local_preserves_raw_local a rho k M U :
 Forall (LocalImage a) rho -> raw_wf M -> instantiate_local a k rho M = Some U -> raw_wf U.
Proof.
 intro H; revert M U. induction H as [|p ps HP Hps IH]; intros M U HM E; simpl in E.
 - inversion E; subst; exact HM.
 - destruct (sub a p k M) as [N|] eqn:EN; simpl in E; try discriminate.
   eapply IH; [eapply sub_local_preserves_raw; eauto|exact E].
Qed.
Lemma sn_close_at_reflect sv tv ks kt M U :
 Forall (LocalImage Term) tv -> raw_wf M -> close_at sv tv ks kt M = Some U ->
 CandidateSN U -> CandidateSN M.
Proof.
 intros Htv HM E Hsn. unfold close_at in E.
 destruct (instantiate_local Stage ks (stage_images sv) M) as [N|] eqn:EN; simpl in E; try discriminate.
 eapply sn_instantiate_local_reflect; [apply stage_images_local_images|exact HM|exact EN|].
 eapply sn_instantiate_local_reflect; [exact Htv|eapply instantiate_local_preserves_raw_local; [apply stage_images_local_images|exact HM|exact EN]|exact E|exact Hsn].
Qed.
Lemma sn_close_locals_reflect sv tv M U :
 Forall (LocalImage Term) tv -> raw_wf M -> close_locals sv tv M = Some U ->
 CandidateSN U -> CandidateSN M.
Proof. exact (sn_close_at_reflect sv tv 0 0 M U). Qed.

