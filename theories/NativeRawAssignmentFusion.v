(** Local simultaneous assignments compose even on merely structural
    tapes: Term's local port has maximal grade, Stage images are atomic,
    and free ports are fixed. This supplies the raw beta algebra without
    relying on an external numerical representation. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary NativeComprehension NativeAssignmentFusion NativeGradeScopedAssignment NativeCanonicity NativeCanonicityShapes NativeMembership NativeParallelDevelopment.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition StructuralAssignment (rho:Assignment) :=
  forall a v, structuralb (image_as_tm a (rho a v))=true.
Definition LocalOnlyAssignment (rho:Assignment) :=
  forall a x, rho a (FVar x)=reference_element a (FVar x).

Lemma fusion_leaf_natural_live sigma p q h :
  (forall a v w, coord_ref h=Some (a,v) -> entrance q a v=Some w ->
    keep p (reference_grade a w)=true) ->
  boundary_leaf (assignment_boundary sigma) (compose_action q p) (fusion_shift_coord p q h) =
  option_map (fusion_shift p q) (boundary_leaf (assignment_boundary sigma) q h).
Proof.
 intro HK.
 destruct (coord_ref h) as [[a v]|] eqn:E.
 - pose proof (fusion_shift_ref_coord p q h a v E) as ER.
   unfold boundary_leaf. rewrite E,ER.
   destruct (entrance q a v) as [w|] eqn:Hw.
   + rewrite (fusion_entrance_kept _ _ _ _ _ Hw (HK _ _ _ eq_refl Hw)); cbn [assignment_boundary].
     symmetry; now apply fusion_shift_splice with (v:=v).
   + rewrite (fusion_entrance_absent _ _ _ _ Hw), (fusion_shift_coord_absent _ _ _ _ _ E Hw).
     cbn [option_map]. rewrite fusion_shift_leaf, (fusion_shift_coord_absent _ _ _ _ _ E Hw); reflexivity.
 - rewrite (fusion_shift_const _ _ _ E). unfold boundary_leaf; rewrite E.
   cbn [option_map]; rewrite fusion_shift_leaf,fusion_shift_const by exact E; reflexivity.
Qed.

Theorem fusion_shift_natural_all_kept M : forall sigma p q,
  (forall g, keep p g=true) ->
  fusion_edit sigma (compose_action q p) (fusion_shift p q M) =
  option_map (fusion_shift p q) (fusion_edit sigma q M).
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros sigma p q HK.
 - rewrite fusion_shift_leaf. exact (fusion_leaf_natural_live _ _ _ _ (fun a v w _ _ => HK _)).
 - rewrite fusion_shift_prepend,!fusion_edit_prepend. cbn [with_args shape args].
   assert (Eargs:map_opt (fusion_edit sigma (compose_action q p)) (map (fusion_shift p q) (args c)) =
       option_map (map (fusion_shift p q)) (map_opt (fusion_edit sigma q) (args c))).
   { induction Iargs as [|u us Hu Hus IHus]; [reflexivity|].
     cbn [map map_opt]; rewrite (Hu _ _ _ HK), IHus.
     now destruct (fusion_edit sigma q u), (map_opt (fusion_edit sigma q) us). }
   rewrite Eargs; destruct (map_opt (fusion_edit sigma q) (args c)) as [xs|]; cbn [option_map bind_opt]; [|reflexivity].
   set (q':=compose_action (shape_action (shape c)) q).
   rewrite (fusion_edit_path_eq sigma _ _ (compose_action q' p)) by apply fusion_assoc.
   rewrite (IH sigma p q' HK).
   destruct (fusion_edit sigma q' M); cbn [option_map]; [|reflexivity].
   rewrite fusion_shift_prepend; reflexivity.
Qed.

Lemma raw_ref_entrance_grade q a v w :
  entrance q a v=Some w -> reference_grade a v=reference_grade a w.
Proof.
  destruct v; unfold entrance.
  - destruct (keep q (Free a)); [inversion 1; reflexivity|discriminate].
  - destruct (keep q (Local a) && (increment q (Local a)<=?i)); [inversion 1; reflexivity|discriminate].
Qed.

Lemma grade_path_max_keep p :
  grade_path_ok p -> keep p (Local Term)=true -> forall g, keep p g=true.
Proof.
  intros [H _] E g; apply H with (b:=Local Term); [destruct g as [[]|[]]; reflexivity|exact E].
Qed.

Lemma fusion_shift_natural_local_image rho sigma p q a w :
  LocalOnlyAssignment rho -> grade_path_ok p -> keep p (reference_grade a w)=true ->
  fusion_edit sigma (compose_action q p) (fusion_shift p q (image_as_tm a (rho a w))) =
    option_map (fusion_shift p q) (fusion_edit sigma q (image_as_tm a (rho a w))).
Proof.
  intros HL HP HK; destruct w as [f|i].
  - rewrite HL. destruct a; cbn [image_as_tm reference_element stage var].
    all: unfold stage,var; rewrite fusion_shift_leaf; apply fusion_leaf_natural_live.
    all: intros a v w E H; cbn [coord_ref base] in E; inversion E; subst a v.
    all: rewrite <- (raw_ref_entrance_grade _ _ _ _ H); exact HK.
  - destruct a.
    + cbn [image_as_tm stage]. destruct (rho Stage (BVar i)) as [[k|v] off].
      * unfold stage; rewrite fusion_shift_leaf. apply fusion_leaf_natural_live. discriminate.
      * unfold stage; rewrite fusion_shift_leaf; apply fusion_leaf_natural_live.
        intros a v' w E H; cbn [coord_ref base] in E; inversion E; subst.
        destruct HP as [Hgrade _]. apply Hgrade with (b:=Local Stage); [|exact HK].
        rewrite <- (raw_ref_entrance_grade _ _ _ _ H); destruct v'; reflexivity.
    + apply fusion_shift_natural_all_kept. now apply grade_path_max_keep.
Qed.

Lemma fusion_leaf_structural rho p h :
  StructuralAssignment rho ->
  exists U, boundary_leaf (assignment_boundary rho) p h=Some U /\ structuralb U=true.
Proof.
 intros HS; unfold boundary_leaf.
 destruct (coord_ref h) as [[a v]|] eqn:E; [|eexists; split; reflexivity].
 destruct (entrance p a v) as [w|]; [|eexists; split; reflexivity].
 cbn [assignment_boundary]. destruct h as [u [[k|v'] off]|v']; cbn [coord_ref base] in E; inversion E; subst.
 - destruct u,(rho Stage w) as [[k|r] z]; eexists; split; reflexivity.
 - rewrite fusion_splice_term. eexists; split; [reflexivity|].
   unfold lift_image. apply lift_structural_native,lift_structural_native,HS.
Qed.

Lemma fusion_edit_structural rho p M :
  StructuralAssignment rho -> structuralb M=true ->
  exists N, fusion_edit rho p M=Some N /\ structuralb N=true.
Proof.
 intros HS HM. unfold fusion_edit.
 apply edit_total_structural; [|exact HM].
 intros q h; now apply fusion_leaf_structural.
Qed.

Theorem assignment_apply_structural rho M :
  StructuralAssignment rho -> structuralb M=true ->
  exists N, assignment_apply rho M=Some N /\ structuralb N=true.
Proof.
 intros HS HM. destruct (fusion_edit_structural rho identity_action M HS HM) as [N [EN HN]].
 exists N; split; auto. unfold assignment_apply,boundary_apply.
 rewrite <- fusion_edit_exact, EN; unfold checked,bind_opt; now rewrite HN.
Qed.

Lemma fusion_edit_stage_atom rho p s :
  exists t, fusion_edit rho p (stage s)=Some (stage t).
Proof.
  destruct s as [[k|v] off].
  - exists (mkStage (Ordinal k) off); reflexivity.
  - change (exists t, boundary_leaf (assignment_boundary rho) p
       (StageCoord Atom (mkStage (StageVar v) off))=Some (stage t)).
    unfold boundary_leaf; cbn [coord_ref base].
    destruct (entrance p Stage v) as [w|]; [|exists (mkStage (StageVar v) off); reflexivity].
    cbn [assignment_boundary].
    destruct (rho Stage w) as [[k|r] z]; eexists; reflexivity.
Qed.

Lemma structural_assignment_compose_image rho sigma a v :
  StructuralAssignment rho -> StructuralAssignment sigma ->
  assignment_apply sigma (image_as_tm a (rho a v))=
    Some (image_as_tm a (assignment_compose rho sigma a v)) /\
  structuralb (image_as_tm a (assignment_compose rho sigma a v))=true.
Proof.
 intros HR HS; destruct a.
 - cbn [image_as_tm]. destruct (fusion_edit_stage_atom sigma identity_action (rho Stage v)) as [t E].
   assert (ET : assignment_apply sigma (stage (rho Stage v))=Some (stage t)).
   { unfold assignment_apply,boundary_apply. rewrite <- fusion_edit_exact,E. reflexivity. }
   assert (EC : assignment_compose rho sigma Stage v=t) by
     (apply assignment_compose_image_exact; exact ET).
   rewrite EC; split; auto.
 - destruct (assignment_apply_structural sigma (rho Term v) HS (HR Term v)) as [t [ET HT]].
   assert (EC : assignment_compose rho sigma Term v=t) by
      (apply assignment_compose_image_exact; exact ET).
   rewrite EC; split; auto.
Qed.

Lemma structural_assignment_compose rho sigma :
  StructuralAssignment rho -> StructuralAssignment sigma ->
  StructuralAssignment (assignment_compose rho sigma).
Proof. intros HR HS a v; exact (proj2 (structural_assignment_compose_image _ _ _ _ HR HS)). Qed.

Lemma fusion_image_natural_local rho sigma p a w :
  grade_path_ok p -> LocalOnlyAssignment rho -> StructuralAssignment rho -> StructuralAssignment sigma ->
  keep p (reference_grade a w)=true ->
  fusion_edit sigma p (lift_image a (image_as_tm a (rho a w)) (path_depth p))=
  Some (lift_image a (image_as_tm a (assignment_compose rho sigma a w)) (path_depth p)).
Proof.
 intros HP HL HR HS Hkeep.
 pose proof (fusion_shift_natural_local_image rho sigma p identity_action a w HL HP Hkeep) as E.
 rewrite (fusion_edit_path_eq sigma _ _ p) in E by apply fusion_compose_identity.
 rewrite !fusion_shift_identity in E.
 destruct (structural_assignment_compose_image _ _ a w HR HS) as [EC _].
 apply assignment_apply_fusion_raw in EC. rewrite EC in E; cbn [option_map] in E.
 rewrite fusion_shift_identity in E; exact E.
Qed.

Lemma raw_entrance_kept p a v w :
  entrance p a v=Some w -> keep p (reference_grade a w)=true.
Proof.
 destruct v; unfold entrance.
 - destruct (keep p (Free a)) eqn:E; [inversion 1; exact E|discriminate].
 - destruct (keep p (Local a)) eqn:E; cbn [andb]; [|discriminate].
   destruct (increment p (Local a)<=?i); [inversion 1; exact E|discriminate].
Qed.

Lemma fusion_leaf_compose_local rho sigma p h :
 grade_path_ok p -> LocalOnlyAssignment rho -> StructuralAssignment rho -> StructuralAssignment sigma ->
 bind_opt (boundary_leaf (assignment_boundary rho) p h) (fusion_edit sigma p)=
 boundary_leaf (assignment_boundary (assignment_compose rho sigma)) p h.
Proof.
 intros HP HL HR HS.
 unfold boundary_leaf at 1 2.
 destruct (coord_ref h) as [[a v]|] eqn:E; [|cbn [bind_opt fusion_edit edit tape_para]; unfold boundary_leaf; now rewrite E].
 destruct (entrance p a v) as [w|] eqn:Hw; [|cbn [bind_opt fusion_edit edit tape_para]; unfold boundary_leaf; now rewrite E,Hw].
 pose proof (fusion_image_natural_local rho sigma p a w HP HL HR HS (raw_entrance_kept _ _ _ _ Hw)) as EN.
 cbn [assignment_boundary]. destruct a.
 - change (bind_opt (splice h (stage (lift_stage (increment p (Local Stage)) 0 (rho Stage w)))) (fusion_edit sigma p) =
    splice h (stage (lift_stage (increment p (Local Stage)) 0 (assignment_compose rho sigma Stage w)))).
   rewrite fusion_stage_offset_splice with (v:=v) by exact E.
   exact (f_equal (fun x=>bind_opt x (splice h)) EN).
 - destruct h as [use [[k|r] off]|r]; cbn [coord_ref base] in E; inversion E; subst.
   rewrite !fusion_splice_term; exact EN.
Qed.

Theorem fusion_edit_compose_local M : forall rho sigma p,
 grade_path_ok p -> LocalOnlyAssignment rho -> StructuralAssignment rho -> StructuralAssignment sigma ->
 bind_opt (fusion_edit rho p M) (fusion_edit sigma p)=fusion_edit (assignment_compose rho sigma) p M.
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros rho sigma p HP HL HR HS.
 - exact (fusion_leaf_compose_local _ _ _ _ HP HL HR HS).
 - rewrite !fusion_edit_prepend.
   assert (Eargs: bind_opt (map_opt (fusion_edit rho p) (args c)) (map_opt (fusion_edit sigma p)) =
     map_opt (fusion_edit (assignment_compose rho sigma) p) (args c)).
   { apply map_opt_composition,Forall_forall. rewrite Forall_forall in Iargs.
     intros u Hu; eapply Iargs; eauto. }
   rewrite <- Eargs.
   destruct (map_opt (fusion_edit rho p) (args c)) as [xs|]; cbn [bind_opt]; [|reflexivity].
   set (q:=compose_action (shape_action (shape c)) p).
   assert (HQ:grade_path_ok q) by (unfold q; apply grade_path_compose; auto using grade_shape_path).
   pose proof (IH rho sigma q HQ HL HR HS) as E.
   destruct (fusion_edit rho q M) as [N|] eqn:EN; cbn [option_map bind_opt] in *.
   + rewrite fusion_edit_prepend; cbn [with_args args shape]; fold q.
     rewrite <- E; cbn [bind_opt].
     destruct (map_opt (fusion_edit sigma p) xs); destruct c; reflexivity.
   + rewrite <- E; now destruct (map_opt (fusion_edit sigma p) xs).
Qed.

Theorem local_assignment_fusion rho sigma M :
 LocalOnlyAssignment rho -> StructuralAssignment rho -> StructuralAssignment sigma ->
 structuralb M=true ->
 bind_opt (assignment_apply rho M) (assignment_apply sigma)=assignment_apply (assignment_compose rho sigma) M.
Proof.
 intros HL HR HS HM.
 pose proof (fusion_edit_compose_local M rho sigma identity_action grade_identity_path HL HR HS) as E.
 destruct (assignment_apply_structural rho M HR HM) as [N [EN HN]].
 destruct (assignment_apply_structural sigma N HS HN) as [U [EU HU]].
 destruct (assignment_apply_structural (assignment_compose rho sigma) M
     (structural_assignment_compose _ _ HR HS) HM) as [V [EV HV]].
 rewrite EN; cbn [bind_opt]; rewrite EU,EV.
 apply assignment_apply_fusion_raw in EN,EU,EV.
 rewrite EN in E; cbn [bind_opt] in E. rewrite EU,EV in E; exact E.
Qed.

Print Assumptions local_assignment_fusion.

Lemma assignment_apply_image_total sigma b (q:AssignmentImage b) :
  StructuralAssignment sigma -> structuralb (image_as_tm b q)=true ->
  exists Q:AssignmentImage b,
    assignment_apply sigma (image_as_tm b q)=Some (image_as_tm b Q) /\
    structuralb (image_as_tm b Q)=true.
Proof.
  intros HS HQ. destruct b.
  - destruct (fusion_edit_stage_atom sigma identity_action q) as [t E].
    exists t; split; [|reflexivity].
    change (assignment_apply sigma (stage q)=Some (stage t)); unfold assignment_apply,boundary_apply. rewrite <- fusion_edit_exact,E; reflexivity.
  - exact (assignment_apply_structural sigma q HS HQ).
Qed.

Lemma cutoff_assignment_local a (p:AssignmentImage a) ds dt :
  LocalOnlyAssignment (cutoff_assignment a p ds dt).
Proof. intros b x; destruct a,b; reflexivity. Qed.
Lemma section_assignment_local a (p:AssignmentImage a) :
  LocalOnlyAssignment (assignment_extend a assignment_identity p).
Proof. intros b x; destruct a,b; reflexivity. Qed.

Theorem native_raw_substitution_beta a b (p:AssignmentImage a) (q:AssignmentImage b) M ds dt :
 structuralb (image_as_tm a p)=true ->
 structuralb (image_as_tm b q)=true ->
 structuralb M=true ->
 bind_opt (sub b (image_as_tm b q) 0 M)
   (sub_at a (image_as_tm a p) ds dt) =
 bind_opt (sub_at a (image_as_tm a p) ds dt (image_as_tm b q)) (fun Q =>
   bind_opt (sub_at a (image_as_tm a p)
     (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term)) M)
     (sub b Q 0)).
Proof.
 intros HP HQ HM.
 pose proof (cutoff_assignment_structural a p ds dt HP) as Hcut.
 destruct (assignment_apply_image_total (cutoff_assignment a p ds dt) b q Hcut HQ) as [Q [EQ HQ']].
 rewrite <- (cutoff_assignment_exact a p ds dt (image_as_tm b q)), EQ.
 cbn [bind_opt].
 rewrite <- (assignment_extend_identity_sub b q M).
 assert (E1: bind_opt (assignment_apply (assignment_extend b assignment_identity q) M)
      (sub_at a (image_as_tm a p) ds dt) =
    bind_opt (assignment_apply (assignment_extend b assignment_identity q) M)
      (assignment_apply (cutoff_assignment a p ds dt))).
 { destruct (assignment_apply (assignment_extend b assignment_identity q) M); [|reflexivity].
   cbn [bind_opt]. symmetry; apply cutoff_assignment_exact. }
 rewrite E1.
 rewrite <- (cutoff_assignment_exact a p (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term)) M).
 assert (E2: bind_opt (assignment_apply (cutoff_assignment a p
       (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term))) M)
       (sub b (image_as_tm b Q) 0) =
   bind_opt (assignment_apply (cutoff_assignment a p
       (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term))) M)
       (assignment_apply (assignment_extend b assignment_identity Q))).
 { destruct (assignment_apply (cutoff_assignment a p
       (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term))) M); [|reflexivity].
   cbn [bind_opt]. symmetry; apply assignment_extend_identity_sub. }
 rewrite E2.
 rewrite !local_assignment_fusion;
   auto using cutoff_assignment_local,section_assignment_local,cutoff_assignment_structural,section_assignment_structural.
 apply assignment_apply_pointwise.
 exact (cutoff_beta_composed_images a b p q Q ds dt HP HQ' EQ).
 all: unfold StructuralAssignment; auto using cutoff_assignment_structural, section_assignment_structural.
Qed.

Print Assumptions native_raw_substitution_beta.

Definition RawImage a (p:tm) :=
  match a with Stage => exists s, p=stage s | Term => structuralb p=true end.

Theorem native_raw_substitution_beta_tm a b p q M ds dt :
 RawImage a p -> RawImage b q -> structuralb M=true ->
 bind_opt (sub b q 0 M) (sub_at a p ds dt) =
 bind_opt (sub_at a p ds dt q) (fun Q =>
    bind_opt (sub_at a p (ds+bit(axis_eqb b Stage)) (dt+bit(axis_eqb b Term)) M)
      (sub b Q 0)).
Proof.
 intros HP HQ HM; destruct a,b; cbn [RawImage] in HP,HQ.
 - destruct HP as [s ->], HQ as [t ->].
   exact (native_raw_substitution_beta Stage Stage s t M ds dt eq_refl eq_refl HM).
 - destruct HP as [s ->].
   exact (native_raw_substitution_beta Stage Term s q M ds dt eq_refl HQ HM).
 - destruct HQ as [s ->].
   exact (native_raw_substitution_beta Term Stage p s M ds dt HP eq_refl HM).
 - exact (native_raw_substitution_beta Term Term p q M ds dt HP HQ HM).
Qed.

Theorem native_raw_single_substitution_beta a b p q M k :
 SingleDepthImage a p -> RawImage a p -> RawImage b q -> structuralb M=true ->
 bind_opt (sub b q 0 M) (sub a p k) =
 bind_opt (sub a p k q) (fun Q =>
   bind_opt (sub a p (k+bit(axis_eqb a b)) M) (sub b Q 0)).
Proof.
 intros HD HP HQ HM. destruct a,b.
 - pose proof (native_raw_substitution_beta_tm Stage Stage p q M k 0 HP HQ HM) as E.
   cbn [axis_eqb bit] in E |- *; rewrite Nat.add_0_r in E.
   exact E.
 - pose proof (native_raw_substitution_beta_tm Stage Term p q M k 0 HP HQ HM) as E.
   cbn [axis_eqb bit] in E |- *; rewrite Nat.add_0_r in E.
   assert (H : sub_at Stage p k (0+1) M=sub Stage p k M) by exact (HD (k,1) M).
   rewrite H in E; rewrite Nat.add_0_r. exact E.
 - pose proof (native_raw_substitution_beta_tm Term Stage p q M 0 k HP HQ HM) as E.
   cbn [axis_eqb bit] in E |- *; rewrite Nat.add_0_r in E.
   assert (H : sub_at Term p (0+1) k M=sub Term p k M) by exact (HD (1,k) M).
   rewrite H in E; rewrite Nat.add_0_r; exact E.
 - pose proof (native_raw_substitution_beta_tm Term Term p q M 0 k HP HQ HM) as E.
   cbn [axis_eqb bit] in E |- *; exact E.
Qed.

Print Assumptions native_raw_substitution_beta_tm.
Print Assumptions native_raw_single_substitution_beta.
