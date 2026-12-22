(** Under-binder extension of a seal-compatible typed assignment.

    The only nonlocal equation needed is target-lift naturality on reindexed
    declaration types. Stage declarations satisfy it directly; the term
    equation is separated so that a scope-safe fusion theorem can discharge
    it without a circular appeal to arbitrary typing preservation. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeTypedAssignment NativeComprehension NativeStageValuation NativeTermWeakening NativeTypingScope NativeMembershipTransport NativeBoundary NativeGradeScopedAssignment NativeAssignmentFusion NativeCanonicityShapes.
Import ListNotations Algebraic.

Definition lift_assignment_element a b : ElementAt b -> ElementAt b :=
 match b return ElementAt b -> ElementAt b with
 | Stage => match a with Stage=>lift_stage 1 0 | Term=>fun p=>p end
 | Term => lift a 1 0
 end.

Definition assignment_lift_target a (rho:Assignment) : Assignment :=
 fun b v => lift_assignment_element a b (rho b v).
Definition assignment_under a (rho:Assignment) : Assignment :=
 assignment_extend a (assignment_lift_target a rho) (reference_element a (BVar 0)).

Lemma assignment_under_forget a rho :
 assignment_eq (assignment_forget a (assignment_under a rho)) (assignment_lift_target a rho).
Proof. apply assignment_forget_extend. Qed.

Lemma assignment_under_newest a rho :
 assignment_newest a (assignment_under a rho)=reference_element a (BVar 0).
Proof. apply assignment_newest_extend. Qed.

Lemma member_lift_target D a (d:DomainAt a) r b (e:DomainAt b) (p:ElementAt b) :
 Formation D a d r -> Member D b e p ->
 Member (push_local (pack_domain a d) D) b (domain_rebase a b e) (lift_assignment_element a b p).
Proof.
 intros HF HM. pose proof (formation_context_wf _ _ _ _ HF) as HW.
 apply formation_check in HF.
 destruct a,b; cbn [pack_domain domain_rebase lift_assignment_element] in *.
 - destruct HM as [_ HI]. split.
   + eapply ctx_local; eauto.
   + eapply stage_in_stageweak; [apply stageweak_here|exact HI].
 - eapply native_stage_weakening_here; eauto.
 - destruct HM as [_ HI]. split; [eapply ctx_local; eauto|exact HI].
 - eapply native_term_weakening_here; eauto.
Qed.

Lemma assignment_stage_map_lift_target a rho s :
 assignment_stage_map (assignment_lift_target a rho) s =
 lift_assignment_element a Stage (assignment_stage_map rho s).
Proof.
 destruct a; destruct s as [[n|v] off]; reflexivity.
Qed.

Theorem assignment_stage_domain_lift_target a rho d :
 assignment_domain (assignment_lift_target a rho) Stage d =
 option_map (domain_rebase a Stage) (assignment_domain rho Stage d).
Proof.
 cbn [assignment_domain]. rewrite !assignment_stage_decl_map_exact.
 destruct a; destruct d as [l u ls]; unfold map_stage_decl; cbn [domain_rebase lift_decl upper lowers limiting option_map].
 - rewrite assignment_stage_map_lift_target. unfold lift_decl; cbn [upper lowers limiting lift_assignment_element].
   rewrite map_map.
   assert (E:map (assignment_stage_map (assignment_lift_target Stage rho)) ls =
     map (fun x => lift_stage 1 0 (assignment_stage_map rho x)) ls).
   { apply map_ext; intro x; apply assignment_stage_map_lift_target. }
   now rewrite E.
 - rewrite assignment_stage_map_lift_target. cbn [lift_assignment_element].
   assert (E:map (assignment_stage_map (assignment_lift_target Term rho)) ls =
     map (assignment_stage_map rho) ls).
   { apply map_ext; intro x; apply assignment_stage_map_lift_target. }
   now rewrite E.
Qed.

(** The term-only post-lift equation is the precise remaining algebraic
    obligation; it is required only for successful source declarations. *)
Definition AssignmentTargetLiftLaw C a rho : Prop :=
 forall v A E, declared_lookup C Term v=Some A ->
 assignment_apply rho A=Some E ->
 assignment_apply (assignment_lift_target a rho) A=Some (lift a 1 0 E).

Lemma assignment_domain_lift_target C a rho b v (d e:DomainAt b) :
 AssignmentTargetLiftLaw C a rho ->
 declared_lookup C b v=Some d ->
 assignment_domain rho b d=Some e ->
 assignment_domain (assignment_lift_target a rho) b d=Some (domain_rebase a b e).
Proof.
 intros H HL HE. destruct b.
 - now rewrite assignment_stage_domain_lift_target,HE.
 - exact (H _ _ _ HL HE).
Qed.

Theorem typed_assignment_lift_target C D rho a (d:DomainAt a) r :
 TypedAssignment C D rho -> Formation D a d r -> AssignmentTargetLiftLaw C a rho ->
 TypedAssignment C (push_local (pack_domain a d) D) (assignment_lift_target a rho).
Proof.
 intros [HC [HD HA]] HF HL; split; [exact HC|split].
 - eapply ctx_local; [exact HD|exact (proj1 (formation_check D a d r) HF)].
 - intros b v t E. destruct (HA _ _ _ E) as [e [He HM]].
   exists (domain_rebase a b e); split.
   + exact (assignment_domain_lift_target C a rho b v t e HL E He).
   + eapply member_lift_target; eauto.
Qed.

Theorem typed_assignment_under C D rho a (d e:DomainAt a) r s :
 TypedAssignment C D rho -> Formation C a d r -> Formation D a e s ->
 assignment_domain rho a d=Some e -> AssignmentTargetLiftLaw C a rho ->
 (forall A E, A = d -> E = e -> assignment_domain (assignment_lift_target a rho) a A=Some (domain_rebase a a E)) ->
 TypedAssignment (push_local (pack_domain a d) C) (push_local (pack_domain a e) D) (assignment_under a rho).
Proof.
 intros HA HF HG HE HL HB.
 assert (HC:DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d)).
 { split; [exact I|split; [now exists r|reflexivity]]. }
 assert (HD:DeclarationExtension D LocalDeclaration a e (extend_declaration D LocalDeclaration a e)).
 { split; [exact I|split; [now exists s|reflexivity]]. }
 unfold assignment_under.
 change (TypedAssignment (extend_declaration C LocalDeclaration a d) (extend_declaration D LocalDeclaration a e)
  (assignment_extend a (assignment_lift_target a rho) (reference_element a (BVar 0)))).
 eapply typed_assignment_extend; [exact HC| |apply HB; reflexivity|].
 - eapply typed_assignment_lift_target; eauto.
 - rewrite domain_rebase_same. exact (declaration_extension_member _ _ _ _ _ HD).
Qed.

(** Absent local grades make both target images and source-domain rebase
    identities. These are semantic facts about a declaration's member,
    not assumptions on arbitrary syntax. *)
Lemma stage_wf_no_local_lift D p :
 cdepth D (Local Stage)=0 -> StageWf D p -> lift_stage 1 0 p=p.
Proof.
 intros Hz [Hs Hf]; destruct p as [[n|[x|i]] off]; try reflexivity.
 change ((i <? depth_stage D)=true) in Hs.
 change (depth_stage D=0) in Hz; rewrite Hz in Hs; destruct i; discriminate.
Qed.

Lemma member_local_absent D a b (e:DomainAt b) (p:ElementAt b) :
 cdepth D (Local a)=0 -> Member D b e p ->
 domain_rebase a b e=e /\ lift_assignment_element a b p=p.
Proof.
 intros Hz HM. destruct a,b; cbn [domain_rebase lift_assignment_element] in *.
 - destruct HM as [_ [Hp [[Hu Hl] HV]]]. split; [|now apply stage_wf_no_local_lift with (D:=D)].
   destruct e as [l u ls]; unfold lift_decl; cbn [upper lowers limiting] in *.
   rewrite (stage_wf_no_local_lift D u Hz Hu).
   assert (E:map (lift_stage 1 0) ls=ls).
   { clear HV; induction Hl; simpl; [reflexivity|now rewrite (stage_wf_no_local_lift D _ Hz H),IHHl]. }
   now rewrite E.
 - destruct (native_typing_scope _ _ _ HM) as [_ [Hp He]].
   split; eapply lift_stage_scope_id; [exact He| |exact Hp|];
     change (cdepth D (Local Stage)<=0); lia.
 - split; reflexivity.
 - destruct (native_typing_scope _ _ _ HM) as [_ [Hp He]].
   split; eapply lift_term_scope_id; [exact He| |exact Hp|];
     change (cdepth D (Local Term)<=0); lia.
Qed.

Lemma declared_domain_local_absent C a b v (d:DomainAt b) :
 WfCtx C -> cdepth C (Local a)=0 -> declared_lookup C b v=Some d ->
 domain_rebase a b d=d.
Proof. intros HW Hz HL; exact (proj1 (member_local_absent _ _ _ _ _ Hz (declaration_lookup_member _ _ _ _ HW HL))). Qed.

Lemma assignment_under_image_absent C a rho b v (d:DomainAt b) :
 cdepth C (Local a)=0 -> declared_lookup C b v=Some d ->
 assignment_under a rho b v=assignment_lift_target a rho b v.
Proof.
 intros Hz HL; destruct a,b,v as [x|[|i]]; try reflexivity;
 exfalso; eapply declared_lookup_no_local; eauto.
Qed.

Theorem typed_assignment_under_absent C D rho a :
 TypedAssignment C D rho -> cdepth C (Local a)=0 -> cdepth D (Local a)=0 ->
 AssignmentTargetLiftLaw C a rho -> TypedAssignment C D (assignment_under a rho).
Proof.
 intros [HC [HD HA]] HZC HZD HL; split; [exact HC|split; [exact HD|]].
 intros b v d E. destruct (HA _ _ _ E) as [e [HE HM]].
 destruct (member_local_absent _ _ _ _ _ HZD HM) as [Edom Eimage].
 exists e; split.
 - pose proof (assignment_domain_forget a b (assignment_under a rho) d) as Hforget.
   rewrite (declared_domain_local_absent _ _ _ _ _ HC HZC E) in Hforget.
   rewrite <- Hforget.
   rewrite (assignment_domain_pointwise _ _ _ _ (assignment_under_forget a rho)).
   rewrite (assignment_domain_lift_target _ _ _ _ v d e HL E HE),Edom; reflexivity.
 - rewrite (assignment_under_image_absent _ _ _ _ _ _ HZC E).
   exact (eq_ind_r (fun p=>Member D b e p) HM Eimage).
Qed.

(** Fusion discharges the local equations on every formed source domain. *)
Lemma assignment_raw_scoped_agree M :
 forall rho sigma p x b,
 grade_path_ok p ->
 scoped b (run_action p x) M=true ->
 (forall a v, ref_scoped a x v=true -> rho a v=sigma a v) ->
 boundary_raw all_axes (assignment_boundary rho) p M=
 boundary_raw all_axes (assignment_boundary sigma) p M.
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros rho sigma p x b HP HS Hex.
 - change (boundary_leaf (assignment_boundary rho) p h=boundary_leaf (assignment_boundary sigma) p h).
   unfold boundary_leaf. destruct (coord_ref h) as [[a v]|] eqn:E; [|reflexivity].
   destruct (entrance p a v) as [w|] eqn:H; [|reflexivity].
   pose proof (coord_reference_scoped _ _ _ _ _ E HS) as Href.
   destruct (grade_entrance_sound _ _ _ _ _ HP Href H) as [Hw _].
   unfold assignment_boundary. now rewrite Hex by exact Hw.
 - destruct b; [destruct M; discriminate|].
   rewrite scoped_prepend in HS. apply andb_true_iff in HS as [HA HM]; apply andb_true_iff in HA as [_ Hxs].
   unfold boundary_raw at 1 2. rewrite !edit_prepend.
   assert (E:map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p) (args c)=
     map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary sigma)) p) (args c)).
   { apply map_opt_agree,Forall_forall; intros u Hu.
     apply Forall_forall with (x:=u) in Hargs; [|exact Hu].
     apply forallb_forall with (x:=u) in Hxs; [|exact Hu].
     exact (Hargs _ _ _ _ _ HP Hxs Hex). }
   rewrite E; destruct (map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary sigma)) p) (args c)); [|reflexivity].
   cbn [bind_opt].
   set (q:=compose_action (shape_action (shape c)) p).
   assert (Eadv:boundary_advance all_axes (shape c) p=if existsb (keep q) all_axes then Some q else None) by reflexivity.
   rewrite !Eadv.
   destruct (existsb (keep q) all_axes); [|reflexivity].
   change (option_map (prepend (with_args l c)) (boundary_raw all_axes (assignment_boundary rho) q M)=
           option_map (prepend (with_args l c)) (boundary_raw all_axes (assignment_boundary sigma) q M)).
   rewrite (IH rho sigma q x Term); [reflexivity| |apply grade_path_scope_compose; exact HM|exact Hex].
   unfold q; apply grade_path_compose; auto using grade_shape_path.
Qed.

Lemma assignment_apply_scoped_agree rho sigma x b M :
 scoped b x M=true ->
 (forall a v, ref_scoped a x v=true -> rho a v=sigma a v) ->
 assignment_apply rho M=assignment_apply sigma M.
Proof.
 intros HS HE; unfold assignment_apply,boundary_apply.
 rewrite (assignment_raw_scoped_agree M rho sigma identity_action x b); [reflexivity|apply grade_identity_path| |exact HE].
 eapply scoped_mono_native; [|exact HS]; intro a; rewrite run_identity; lia.
Qed.

Lemma grade_scoped_target_projection D a (d:DomainAt a) :
 GradeScopedAssignment (cdepth D) (cdepth (push_local (pack_domain a d) D))
    (assignment_forget a assignment_identity).
Proof.
 intros b v HS. destruct a,b,v as [x|i];
 cbn [assignment_forget axis_eqb weaken_ref assignment_identity image_as_tm
      scoped tape_para stage var coord_scoped stage_scoped ref_scoped base reference_grade] in HS |- *;
 unfold grade_depth; cbn [below]; rewrite <- depth_push_local;
 unfold run_action,shape_action; cbn [pack_domain domain_cell cell_stage cell_term shape keep increment bit scope_axis_eqb axis_eqb binder_axis];
 try rewrite Nat.mul_1_l; try rewrite Nat.add_0_r;
 try exact HS; apply Nat.ltb_lt in HS; apply Nat.ltb_lt; lia.
Qed.

Lemma assignment_projection_lift_image a b (p:ElementAt b) :
 structuralb (image_as_tm b p)=true ->
 assignment_apply (assignment_forget a assignment_identity) (image_as_tm b p)=
 Some (image_as_tm b (lift_assignment_element a b p)).
Proof.
 intro H; rewrite assignment_forget_identity_lift by exact H.
 destruct a,b; reflexivity.
Qed.

Lemma assignment_lift_target_composed_on_scoped C D rho a (d:DomainAt a) :
 SealCompatibleAssignment C D rho ->
 forall b v, ref_scoped b (cdepth C) v=true ->
 assignment_compose (complete_assignment C rho) (assignment_forget a assignment_identity) b v =
 complete_assignment C (assignment_lift_target a rho) b v.
Proof.
 intros HC b v HS.
 pose proof (complete_assignment_grade_scoped C D rho HC b v HS) as Hsc.
 pose proof (assignment_projection_lift_image a b (complete_assignment C rho b v)
    (scoped_structural _ _ _ Hsc)) as E.
 assert (K:lift_assignment_element a b (complete_assignment C rho b v)=
     complete_assignment C (assignment_lift_target a rho) b v).
 { destruct b,v; cbn [complete_assignment assignment_lift_target]; try reflexivity;
   destruct (declared_lookup C _ (FVar x)); destruct a; reflexivity. }
 destruct b; cbn [assignment_compose] in *; rewrite E,K; reflexivity.
Qed.

Theorem assignment_lift_target_formed C D rho a (d:DomainAt a) b (A E:DomainAt b) r :
 SealCompatibleAssignment C D rho -> Formation C b A r ->
 assignment_domain rho b A=Some E ->
 assignment_domain (assignment_lift_target a rho) b A=Some (domain_rebase a b E).
Proof.
 intros HC HF HE; destruct b.
 - now rewrite assignment_stage_domain_lift_target,HE.
 - cbn [Formation] in HF; cbn [assignment_domain domain_rebase] in HE |- *.
   pose proof (proj1 (proj2 (native_typing_scope _ _ _ HF))) as Hs.
   pose proof (complete_assignment_typed C rho A (univ r) HF) as Ecomplete.
   pose proof (grade_assignment_fusion (cdepth C) (cdepth D)
      (cdepth (push_local (pack_domain a d) D))
      (complete_assignment C rho) (assignment_forget a assignment_identity) Term A
      (complete_assignment_grade_scoped C D rho HC) (grade_scoped_target_projection D a d) Hs) as Hfusion.
   rewrite Ecomplete,HE in Hfusion. cbn [bind_opt] in Hfusion.
   assert (Hstruct:structuralb E=true) by (eapply assignment_apply_structural_result; exact HE).
   rewrite assignment_forget_identity_lift in Hfusion by exact Hstruct.
   rewrite (assignment_apply_scoped_agree _ (complete_assignment C (assignment_lift_target a rho)) (cdepth C) Term A Hs
      (assignment_lift_target_composed_on_scoped C D rho a d HC)) in Hfusion.
   rewrite (complete_assignment_typed C (assignment_lift_target a rho) A (univ r) HF) in Hfusion.
   symmetry; exact Hfusion.
Qed.

Theorem seal_assignment_target_lift_law C D rho a (d:DomainAt a) :
 SealCompatibleAssignment C D rho -> AssignmentTargetLiftLaw C a rho.
Proof.
 intros HC v A E HL HE.
 pose proof (declaration_lookup_member C Term v A (proj1 (proj1 HC)) HL) as HM.
 destruct (member_has_formation _ _ _ _ HM) as [r HF].
 exact (assignment_lift_target_formed C D rho a d Term A E r HC HF HE).
Qed.

Corollary seal_typed_assignment_under C D rho a (d e:DomainAt a) r s :
 SealCompatibleAssignment C D rho -> Formation C a d r -> Formation D a e s ->
 assignment_domain rho a d=Some e ->
 TypedAssignment (push_local (pack_domain a d) C) (push_local (pack_domain a e) D) (assignment_under a rho).
Proof.
 intros HC HF HG HE.
 eapply typed_assignment_under; [exact (proj1 HC)|exact HF|exact HG|exact HE| |].
 - exact (seal_assignment_target_lift_law C D rho a e HC).
 - intros A E -> ->. exact (assignment_lift_target_formed C D rho a e a d e r HC HF HE).
Qed.

Lemma formation_project_stage_retained C mode d r :
 seal_mask mode (Local Stage)=true -> Formation C Stage d r ->
 Formation (project_ctx (Seal mode) C) Stage d r.
Proof.
 intros K HF. apply formation_check in HF; apply formation_check.
 inversion HF; subst; apply check_stg.
 - now apply native_project_wf.
 - apply (proj1 (stage_check_stage_layer_eq _ _ _ _ (retained_stage_layer C mode K))); assumption.
Qed.

Theorem seal_compatible_under C D rho a (d e:DomainAt a) r s :
 SealCompatibleAssignment C D rho -> Formation C a d r -> Formation D a e s ->
 assignment_domain rho a d=Some e ->
 SealCompatibleAssignment (push_local (pack_domain a d) C) (push_local (pack_domain a e) D) (assignment_under a rho).
Proof.
 intros HC HF HG HE. split; [eapply seal_typed_assignment_under; eauto|].
 intro mode.
 rewrite !project_local_domain,!pack_domain_axis.
 pose proof (seal_compatible_project_closed _ _ _ mode HC) as HP.
 destruct (seal_mask mode (Local a)) eqn:K.
 - destruct a; [|rewrite seal_mask_proper in K; discriminate].
   eapply seal_typed_assignment_under; [exact HP| | |exact HE].
   + exact (formation_project_stage_retained C mode d r K HF).
   + exact (formation_project_stage_retained D mode e s K HG).
 - apply typed_assignment_under_absent.
   + exact (proj1 HP).
   + exact (projected_grade_zero C mode a K).
   + exact (projected_grade_zero D mode a K).
   + exact (seal_assignment_target_lift_law _ _ _ a e HP).
Qed.

Print Assumptions member_lift_target.
Print Assumptions assignment_lift_target_formed.
Print Assumptions seal_compatible_under.

(** Operational and local typing laws of seal-compatible assignments. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeTypedAssignment NativeStageValuation NativeAssignmentFusion NativeGradeScopedAssignment NativeBoundary NativeComprehension NativeLiftAlgebra NativeTypingScope NativeCanonicityShapes NativeMembershipTransport NativeTypingTransport.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition assignment_tm_map (rho:Assignment) M :=
 match assignment_apply rho M with Some U=>U | None=>M end.
Definition assignment_decl_map rho := map_stage_decl (assignment_stage_map rho).
Definition assignment_domain_map rho := transport_domain assignment_tm_map assignment_decl_map rho.
Definition assignment_binder_state rho d := assignment_under (domain_axis d) rho.
Definition assignment_transport_rel rho C D := SealCompatibleAssignment C D rho.

Lemma assignment_tm_map_exact rho M U :
 assignment_apply rho M=Some U -> assignment_tm_map rho M=U.
Proof. unfold assignment_tm_map; intro E; now rewrite E. Qed.

Lemma assignment_tm_map_typed C D rho M T :
 SealCompatibleAssignment C D rho -> HasType C M T ->
 assignment_apply rho M=Some (assignment_tm_map rho M).
Proof.
 intros HC HT; destruct (seal_compatible_scope_typed _ _ _ _ _ HC HT) as [U [E _]].
 unfold assignment_tm_map; now rewrite E.
Qed.

Lemma assignment_univ_apply_exact rho s :
 assignment_apply rho (univ s)=Some (univ (assignment_stage_map rho s)).
Proof.
 change (checked (boundary_leaf (assignment_boundary rho) identity_action (StageCoord Universe s)) =
   Some (univ (assignment_stage_map rho s))).
 destruct s as [[n|v] off]; [reflexivity|].
 cbn [boundary_leaf coord_ref base]. rewrite assignment_identity_entrance.
 cbn [assignment_boundary image_as_tm lift_image path_depth identity_action increment fst].
 unfold assignment_stage_map; cbn [base offset].
 destruct (rho Stage v) as [[j|[x|i]] k]; try reflexivity.
 change (checked (Some (univ (mkStage (StageVar (BVar (i+0))) (k+off)))) = Some (univ (mkStage (StageVar (BVar i)) (k+off)))).
 now rewrite Nat.add_0_r.
Qed.
Lemma assignment_tm_map_universe rho s :
 assignment_tm_map rho (univ s)=univ (assignment_stage_map rho s).
Proof. apply assignment_tm_map_exact, assignment_univ_apply_exact. Qed.

Lemma assignment_lift_zero M : forall a k, lift a 0 k M=M.
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros a k.
 - change (Node [] (lift_coord a 0 k h)=Node [] h).
   destruct a,h as [u [[n|[x|i]] off]|[x|i]]; try reflexivity;
     unfold lift_coord,lift_stage,lift_ref; cbn [base offset];
     destruct (k <=? i); now rewrite ?Nat.add_0_r.
 - rewrite lift_prepend_native.
   assert (E:map (lift a 0 k) (args c)=args c).
   { induction Hargs; simpl; [reflexivity|now rewrite H,IHHargs]. }
   rewrite E,comprehension_with_args_self.
   destruct (keep (shape_action (shape c)) (Local a)); [now rewrite IH|reflexivity].
Qed.

Lemma assignment_term_ref_exact (rho:Assignment) v :
 structuralb (rho Term v)=true -> assignment_apply rho (var v)=Some (rho Term v).
Proof.
 intro H. change (checked (boundary_leaf (assignment_boundary rho) identity_action (TermCoord v))=Some (rho Term v)).
 unfold boundary_leaf; cbn [coord_ref]. rewrite assignment_identity_entrance.
 cbn [assignment_boundary image_as_tm lift_image path_depth identity_action increment fst snd].
 rewrite !assignment_lift_zero. destruct (rho Term v) as [cs hd]; cbn [splice splice_coord checked bind_opt option_map].
 now rewrite H.
Qed.

Lemma assignment_stage_check_law rho C D d q :
 SealCompatibleAssignment C D rho -> StageCheck C d q ->
 StageCheck D (assignment_decl_map rho d) (transport_query assignment_tm_map assignment_stage_map rho q).
Proof.
 intros HR HS; pose proof (typed_assignment_stage_action _ _ _ (proj1 HR)) as Hact.
 destruct q as [s|P].
 - destruct HS as [-> HI]; split; [reflexivity|eapply stage_action_formation; eauto].
 - destruct HS as [s [-> HI]]. cbn [transport_query].
   rewrite (assignment_tm_map_exact _ _ _ (assignment_stage_apply_exact rho s)).
   exists (assignment_stage_map rho s); split; [reflexivity|eapply stage_action_member; eauto].
Qed.

Lemma assignment_head_law rho C D hd T :
 SealCompatibleAssignment C D rho -> WfCtx C -> HeadType C hd T ->
 HasType D (assignment_tm_map rho (Node [] hd)) (assignment_tm_map rho T).
Proof.
 intros HR HW HH. destruct HR as [[HC [HD Hmem]] Hproj].
 destruct hd as [[|] s|[x|i]]; cbn [HeadType] in HH; try contradiction.
 - destruct HH as [t [Hlt ->]].
   change (HasType D (assignment_tm_map rho (univ s)) (assignment_tm_map rho (univ t))).
   rewrite !assignment_tm_map_universe; apply h_head; [exact HD|].
   exists (assignment_stage_map rho t); split; [|reflexivity].
   eapply stage_action_lt; [apply typed_assignment_stage_action; repeat split; eassumption|exact Hlt].
 - destruct HH as [_ HL].
   destruct (Hmem Term (FVar x) T HL) as [U [EU HM]].
   change (assignment_apply rho T=Some U) in EU.
   change (HasType D (assignment_tm_map rho (var (FVar x))) (assignment_tm_map rho T)).
   rewrite (assignment_tm_map_exact _ _ _ EU).
   rewrite (assignment_tm_map_exact _ _ _ (assignment_term_ref_exact rho (FVar x)
      (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HM))))).
   exact HM.
 - destruct (Hmem Term (BVar i) T HH) as [U [EU HM]].
   change (assignment_apply rho T=Some U) in EU.
   change (HasType D (assignment_tm_map rho (var (BVar i))) (assignment_tm_map rho T)).
   rewrite (assignment_tm_map_exact _ _ _ EU).
   rewrite (assignment_tm_map_exact _ _ _ (assignment_term_ref_exact rho (BVar i)
      (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HM))))).
   exact HM.
Qed.

Lemma assignment_formation_domain_exact rho C D a (d:DomainAt a) r :
 SealCompatibleAssignment C D rho -> Formation C a d r ->
 assignment_domain rho a d=Some (match a as b return DomainAt b->DomainAt b with
   | Stage=>assignment_decl_map rho | Term=>assignment_tm_map rho end d).
Proof.
 intros HR HF; destruct a.
 - apply assignment_stage_decl_map_exact.
 - apply assignment_tm_map_typed with (C:=C) (D:=D) (T:=univ r); assumption.
Qed.

Lemma assignment_push_law rho C D d r :
 SealCompatibleAssignment C D rho -> Check C d (inl r) ->
 Check D (assignment_domain_map rho d) (inl (assignment_stage_map rho r)) ->
 SealCompatibleAssignment (push_local d C) (push_local (assignment_domain_map rho d) D) (assignment_binder_state rho d).
Proof.
 intros HR HF HG. destruct d as [d|A].
 - apply (seal_compatible_under C D rho Stage d (assignment_decl_map rho d) r (assignment_stage_map rho r)); [exact HR|now apply formation_check|now apply formation_check|apply assignment_stage_decl_map_exact].
 - apply (seal_compatible_under C D rho Term A (assignment_tm_map rho A) r (assignment_stage_map rho r)); [exact HR|now apply formation_check|now apply formation_check|].
   exact (assignment_formation_domain_exact rho C D Term A r HR (proj2 (formation_check C Term A r) HF)).
Qed.

Lemma assignment_raw_from_checked rho M N :
 assignment_apply rho M=Some N -> fusion_edit rho identity_action M=Some N.
Proof.
 intro H; apply assignment_apply_fusion_raw in H. exact H.
Qed.

Lemma assignment_apply_app_exact rho a P M p m :
 assignment_apply rho P=Some p -> assignment_apply rho M=Some m ->
 assignment_apply rho (cell_apply a P |>> M)=Some (cell_apply a p |>> m).
Proof.
 intros HP HM. pose proof (assignment_apply_structural_result _ _ _ HP) as Hps.
 pose proof (assignment_apply_structural_result _ _ _ HM) as Hms.
 apply assignment_raw_from_checked in HP,HM.
 unfold assignment_apply,boundary_apply; rewrite <- fusion_edit_exact,fusion_edit_prepend.
 cbn [cell_apply args shape map_opt]. rewrite HP.
 cbn [bind_opt map_opt option_map].
 rewrite (fusion_edit_path_eq rho M _ identity_action).
 - rewrite HM. unfold checked; cbn [bind_opt option_map].
   rewrite structuralb_prepend. destruct a; cbn [with_args cell_apply args shape arity_ok forallb]; rewrite Hps,Hms; reflexivity.
 - destruct a; split; intros [[]|[]]; reflexivity.
Qed.

Lemma assignment_app_law rho C D d P M B :
 SealCompatibleAssignment C D rho -> HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
 assignment_tm_map rho (cell_apply (domain_axis d) P |>> M)=
 cell_apply (domain_axis (assignment_domain_map rho d)) (assignment_tm_map rho P) |>> assignment_tm_map rho M.
Proof.
 intros HR HM HP.
 assert (E : assignment_apply rho P=Some (assignment_tm_map rho P)).
 { destruct d.
   - inversion HP; subst. match goal with H:StageCheck _ _ _ |- _ => destruct H as [s [-> HI]] end.
     rewrite (assignment_tm_map_exact _ _ _ (assignment_stage_apply_exact rho s)); apply assignment_stage_apply_exact.
   - inversion HP; subst; eapply assignment_tm_map_typed; eauto. }
 assert (Eax : domain_axis (assignment_domain_map rho d)=domain_axis d) by (destruct d; reflexivity).
 rewrite Eax; apply assignment_tm_map_exact, assignment_apply_app_exact; [exact E|eapply assignment_tm_map_typed; eauto].
Qed.

Definition seal_action mode := shape_action (Seal mode).
Lemma seal_composed_increment p mode g :
 increment (compose_action p (seal_action mode)) g=increment p g.
Proof. cbn [compose_action increment seal_action shape_action]; lia. Qed.

Lemma projected_reference_mask mode x a v :
 ref_scoped a (run_action (seal_action mode) x) v=true ->
 seal_mask mode (reference_grade a v)=true.
Proof.
 destruct v as [z|i]; cbn [ref_scoped reference_grade]; unfold run_action;
 cbn [seal_action shape_action keep increment].
 all: destruct (seal_mask mode _) eqn:E; [reflexivity|].
 all: cbn [bit Nat.mul Nat.add]; intro H; try discriminate.
Qed.

Lemma entrance_projected p mode x a v :
 grade_path_ok p ->
 ref_scoped a (run_action p (run_action (seal_action mode) x)) v=true ->
 entrance (compose_action p (seal_action mode)) a v=entrance p a v.
Proof.
 intros HP HS.
 assert (HK: forall w, entrance p a v=Some w -> seal_mask mode (reference_grade a w)=true).
 { intros w E. apply (projected_reference_mask mode x a w).
   exact (proj1 (grade_entrance_sound _ _ _ _ _ HP HS E)). }
 destruct v as [z|i]; cbn [entrance compose_action keep seal_action shape_action] in *.
 - destruct (keep p (Free a)) eqn:E; [|reflexivity].
   specialize (HK (FVar z) eq_refl); cbn [reference_grade] in HK; now rewrite HK.
 - rewrite seal_composed_increment.
   destruct (keep p (Local a)) eqn:K; cbn [andb]; [|reflexivity].
   destruct (increment p (Local a)<=?i) eqn:E.
   + specialize (HK (BVar (i-increment p (Local a))) eq_refl); cbn [reference_grade] in HK.
     now rewrite HK.
   + destruct (seal_mask mode (Local a)); reflexivity.
Qed.

Lemma fusion_edit_projected M : forall rho p mode x b,
 grade_path_ok p ->
 scoped b (run_action p (run_action (seal_action mode) x)) M=true ->
 fusion_edit rho (compose_action p (seal_action mode)) M=fusion_edit rho p M.
Proof.
 induction M as [h|c M Ha IH] using tape_ind; intros rho p mode x b HP HS.
 - change (boundary_leaf (assignment_boundary rho) (compose_action p (seal_action mode)) h =
      boundary_leaf (assignment_boundary rho) p h).
   unfold boundary_leaf. destruct (coord_ref h) as [[a v]|] eqn:E; [|reflexivity].
   rewrite (entrance_projected p mode x a v HP (coord_reference_scoped _ _ _ _ _ E HS)).
   destruct (entrance p a v) as [w|]; [|reflexivity].
   unfold path_depth; now rewrite !seal_composed_increment.
 - destruct b; [destruct M; discriminate|]. rewrite scoped_prepend in HS.
   apply andb_true_iff in HS as [Hc HM]; apply andb_true_iff in Hc as [_ Hxs].
   rewrite !fusion_edit_prepend.
   assert (E:map_opt (fusion_edit rho (compose_action p (seal_action mode))) (args c)=
      map_opt (fusion_edit rho p) (args c)).
   { apply map_opt_agree,Forall_forall; intros u Hu.
     apply Forall_forall with (x:=u) in Ha; [|exact Hu].
     apply forallb_forall with (x:=u) in Hxs; [|exact Hu].
     exact (Ha rho p mode x _ HP Hxs). }
   rewrite E; destruct (map_opt (fusion_edit rho p) (args c)); cbn [bind_opt option_map]; [|reflexivity].
   set (q:=compose_action (shape_action (shape c)) p).
   assert (HQ:grade_path_ok q) by (unfold q; apply grade_path_compose; auto using grade_shape_path).
   apply grade_path_scope_compose in HM.
   rewrite (fusion_edit_path_eq rho M _ (compose_action q (seal_action mode))) by apply fusion_assoc.
   rewrite (IH rho q mode x Term HQ HM); reflexivity.
Qed.

Lemma assignment_fusion_sealed_body rho C mode E :
 scoped Term (cdepth (project_ctx (Seal mode) C)) E=true ->
 fusion_edit rho (compose_action (seal_action mode) identity_action) E=
 fusion_edit rho identity_action E.
Proof.
 intro H.
 rewrite (fusion_edit_path_eq rho E _ (compose_action identity_action (seal_action mode))).
 - apply fusion_edit_projected with (x:=cdepth C) (b:=Term); [apply grade_identity_path|].
   eapply scoped_mono_native; [|exact H]. intro a; rewrite run_identity; unfold seal_action; rewrite depth_seal; reflexivity.
 - split; intro a; cbn [compose_action keep increment identity_action seal_action shape_action]; simpl.
   + now rewrite andb_true_r.
   + lia.
Qed.

Lemma assignment_seal_law rho C D mode E T r :
 SealCompatibleAssignment C D rho -> WfCtx C ->
 HasType (project_ctx (Seal mode) C) T (univ r) ->
 HasType (project_ctx (Seal mode) C) E T ->
 assignment_tm_map rho (cell_seal mode |>> E)=cell_seal mode |>> assignment_tm_map rho E.
Proof.
 intros HR HW HT HE.
 pose proof (seal_compatible_project_closed _ _ _ mode HR) as HP.
 pose proof (assignment_tm_map_typed _ _ _ _ _ HP HE) as Happly.
 pose proof (assignment_apply_structural_result _ _ _ Happly) as Hstruct.
 apply assignment_raw_from_checked in Happly.
 apply assignment_tm_map_exact.
 unfold assignment_apply,boundary_apply; rewrite <- fusion_edit_exact,fusion_edit_prepend.
 cbn [cell_seal args shape map_opt bind_opt].
 pose proof (assignment_fusion_sealed_body rho C mode E (proj1 (proj2 (native_typing_scope _ _ _ HE)))) as Hseal.
 unfold seal_action in Hseal. rewrite Hseal.
 rewrite Happly; unfold checked; cbn [bind_opt option_map].
 rewrite structuralb_prepend; cbn [with_args shape args cell_seal arity_ok forallb].
 now rewrite Hstruct.
Qed.

Definition binder_cut a := initial_cut (bit (axis_eqb a Stage)) (bit (axis_eqb a Term)).
Lemma binder_cut_keep p a g :
 keep (compose_action p (binder_cut a)) g=keep p g.
Proof. cbn [compose_action keep binder_cut initial_cut]; now rewrite andb_true_r. Qed.
Lemma binder_cut_increment p a b :
 increment (compose_action p (binder_cut a)) (Local b) =
 increment p (Local b)+bit (keep p (Local b))*bit (axis_eqb a b).
Proof. destruct a,b; reflexivity. Qed.
Lemma binder_cut_path_ok a : grade_path_ok (binder_cut a).
Proof. split; [intros g h E H; reflexivity|reflexivity]. Qed.

Lemma lift_assignment_element_exact a b (u:ElementAt b) :
 image_as_tm b (lift_assignment_element a b u)=lift a 1 0 (image_as_tm b u).
Proof. destruct a,b; reflexivity. Qed.

Lemma binder_lift_image_keep p a b (u:ElementAt b) :
 keep p (Local a)=true ->
 lift_image b (image_as_tm b (lift_assignment_element a b u)) (path_depth p)=
 lift_image b (image_as_tm b u) (path_depth (compose_action p (binder_cut a))).
Proof.
 intro H. rewrite lift_assignment_element_exact.
 unfold lift_image,path_depth; destruct a,b; cbn [fst snd image_as_tm];
 rewrite !binder_cut_increment; cbn [axis_eqb bit]; rewrite ?Nat.mul_0_r,?Nat.add_0_r,?H;
 cbn [bit Nat.mul].
 - rewrite cutoff_lift_add_same. f_equal; lia.
 - rewrite (native_lift_comm_distinct _ Term Stage) by discriminate.
   rewrite cutoff_lift_add_same. f_equal; lia.
 - change (lift Stage (increment p (Local Stage)) 0 (stage u)=
           lift Stage (increment p (Local Stage)) 0 (stage u)); reflexivity.
 - rewrite cutoff_lift_add_same. f_equal; f_equal; lia.
Qed.

Lemma binder_lift_image_grade p x a b g (u:ElementAt b) :
 grade_path_ok p -> keep p g=true ->
 scoped b (grade_depth g x) (image_as_tm b u)=true ->
 lift_image b (image_as_tm b (lift_assignment_element a b u)) (path_depth p)=
 lift_image b (image_as_tm b u) (path_depth (compose_action p (binder_cut a))).
Proof.
 intros [HD HI] Hg Hscope. destruct (keep p (Local a)) eqn:Ha; [now apply binder_lift_image_keep|].
 assert (E:below (Local a) g=false).
 { destruct (below (Local a) g) eqn:E; [rewrite (HD _ _ E Hg) in Ha; discriminate|reflexivity]. }
 assert (H0:grade_depth g x (Local a)=0) by (unfold grade_depth; now rewrite E).
 rewrite lift_assignment_element_exact.
 rewrite (boundary_lift_absent _ a b _ 1 0 Hscope) by lia.
 unfold path_depth; rewrite !binder_cut_increment.
 destruct a; cbn [axis_eqb bit] in *; rewrite Ha; cbn [bit Nat.mul]; now rewrite ?Nat.mul_0_r, !Nat.add_0_r.
Qed.

Lemma binder_cut_path_scope p a x b h :
 coord_scoped b (run_action p (run_action (binder_cut a) x)) h=true ->
 coord_scoped b (run_action (compose_action p (binder_cut a)) x) h=true.
Proof.
 intro H; eapply coord_scoped_mono; [|exact H]; intro g; rewrite run_compose; lia.
Qed.

Lemma binder_old_leaf rho p a x y b h c w :
 grade_path_ok p -> GradeScopedAssignment x y rho ->
 coord_scoped b (run_action p (run_action (binder_cut a) x)) h=true ->
 coord_ref h=Some (c,w) ->
 forall v v', entrance p c w=Some v ->
 entrance (compose_action p (binder_cut a)) c w=Some v' ->
 assignment_under a rho c v=lift_assignment_element a c (rho c v') ->
 boundary_leaf (assignment_boundary (assignment_under a rho)) p h=
 boundary_leaf (assignment_boundary rho) (compose_action p (binder_cut a)) h.
Proof.
 intros HP HR HS EC v v' E E' Himg.
 pose proof (binder_cut_path_scope _ _ _ _ _ HS) as Hs.
 pose proof (coord_reference_scoped _ _ _ _ _ EC Hs) as Href.
 assert (HQ:grade_path_ok (compose_action p (binder_cut a))) by (apply grade_path_compose; auto using binder_cut_path_ok).
 destruct (grade_entrance_sound _ _ _ _ _ HQ Href E') as [Hv Hkeep].
 rewrite binder_cut_keep in Hkeep.
 unfold boundary_leaf; rewrite EC,E,E'; cbn [assignment_boundary].
 rewrite Himg, (binder_lift_image_grade p y a c (reference_grade c v') (rho c v') HP Hkeep (HR _ _ Hv)); reflexivity.
Qed.

Lemma binder_entrance_free p a b z :
 entrance (compose_action p (binder_cut a)) b (FVar z)=entrance p b (FVar z).
Proof. cbn [entrance]; now rewrite binder_cut_keep. Qed.
Lemma binder_entrance_other p a b i :
 a<>b -> entrance (compose_action p (binder_cut a)) b (BVar i)=entrance p b (BVar i).
Proof.
 intro H; destruct a,b; try contradiction.
 all: cbn [entrance]; rewrite binder_cut_keep,binder_cut_increment; cbn [axis_eqb bit]; now rewrite Nat.mul_0_r,Nat.add_0_r.
Qed.
Lemma binder_entrance_same p a i :
 entrance (compose_action p (binder_cut a)) a (BVar i)=
 match entrance p a (BVar i) with Some (BVar (S j))=>Some (BVar j)|_=>None end.
Proof.
 cbn [entrance]; rewrite binder_cut_keep,binder_cut_increment.
 destruct (keep p (Local a)) eqn:K; cbn [andb bit]; [|reflexivity].
 assert (E:axis_eqb a a=true) by (destruct a; reflexivity).
 rewrite E; cbn [bit Nat.mul].
 destruct (increment p (Local a)<=?i) eqn:H.
 - apply Nat.leb_le in H.
   destruct (i-increment p (Local a)) as [|j] eqn:EI.
   + assert (F:(increment p (Local a)+(1+0)<=?i)=false) by (apply Nat.leb_gt; lia).
     now rewrite F.
   + assert (F:(increment p (Local a)+(1+0)<=?i)=true) by (apply Nat.leb_le; lia).
     rewrite F. f_equal; f_equal; lia.
 - apply Nat.leb_gt in H. assert (F:(increment p (Local a)+(1+0)<=?i)=false) by (apply Nat.leb_gt; lia).
   now rewrite F.
Qed.

Lemma assignment_under_free a rho b x :
 assignment_under a rho b (FVar x)=lift_assignment_element a b (rho b (FVar x)).
Proof. destruct a,b; reflexivity. Qed.
Lemma assignment_under_other a rho b v :
 a<>b -> assignment_under a rho b v=lift_assignment_element a b (rho b v).
Proof. destruct a,b; try contradiction; reflexivity. Qed.
Lemma assignment_under_succ a rho i :
 assignment_under a rho a (BVar (S i))=lift_assignment_element a a (rho a (BVar i)).
Proof. destruct a; reflexivity. Qed.

Lemma binder_boundary_leaf rho p a x y b h :
 grade_path_ok p -> GradeScopedAssignment x y rho ->
 coord_scoped b (run_action p (run_action (binder_cut a) x)) h=true ->
 boundary_leaf (assignment_boundary (assignment_under a rho)) p h=
 boundary_leaf (assignment_boundary rho) (compose_action p (binder_cut a)) h.
Proof.
 intros HP HR HS. destruct (coord_ref h) as [[c w]|] eqn:E.
 2: unfold boundary_leaf; now rewrite E.
 assert (case_none: entrance p c w=None -> entrance (compose_action p (binder_cut a)) c w=None ->
   boundary_leaf (assignment_boundary (assignment_under a rho)) p h=
   boundary_leaf (assignment_boundary rho) (compose_action p (binder_cut a)) h).
 { intros H1 H2; unfold boundary_leaf; now rewrite E,H1,H2. }
 destruct w as [z|i].
 - assert (K:entrance (compose_action p (binder_cut a)) c (FVar z)=entrance p c (FVar z)) by apply binder_entrance_free.
   destruct (entrance p c (FVar z)) as [v|] eqn:Ev; [|apply case_none; [reflexivity|exact K]].
   assert (Ew:v=FVar z) by (unfold entrance in Ev; destruct (keep p (Free c)); congruence).
   subst v; eapply binder_old_leaf; eauto using assignment_under_free; now rewrite K.
 - destruct (axis_eqb a c) eqn:K.
   + assert (Ea:a=c) by (destruct a,c; try discriminate; reflexivity); subst c.
     pose proof (binder_entrance_same p a i) as EG.
     destruct (entrance p a (BVar i)) as [[z|[|j]]|] eqn:Ev.
     * unfold entrance in Ev; destruct (keep p (Local a) && (increment p (Local a)<=?i)); discriminate.
     * unfold boundary_leaf; rewrite E,Ev,EG; cbn [assignment_boundary].
       change (splice h (lift_image a (image_as_tm a (assignment_newest a (assignment_under a rho))) (path_depth p))=Some (Node [] h)).
       rewrite assignment_under_newest.
       exact (cutoff_identity_splice p h a (BVar i) (BVar 0) E Ev).
     * eapply binder_old_leaf; eauto using assignment_under_succ.
     * now apply case_none.
   + assert (Hac:a<>c) by (intros ->; destruct c; discriminate).
     pose proof (binder_entrance_other p a c i Hac) as EG.
     destruct (entrance p c (BVar i)) as [v|] eqn:Ev.
     * eapply binder_old_leaf; eauto using assignment_under_other.
     * now apply case_none.
Qed.

Theorem fusion_edit_under M : forall rho p a x y b,
 grade_path_ok p -> GradeScopedAssignment x y rho ->
 scoped b (run_action p (run_action (binder_cut a) x)) M=true ->
 fusion_edit (assignment_under a rho) p M=fusion_edit rho (compose_action p (binder_cut a)) M.
Proof.
 induction M as [h|c M Ha IH] using tape_ind; intros rho p a x y b HP HR HS.
 - exact (binder_boundary_leaf _ _ _ _ _ _ _ HP HR HS).
 - destruct b; [destruct M; discriminate|].
   rewrite scoped_prepend in HS; apply andb_true_iff in HS as [Hc HM]; apply andb_true_iff in Hc as [_ Hxs].
   rewrite !fusion_edit_prepend.
   assert (E:map_opt (fusion_edit (assignment_under a rho) p) (args c)=
      map_opt (fusion_edit rho (compose_action p (binder_cut a))) (args c)).
   { apply map_opt_agree,Forall_forall; intros u Hu.
     apply Forall_forall with (x:=u) in Ha; [|exact Hu].
     apply forallb_forall with (x:=u) in Hxs; [|exact Hu].
     exact (Ha rho p a x y _ HP HR Hxs). }
   rewrite E; destruct (map_opt (fusion_edit rho (compose_action p (binder_cut a))) (args c)); cbn [bind_opt option_map]; [|reflexivity].
   set (q:=compose_action (shape_action (shape c)) p).
   assert (HQ:grade_path_ok q) by (unfold q; apply grade_path_compose; auto using grade_shape_path).
   apply grade_path_scope_compose in HM.
   rewrite (fusion_edit_path_eq rho M _ (compose_action q (binder_cut a))) by apply fusion_assoc.
   rewrite (IH rho q a x y Term HQ HR HM); reflexivity.
Qed.

Lemma fusion_edit_pointwise rho sigma p M :
 assignment_eq rho sigma -> fusion_edit rho p M=fusion_edit sigma p M.
Proof.
 intro H; unfold fusion_edit. apply edit_leaf_ext. intros q h.
 unfold boundary_leaf,assignment_boundary. destruct (coord_ref h) as [[a v]|]; [|reflexivity].
 destruct (entrance q a v); [now rewrite H|reflexivity].
Qed.

Lemma fusion_edit_complete C rho p M :
 FreeSupported C M -> fusion_edit (complete_assignment C rho) p M=fusion_edit rho p M.
Proof. intro H; rewrite !fusion_edit_exact; now apply complete_assignment_raw. Qed.

Lemma complete_assignment_under_agree C a rho :
 assignment_eq (complete_assignment C (assignment_under a (complete_assignment C rho)))
               (complete_assignment C (assignment_under a rho)).
Proof.
 intros b [x|i].
 - unfold complete_assignment.
   destruct (declared_lookup C b (FVar x)) as [d|] eqn:E; [|reflexivity].
   rewrite !assignment_under_free. now rewrite E.
 - destruct a,b,i; reflexivity.
Qed.

Lemma binder_cut_shape a (d:DomainAt a) r :
 fusion_path_eq (shape_action (shape (domain_cell r (pack_domain a d)))) (binder_cut a).
Proof. destruct a; split; intros [[]|[]]; reflexivity. Qed.

Lemma fusion_edit_under_typed C D rho a (d:DomainAt a) M T :
 SealCompatibleAssignment C D rho -> HasType (push_local (pack_domain a d) C) M T ->
 fusion_edit (assignment_under a rho) identity_action M=fusion_edit rho (binder_cut a) M.
Proof.
 intros HC HT.
 assert (HS:FreeSupported C M).
 { eapply free_supported_mono; [apply free_declared_local|exact (typed_free_support _ _ _ HT)]. }
 assert (HM:scoped Term (run_action identity_action (run_action (binder_cut a) (cdepth C))) M=true).
 { eapply scoped_mono_native; [|exact (proj1 (proj2 (native_typing_scope _ _ _ HT)))].
   intro g; rewrite run_identity, <- depth_push_local.
   destruct (binder_cut_shape a d Pi) as [K I]. unfold run_action; now rewrite K,I. }
 pose proof (fusion_edit_under M (complete_assignment C rho) identity_action a (cdepth C) (cdepth D) Term
   grade_identity_path (complete_assignment_grade_scoped C D rho HC) HM) as H.
 rewrite fusion_edit_complete in H by exact HS.
 rewrite <- (fusion_edit_complete C (assignment_under a (complete_assignment C rho)) identity_action M HS) in H.
 rewrite (fusion_edit_pointwise _ _ _ _ (complete_assignment_under_agree C a rho)) in H.
 rewrite fusion_edit_complete in H by exact HS.
 rewrite (fusion_edit_path_eq rho M _ (binder_cut a)) in H by apply fusion_compose_identity.
 exact H.
Qed.

Lemma assignment_domain_arguments_exact rho C D d r s :
 SealCompatibleAssignment C D rho -> Check C d (inl s) ->
 map_opt (assignment_apply rho) (args (domain_cell r d)) =
 Some (args (domain_cell r (assignment_domain_map rho d))).
Proof.
 intros HR HC; destruct d as [[l u ls]|A].
 - cbn [domain_cell cell_stage args assignment_domain_map transport_domain assignment_decl_map map_stage_decl upper lowers limiting map].
   assert (E:forall ss, map_opt (assignment_apply rho) (map stage ss)=Some (map stage (map (assignment_stage_map rho) ss))).
   { induction ss; [reflexivity|]; cbn [map_opt map]; now rewrite assignment_stage_apply_exact,IHss. }
   exact (E (u::ls)).
 - inversion HC; subst. cbn [domain_cell cell_term args assignment_domain_map transport_domain map_opt].
   rewrite (assignment_tm_map_typed C D rho A (univ s) HR); [reflexivity|assumption].
Qed.

Lemma assignment_checked_args_to_raw rho xs ys :
 map_opt (assignment_apply rho) xs=Some ys ->
 map_opt (fusion_edit rho identity_action) xs=Some ys /\
 length ys=length xs /\ forallb structuralb ys=true.
Proof.
 revert ys; induction xs as [|u us IH]; intros ys H; cbn [map_opt] in H.
 - inversion H; reflexivity || (split; [reflexivity|split; reflexivity]).
 - destruct (assignment_apply rho u) as [v|] eqn:Ev; [|discriminate].
   cbn [bind_opt] in H. destruct (map_opt (assignment_apply rho) us) as [vs|] eqn:Evs; [|discriminate].
   inversion H; subst ys. destruct (IH _ eq_refl) as [E [El Hs]].
   pose proof (assignment_apply_structural_result _ _ _ Ev) as Hv.
   apply assignment_raw_from_checked in Ev. cbn [map_opt length forallb].
   rewrite Ev,E,El,Hv,Hs; repeat split; reflexivity.
Qed.

Lemma assignment_binder_law rho C D d role M T r :
 SealCompatibleAssignment C D rho -> Check C d (inl r) -> HasType (push_local d C) M T ->
 Formation D (domain_axis d) (match d return DomainAt (domain_axis d) with
 | StageDomain s=>assignment_decl_map rho s | TermDomain A=>assignment_tm_map rho A end)
 (assignment_stage_map rho r) ->
 assignment_tm_map rho (domain_cell role d |>> M)=
 domain_cell role (assignment_domain_map rho d) |>> assignment_tm_map (assignment_binder_state rho d) M.
Proof.
 intros HR HC HM HF.
 assert (HB : SealCompatibleAssignment (push_local d C) (push_local (assignment_domain_map rho d) D) (assignment_binder_state rho d)).
 { apply assignment_push_law with (r:=r); [exact HR|exact HC|].
   destruct d; now apply formation_check in HF. }
 pose proof (assignment_tm_map_typed _ _ _ _ _ HB HM) as EM.
 pose proof (assignment_apply_structural_result _ _ _ EM) as Hms.
 apply assignment_raw_from_checked in EM.
 destruct (assignment_checked_args_to_raw _ _ _ (assignment_domain_arguments_exact rho C D d role r HR HC)) as [EA [Hlen Hargs]].
 apply assignment_tm_map_exact. unfold assignment_apply,boundary_apply.
 rewrite <- fusion_edit_exact,fusion_edit_prepend,EA. cbn [bind_opt].
 assert (EQ:fusion_path_eq (compose_action (shape_action (shape (domain_cell role d))) identity_action) (binder_cut (domain_axis d))).
 { destruct d; split; intros [[]|[]]; reflexivity. }
 rewrite (fusion_edit_path_eq rho M _ _ EQ).
 assert (EMR: fusion_edit (assignment_binder_state rho d) identity_action M = fusion_edit rho (binder_cut (domain_axis d)) M).
 { destruct d as [ds|A]; [exact (fusion_edit_under_typed C D rho Stage ds M T HR HM)|exact (fusion_edit_under_typed C D rho Term A M T HR HM)]. }
 rewrite <- EMR,EM. unfold checked; cbn [option_map bind_opt].
 assert (E: with_args (args (domain_cell role (assignment_domain_map rho d))) (domain_cell role d)=domain_cell role (assignment_domain_map rho d)).
 { destruct d; reflexivity. }
 rewrite E,structuralb_prepend,Hargs,Hms.
 rewrite (domain_arity (assignment_domain_map rho d) role); reflexivity.
Qed.

(** Raw scope safety of the under-binder action eliminates the need for
    target formation in the syntactic binder equation. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeTypedAssignment NativeComprehension NativeStageValuation NativeAssignmentFusion NativeGradeScopedAssignment NativeTypingScope NativeCanonicityShapes NativeBoundary NativeTypingTransport NativeMembershipTransport NativeSubjectReduction NativeTypingInversion.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma grade_depth_under_eq a g y k :
 grade_depth g (run_action (binder_cut a) y) k =
 if below (Local a) g then add_depth a 1 (grade_depth g y) k else grade_depth g y k.
Proof.
 destruct a,g as [[]|[]],k as [[]|[]];
 unfold grade_depth,run_action,binder_cut,initial_cut,add_depth,below;
 cbn [keep increment bit scope_axis_eqb axis_eqb]; lia.
Qed.

Lemma lift_assignment_grade_scoped a b g y (u:ElementAt b) :
 scoped b (grade_depth g y) (image_as_tm b u)=true ->
 scoped b (grade_depth g (run_action (binder_cut a) y)) (image_as_tm b (lift_assignment_element a b u))=true.
Proof.
 intro HS; rewrite lift_assignment_element_exact.
 destruct (below (Local a) g) eqn:E.
 - eapply scoped_mono_native; [|eapply native_scope_lift; exact HS].
   intro k; now rewrite grade_depth_under_eq,E.
 - rewrite (boundary_lift_absent _ a b _ 1 0 HS).
   + eapply scoped_mono_native; [|exact HS].
     intro k; now rewrite grade_depth_under_eq,E.
   + unfold grade_depth; now rewrite E.
Qed.

Lemma binder_cut_ref_free a b x z :
 ref_scoped b (run_action (binder_cut a) x) (FVar z)=ref_scoped b x (FVar z).
Proof. destruct a,b; unfold ref_scoped,run_action,binder_cut,initial_cut; cbn [keep increment bit axis_eqb]; now rewrite Nat.mul_1_l,Nat.add_0_r. Qed.

Lemma binder_cut_ref_old_same a x i :
 ref_scoped a (run_action (binder_cut a) x) (BVar (S i))=true ->
 ref_scoped a x (BVar i)=true.
Proof.
 destruct a; unfold ref_scoped,run_action,binder_cut,initial_cut; cbn [keep increment bit axis_eqb].
 all: intros H; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma binder_cut_ref_other a b x i :
 a<>b -> ref_scoped b (run_action (binder_cut a) x) (BVar i)=ref_scoped b x (BVar i).
Proof.
 destruct a,b; try contradiction;
 unfold ref_scoped,run_action,binder_cut,initial_cut; cbn [keep increment bit axis_eqb];
 now rewrite Nat.mul_1_l,Nat.add_0_r.
Qed.

Lemma binder_newest_scope a y :
 scoped a (grade_depth (Local a) (run_action (binder_cut a) y))
   (image_as_tm a (reference_element a (BVar 0)))=true.
Proof.
 destruct a;
 cbn [image_as_tm reference_element scoped tape_para stage var coord_scoped stage_scoped ref_scoped base];
 unfold grade_depth,run_action,binder_cut,initial_cut,below;
 cbn [keep increment bit axis_eqb scope_axis_eqb]; apply Nat.ltb_lt; lia.
Qed.

Theorem grade_scoped_under rho x y a :
 GradeScopedAssignment x y rho ->
 GradeScopedAssignment (run_action (binder_cut a) x) (run_action (binder_cut a) y) (assignment_under a rho).
Proof.
 intros HR b [z|[|i]] HS.
 - rewrite assignment_under_free. apply lift_assignment_grade_scoped.
   exact (HR b (FVar z) (eq_ind _ (fun q=>q=true) HS _ (binder_cut_ref_free a b x z))).
 - destruct (axis_eqb a b) eqn:K.
   + assert (E:a=b) by (destruct a,b; try discriminate; reflexivity); subst b.
     change (scoped a (grade_depth (Local a) (run_action (binder_cut a) y))
       (image_as_tm a (assignment_newest a (assignment_under a rho)))=true).
     rewrite assignment_under_newest; apply binder_newest_scope.
   + assert (E:a<>b) by (intros ->; destruct b; discriminate).
     rewrite assignment_under_other by exact E. apply lift_assignment_grade_scoped, HR.
     now rewrite <- (binder_cut_ref_other a b x 0 E).
 - destruct (axis_eqb a b) eqn:K.
   + assert (E:a=b) by (destruct a,b; try discriminate; reflexivity); subst b.
     rewrite assignment_under_succ. apply lift_assignment_grade_scoped.
     exact (HR a (BVar i) (binder_cut_ref_old_same a x i HS)).
   + assert (E:a<>b) by (intros ->; destruct b; discriminate).
     rewrite assignment_under_other by exact E. apply lift_assignment_grade_scoped, HR.
     now rewrite <- (binder_cut_ref_other a b x (S i) E).
Qed.

Lemma assignment_apply_under_complete C a rho M :
 FreeSupported C M ->
 assignment_apply (assignment_under a (complete_assignment C rho)) M=
 assignment_apply (assignment_under a rho) M.
Proof.
 intro HS; unfold assignment_apply,boundary_apply.
 rewrite <- !fusion_edit_exact.
 rewrite <- (fusion_edit_complete C (assignment_under a (complete_assignment C rho)) identity_action M HS).
 rewrite (fusion_edit_pointwise _ _ _ _ (complete_assignment_under_agree C a rho)).
 now rewrite fusion_edit_complete.
Qed.

Lemma assignment_under_typed_total C D rho a (d:DomainAt a) M T :
 SealCompatibleAssignment C D rho -> HasType (push_local (pack_domain a d) C) M T ->
 assignment_apply (assignment_under a rho) M=Some (assignment_tm_map (assignment_under a rho) M).
Proof.
 intros HC HT.
 assert (HS:FreeSupported C M).
 { eapply free_supported_mono; [apply free_declared_local|exact (typed_free_support _ _ _ HT)]. }
 assert (HM:scoped Term (run_action (binder_cut a) (cdepth C)) M=true).
 { eapply scoped_mono_native; [|exact (proj1 (proj2 (native_typing_scope _ _ _ HT)))].
   intro g; rewrite <- depth_push_local.
   destruct (binder_cut_shape a d Pi) as [K I]. unfold run_action; now rewrite K,I. }
 destruct (grade_assignment_preserves_scope (assignment_under a (complete_assignment C rho))
    (run_action (binder_cut a) (cdepth C)) (run_action (binder_cut a) (cdepth D)) Term M
    (grade_scoped_under _ _ _ a (complete_assignment_grade_scoped _ _ _ HC)) HM) as [U [EU HU]].
 rewrite assignment_apply_under_complete in EU by exact HS.
 unfold assignment_tm_map; now rewrite EU.
Qed.

Theorem assignment_binder_law_unconditional rho C D d role M T r :
 SealCompatibleAssignment C D rho -> Check C d (inl r) -> HasType (push_local d C) M T ->
 assignment_tm_map rho (domain_cell role d |>> M)=
 domain_cell role (assignment_domain_map rho d) |>> assignment_tm_map (assignment_binder_state rho d) M.
Proof.
 intros HR HC HM.
 assert (Hbody:assignment_apply (assignment_binder_state rho d) M=
    Some (assignment_tm_map (assignment_binder_state rho d) M)).
 { destruct d as [ds|A]; [exact (assignment_under_typed_total C D rho Stage ds M T HR HM)|exact (assignment_under_typed_total C D rho Term A M T HR HM)]. }
 pose proof (assignment_apply_structural_result _ _ _ Hbody) as Hms.
 apply assignment_raw_from_checked in Hbody.
 destruct (assignment_checked_args_to_raw _ _ _ (assignment_domain_arguments_exact rho C D d role r HR HC)) as [EA [Hlen Hargs]].
 apply assignment_tm_map_exact. unfold assignment_apply,boundary_apply.
 rewrite <- fusion_edit_exact,fusion_edit_prepend,EA. cbn [bind_opt].
 assert (EQ:fusion_path_eq (compose_action (shape_action (shape (domain_cell role d))) identity_action) (binder_cut (domain_axis d))).
 { destruct d; split; intros [[]|[]]; reflexivity. }
 rewrite (fusion_edit_path_eq rho M _ _ EQ).
 assert (EMR: fusion_edit (assignment_binder_state rho d) identity_action M = fusion_edit rho (binder_cut (domain_axis d)) M).
 { destruct d as [ds|A]; [exact (fusion_edit_under_typed C D rho Stage ds M T HR HM)|exact (fusion_edit_under_typed C D rho Term A M T HR HM)]. }
 rewrite <- EMR,Hbody. unfold checked; cbn [option_map bind_opt].
 assert (E: with_args (args (domain_cell role (assignment_domain_map rho d))) (domain_cell role d)=domain_cell role (assignment_domain_map rho d)).
 { destruct d; reflexivity. }
 rewrite E,structuralb_prepend,Hargs,Hms.
 rewrite (domain_arity (assignment_domain_map rho d) role); reflexivity.
Qed.

Theorem assignment_pi_type_law rho C D d M B :
 SealCompatibleAssignment C D rho -> HasType C M (domain_cell Pi d |>> B) ->
 assignment_tm_map rho (domain_cell Pi d |>> B)=
 domain_cell Pi (assignment_domain_map rho d) |>> assignment_tm_map (assignment_binder_state rho d) B.
Proof.
 intros HR HM.
 destruct (native_type_validity_proven _ _ _ HM) as [r HT].
 destruct (pi_formation C d B (univ r) HT) as [sd [s [HD [_ HB]]]].
 eapply assignment_binder_law_unconditional; eauto.
Qed.

Lemma assignment_pi_rank_law rho d r :
 assignment_tm_map (assignment_binder_state rho d) (lift Stage (domain_delta d) 0 (univ r))=
 lift Stage (domain_delta (assignment_domain_map rho d)) 0 (univ (assignment_stage_map rho r)).
Proof.
 destruct d as [ds|A]; cbn [domain_delta assignment_binder_state domain_axis assignment_domain_map transport_domain].
 - change (assignment_tm_map (assignment_under Stage rho) (univ (lift_stage 1 0 r))=
    univ (lift_stage 1 0 (assignment_stage_map rho r))).
   rewrite assignment_tm_map_universe.
   destruct r as [[n|[x|i]] off]; try reflexivity.
   unfold assignment_stage_map; cbn [lift_stage lift_ref base offset Nat.leb].
   replace (i+1) with (S i) by lia. rewrite assignment_under_succ.
   destruct (rho Stage (BVar i)) as [[j|[z|k]] o]; reflexivity.
 - rewrite !assignment_lift_zero,assignment_tm_map_universe.
   destruct r as [[n|[x|i]] off]; reflexivity.
Qed.

(** Exactly the two remaining local compatibility requirements. They only
    transport an existing beta-substitution equation and a cumulativity
    witness, respectively, not a typing judgment. *)
Record AssignmentResidualLaws : Prop := {
 assignment_residual_beta : forall rho C D d P M B B',
   SealCompatibleAssignment C D rho ->
   HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
   sub (domain_axis d) P 0 B=Some B' ->
   sub (domain_axis (assignment_domain_map rho d)) (assignment_tm_map rho P) 0
      (assignment_tm_map (assignment_binder_state rho d) B)=Some (assignment_tm_map rho B');
 assignment_residual_cumul : forall rho C D A B r,
   SealCompatibleAssignment C D rho -> Cumul C A B -> HasType C B (univ r) ->
   Cumul D (assignment_tm_map rho A) (assignment_tm_map rho B)
}.

Theorem assignment_transport_laws (L:AssignmentResidualLaws) :
 @TypingTransportLaws Assignment assignment_tm_map assignment_stage_map assignment_decl_map
   assignment_binder_state assignment_transport_rel.
Proof.
 constructor.
 - intros rho C D H; exact (proj1 (proj2 (proj1 H))).
 - exact assignment_push_law.
 - intros rho C D d q H HW Hs; exact (assignment_stage_check_law _ _ _ _ _ H Hs).
 - exact assignment_head_law.
 - exact assignment_tm_map_universe.
 - exact assignment_binder_law_unconditional.
 - exact assignment_pi_type_law.
 - exact assignment_app_law.
 - intros rho C D p q H Hle.
   eapply stage_action_le; [apply typed_assignment_stage_action; exact (proj1 H)|exact Hle].
 - exact assignment_pi_rank_law.
 - exact (assignment_residual_beta L).
 - exact (assignment_residual_cumul L).
 - intros rho C D mode E T r H HW HT HE. left; exists rho.
   split; [exact (seal_compatible_project_closed _ _ _ _ H)|].
   split; [eapply assignment_seal_law; eauto|reflexivity].
Qed.

Theorem seal_assignment_check_conditional (L:AssignmentResidualLaws) rho C D d q :
 SealCompatibleAssignment C D rho -> Check C d q ->
 Check D (assignment_domain_map rho d) (transport_query assignment_tm_map assignment_stage_map rho q).
Proof.
 intros HR HC. exact (@transport_check Assignment assignment_tm_map assignment_stage_map assignment_decl_map
   assignment_binder_state assignment_transport_rel (assignment_transport_laws L) C d q HC rho D HR).
Qed.

Theorem seal_assignment_typing_conditional (L:AssignmentResidualLaws) rho C D M T :
 SealCompatibleAssignment C D rho -> HasType C M T ->
 exists N U, assignment_apply rho M=Some N /\ assignment_apply rho T=Some U /\ HasType D N U.
Proof.
 intros HR HT.
 exists (assignment_tm_map rho M),(assignment_tm_map rho T).
 split; [eapply assignment_tm_map_typed; eauto|split].
 - destruct (native_type_validity_proven _ _ _ HT) as [r Htype].
   eapply assignment_tm_map_typed; eauto.
 - exact (@transport_typing Assignment assignment_tm_map assignment_stage_map assignment_decl_map
     assignment_binder_state assignment_transport_rel (assignment_transport_laws L) C M T HT rho D HR).
Qed.

Print Assumptions grade_scoped_under.
Print Assumptions assignment_binder_law_unconditional.
Print Assumptions assignment_pi_type_law.
Print Assumptions assignment_transport_laws.
Print Assumptions seal_assignment_typing_conditional.

