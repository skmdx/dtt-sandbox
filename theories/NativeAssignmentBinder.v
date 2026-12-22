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
 assignment_residual_cumul : forall rho C D M A B r,
   SealCompatibleAssignment C D rho -> HasType C M A -> Cumul C A B -> HasType C B (univ r) ->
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

(** Regression for the original, over-broad cumulative transport law:
    a raw left endpoint may mention an undeclared free key, causing the
    checked edit to fail even though its source and typed right endpoint
    are convertible. The actual typing rule provides a typed left endpoint. *)
From Stdlib Require Import ZArith.
From VTape Require Import NativeParallelDevelopment.
Module UntypedCumulativityRegression.
Definition X := var (FVar d0).
Definition z := var (FVar (d_shift d0 1)).
Definition U0 := univ (seal_cex_rank 0).
Definition malformed := mkCell (Negative Term) [] |>> U0.
Definition rho : Assignment :=
  fun a => match a as b return Ref -> AssignmentImage b with
  | Stage => fun v => mkStage (StageVar v) 0
  | Term => fun v => match v with
    | FVar x => if d_eqb x d0 then U0 else malformed
    | BVar _ => malformed
    end
  end.
Definition A := cell_apply Term z |>> domain_cell Lambda seal_cex_domain |>> X.
Definition C := seal_cex_source.
Lemma U0_has_type D : WfCtx D -> HasType D U0 seal_cex_type.
Proof.
 intro HD; apply h_head; [exact HD|].
 exists (seal_cex_rank 1); split; [|reflexivity].
 split; [split; [reflexivity|exact I]|split; [split; [reflexivity|exact I]|]].
 intros F B _; vm_compute; auto.
Qed.
Lemma rho_compatible_projection mode : TypedAssignment (project_ctx (Seal mode) C) (project_ctx (Seal mode) C) rho.
Proof.
 assert (HW : WfCtx (project_ctx (Seal mode) C)) by (apply native_project_wf,seal_cex_source_wf).
 split; [exact HW|split; [exact HW|]].
 intros a v d E. destruct mode as [[s t]|]; try destruct s,t;
 destruct a,v as [x|i]; try destruct i;
 cbn [C seal_cex_source seal_cex_empty seal_cex_domain push_free pad_ctx pad_layer emp_ctx append_free project_ctx project_layer seal_mask declared_lookup declared_layer lookup_free lookup_local stages terms free_decls local_decls] in E;
 try discriminate;
 try (change ((if d_eqb x d0 then Some seal_cex_type else None)=Some d) in E;
 destruct (d_eqb x d0) eqn:Ex; inversion E; subst d;
 exists seal_cex_type; split; [reflexivity|cbn [rho]; rewrite Ex; apply U0_has_type; exact HW]).
Qed.
Lemma rho_compatible : SealCompatibleAssignment C C rho.
Proof.
 split; [change (TypedAssignment (project_ctx (Seal (Some (true,true))) C) (project_ctx (Seal (Some (true,true))) C) rho); apply rho_compatible_projection|apply rho_compatible_projection].
Qed.
Lemma X_typed : HasType C X seal_cex_type.
Proof. apply h_head; [apply seal_cex_source_wf|vm_compute; split; [auto|reflexivity]]. Qed.
Lemma A_raw : raw_wf A.
Proof. exists 0,0; reflexivity. Qed.
Lemma X_raw : raw_wf X.
Proof. exists 0,0; reflexivity. Qed.
Lemma A_step : Step A X.
Proof.
 unfold A.
 eapply (step_cell (Negative Term) [z] [z] _ _ X).
 - reflexivity.
 - split; [exists 0,0; reflexivity|split].
   + constructor; [exists 0,0; reflexivity|constructor].
   + discriminate.
 - constructor; [apply step_leaf|constructor].
 - apply raw_wf_reflexive_native; exists 0,0; reflexivity.
 - right; right; exists Term,z,z,X; repeat split; reflexivity || discriminate.
Qed.
Lemma A_steps : Steps A X.
Proof. eapply steps_next; [apply A_step|constructor]. Qed.
Lemma source_cumul : Cumul C A X.
Proof. left; split; [apply A_raw|split; [apply X_raw|exists X; split; [apply X_raw|split; [apply A_steps|constructor]]]]. Qed.
Lemma X_step N : Step X N -> N=X.
Proof.
 intro H; inversion H; try reflexivity. destruct m; discriminate.
Qed.
Lemma X_steps_aux M N : Steps M N -> M=X -> N=X.
Proof. induction 1; intro E; [exact E|subst t; apply IHSteps; now apply X_step]. Qed.
Lemma X_steps N : Steps X N -> N = X.
Proof. intro H; eapply X_steps_aux; [exact H|reflexivity]. Qed.
Lemma A_not_universe s : ~ Conv A (univ s).
Proof.
 intros [_ [_ [w [_ [H HU]]]]].
 apply steps_universe in HU; subst w.
 destruct (native_raw_confluence _ _ _ A_raw A_steps H) as [v [HX Hv]].
 apply X_steps in HX; apply steps_universe in Hv; rewrite HX in Hv; discriminate.
Qed.
Lemma target_not_cumul : ~ Cumul C (assignment_tm_map rho A) (assignment_tm_map rho X).
Proof.
 change (~ Cumul C A U0).
 intros [H|[s [t [H _]]]]; [exact (A_not_universe _ H)|exact (A_not_universe _ H)].
Qed.
Theorem untyped_left_cumul_transport_false :
 ~ (forall rho C D A B r,
   SealCompatibleAssignment C D rho -> Cumul C A B -> HasType C B (univ r) ->
   Cumul D (assignment_tm_map rho A) (assignment_tm_map rho B)).
Proof.
 intro L; apply target_not_cumul.
 eapply L; [apply rho_compatible|apply source_cumul|apply X_typed].
Qed.
End UntypedCumulativityRegression.
Print Assumptions UntypedCumulativityRegression.untyped_left_cumul_transport_false.

(** Grade-safe interchange of simultaneous assignment and binder section. *)
Lemma binder_cut_add_depth_at a x k :
 run_action (binder_cut a) x k = add_depth a 1 x k.
Proof.
 destruct a,k as [[]|[]]; unfold run_action,binder_cut,initial_cut,add_depth;
 cbn [keep increment bit axis_eqb scope_axis_eqb]; lia.
Qed.

Lemma grade_assignment_image_structural x y rho a v :
 GradeScopedAssignment x y rho -> ref_scoped a x v=true ->
 structuralb (image_as_tm a (rho a v))=true.
Proof. intros HR H; eapply scoped_structural; exact (HR a v H). Qed.

Lemma assignment_beta_compose_lift_cancel a b rho (U:AssignmentImage a) v w :
 assignment_under a rho b v=lift_assignment_element a b (rho b w) ->
 structuralb (image_as_tm b (rho b w))=true ->
 assignment_compose (assignment_under a rho) (assignment_extend a assignment_identity U) b v = rho b w.
Proof.
 intros E HS. apply assignment_compose_image_exact.
 rewrite E,lift_assignment_element_exact,assignment_extend_identity_sub.
 now apply native_sub_lift_cancel_direct.
Qed.

Lemma assignment_beta_compose_old a b rho (u U:AssignmentImage a) v w :
 assignment_extend a assignment_identity u b v=reference_element b w ->
 assignment_under a rho b v=lift_assignment_element a b (rho b w) ->
 structuralb (image_as_tm b (rho b w))=true ->
 assignment_compose (assignment_under a rho) (assignment_extend a assignment_identity U) b v =
 assignment_compose (assignment_extend a assignment_identity u) rho b v.
Proof.
 intros E F HS. rewrite (assignment_compose_reference _ _ _ _ _ E HS).
 now apply assignment_beta_compose_lift_cancel.
Qed.

Lemma grade_assignment_beta_composed_images x y rho a (u U:AssignmentImage a) :
 GradeScopedAssignment x y rho ->
 structuralb (image_as_tm a U)=true ->
 assignment_apply rho (image_as_tm a u)=Some (image_as_tm a U) ->
 forall b v, ref_scoped b (run_action (binder_cut a) x) v=true ->
 assignment_compose (assignment_under a rho) (assignment_extend a assignment_identity U) b v =
 assignment_compose (assignment_extend a assignment_identity u) rho b v.
Proof.
 intros HR HU E b [z|[|i]] HS.
 - eapply assignment_beta_compose_old with (w:=FVar z).
   + destruct a,b; reflexivity.
   + apply assignment_under_free.
   + eapply grade_assignment_image_structural; [exact HR|].
     now rewrite binder_cut_ref_free in HS.
 - destruct (axis_eqb a b) eqn:K.
   + assert (a=b) by (destruct a,b; try discriminate; reflexivity). subst b.
     transitivity U.
     * destruct a; eapply assignment_compose_reference with (w:=BVar 0); [reflexivity|exact HU|reflexivity|exact HU].
     * symmetry. apply assignment_compose_image_exact.
       destruct a; exact E.
   + assert (NE:a<>b) by (intro F; subst; destruct b; discriminate).
     eapply assignment_beta_compose_old with (w:=BVar 0).
     * destruct a,b; try contradiction; reflexivity.
     * now apply assignment_under_other.
     * eapply grade_assignment_image_structural; [exact HR|].
       now rewrite binder_cut_ref_other in HS by exact NE.
 - destruct (axis_eqb a b) eqn:K.
   + assert (a=b) by (destruct a,b; try discriminate; reflexivity). subst b.
     eapply assignment_beta_compose_old with (w:=BVar i).
     * destruct a; reflexivity.
     * apply assignment_under_succ.
     * eapply grade_assignment_image_structural; [exact HR|].
       now apply binder_cut_ref_old_same in HS.
   + assert (NE:a<>b) by (intro F; subst; destruct b; discriminate).
     eapply assignment_beta_compose_old with (w:=BVar (S i)).
     * destruct a,b; try contradiction; reflexivity.
     * now apply assignment_under_other.
     * eapply grade_assignment_image_structural; [exact HR|].
       now rewrite binder_cut_ref_other in HS by exact NE.
Qed.

Lemma grade_assignment_binder_section x a (u:AssignmentImage a) :
 scoped a x (image_as_tm a u)=true ->
 GradeScopedAssignment (run_action (binder_cut a) x) x (assignment_extend a assignment_identity u).
Proof.
 intros H b v Hv. apply (grade_assignment_section x a u H b v).
 destruct v; cbn [ref_scoped] in *; now rewrite <- binder_cut_add_depth_at.
Qed.

Theorem grade_assignment_beta_exchange x y rho a (u U:AssignmentImage a) b M :
 GradeScopedAssignment x y rho ->
 scoped a x (image_as_tm a u)=true ->
 assignment_apply rho (image_as_tm a u)=Some (image_as_tm a U) ->
 scoped b (run_action (binder_cut a) x) M=true ->
 bind_opt (assignment_apply (assignment_under a rho) M) (sub a (image_as_tm a U) 0) =
 bind_opt (sub a (image_as_tm a u) 0 M) (assignment_apply rho).
Proof.
 intros HR Hu E HM.
 assert (HU:scoped a y (image_as_tm a U)=true).
 { destruct (grade_assignment_preserves_scope _ _ _ _ _ HR Hu) as [W [EW HW]].
   rewrite E in EW; inversion EW; now subst W. }
 transitivity (assignment_apply (assignment_compose (assignment_under a rho)
       (assignment_extend a assignment_identity U)) M).
 - rewrite <- (grade_assignment_fusion _ _ _
      (assignment_under a rho) (assignment_extend a assignment_identity U) b M
      (grade_scoped_under _ _ _ a HR) (grade_assignment_binder_section y a U HU) HM).
   destruct (assignment_apply (assignment_under a rho) M); cbn [bind_opt];
   [symmetry; apply assignment_extend_identity_sub|reflexivity].
 - rewrite (assignment_apply_scoped_agree _ _ _ _ _ HM
     (grade_assignment_beta_composed_images x y rho a u U HR (scoped_structural _ _ _ HU) E)).
   rewrite <- (grade_assignment_fusion _ _ _
      (assignment_extend a assignment_identity u) rho b M
      (grade_assignment_binder_section x a u Hu) HR HM).
   now rewrite assignment_extend_identity_sub.
Qed.

Print Assumptions grade_assignment_beta_exchange.

Lemma assignment_apply_complete_supported C rho M :
 FreeSupported C M ->
 assignment_apply (complete_assignment C rho) M=assignment_apply rho M.
Proof.
 intro HS; unfold assignment_apply,boundary_apply.
 now rewrite complete_assignment_raw.
Qed.

Lemma assignment_checked_image C d P :
 Check C d (inr P) ->
 exists u:AssignmentImage (domain_axis d),
   P=image_as_tm (domain_axis d) u /\ scoped (domain_axis d) (cdepth C) P=true.
Proof.
 intro HP.
 pose proof (proj1 (proj2 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped
                  native_sub_stage_scoped native_sub_term_scoped)) C d (inr P) HP) as HPs.
 destruct HPs as [_ [_ HPs]].
 destruct d; cbn [domain_axis] in *.
 - destruct (scoped_stage_atom_shape _ _ HPs) as [u [Eu _]].
   exists u; split; assumption.
 - exists P; split; [reflexivity|exact HPs].
Qed.

Lemma assignment_mapped_image rho x y a (u:AssignmentImage a) :
 GradeScopedAssignment x y rho ->
 scoped a x (image_as_tm a u)=true ->
 exists U:AssignmentImage a,
   assignment_apply rho (image_as_tm a u)=Some (image_as_tm a U).
Proof.
 intros HR Hu.
 destruct (grade_assignment_preserves_scope _ _ _ _ _ HR Hu) as [Q [EQ HQ]].
 destruct a.
 - destruct (scoped_stage_atom_shape _ _ HQ) as [s [-> _]].
   exists s; exact EQ.
 - exists Q; exact EQ.
Qed.

Theorem seal_assignment_beta_law rho C D d P M B B' :
 SealCompatibleAssignment C D rho ->
 HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
 sub (domain_axis d) P 0 B=Some B' ->
 sub (domain_axis (assignment_domain_map rho d)) (assignment_tm_map rho P) 0
      (assignment_tm_map (assignment_binder_state rho d) B)=Some (assignment_tm_map rho B').
Proof.
 intros HR HM HP E.
 destruct (native_type_validity_proven _ _ _ HM) as [r HT].
 destruct (pi_formation C d B (univ r) HT) as [sd [s [HD [_ HB]]]].
 pose proof (h_elim C d P M B B' HM HP E) as HApp.
 destruct (native_type_validity_proven _ _ _ HApp) as [r' HB'].
 assert (HS_P:FreeSupported C P) by (exact (proj1 typing_free_support_mutual C d (inr P) HP)).
 assert (HS_B:FreeSupported C B).
 { eapply free_supported_mono; [apply free_declared_local|exact (typed_free_support _ _ _ HB)]. }
 assert (HS_Body:scoped Term (run_action (binder_cut (domain_axis d)) (cdepth C)) B=true).
 { eapply scoped_mono_native; [|exact (proj1 (proj2 (native_typing_scope _ _ _ HB)))].
   intro k; rewrite <- depth_push_local. destruct d; destruct k as [[]|[]]; reflexivity. }
 pose proof (complete_assignment_grade_scoped _ _ _ HR) as HG.
 destruct (assignment_checked_image _ _ _ HP) as [u [Eu Hsu]].
 rewrite Eu in Hsu.
 destruct (assignment_mapped_image _ _ _ _ u HG Hsu) as [U EU].
 pose proof (grade_assignment_beta_exchange _ _ _ _ u U Term B HG Hsu EU HS_Body) as Hbeta.
 rewrite <- Eu in Hbeta,EU.
 rewrite E in Hbeta; cbn [bind_opt] in Hbeta.
 rewrite assignment_apply_complete_supported in EU by exact HS_P.
 rewrite assignment_apply_under_complete in Hbeta by exact HS_B.
 rewrite (complete_assignment_typed _ _ _ _ HB') in Hbeta.
 assert (EB : assignment_apply (assignment_binder_state rho d) B =
            Some (assignment_tm_map (assignment_binder_state rho d) B)).
 { destruct d; eapply assignment_under_typed_total; eauto. }
 assert (EB' : assignment_apply rho B'=Some (assignment_tm_map rho B')) by (eapply assignment_tm_map_typed; eauto).
 change (assignment_apply (assignment_binder_state rho d) B) with
   (assignment_apply (assignment_under (domain_axis d) rho) B) in EB.
 rewrite EB, EB' in Hbeta; cbn [bind_opt] in Hbeta.
 assert (Eax : domain_axis (assignment_domain_map rho d)=domain_axis d) by (destruct d; reflexivity).
 rewrite Eax,(assignment_tm_map_exact _ _ _ EU).
 exact Hbeta.
Qed.

Print Assumptions seal_assignment_beta_law.

(** Parallel reduction and conversion commute with every grade-safe assignment. *)
From VTape Require Import NativeCanonicity.
Definition reduction_under sh rho :=
  match sh with Positive b _ => assignment_under (binder_axis b) rho | _ => rho end.

Lemma reduction_positive_depth bin r x i :
 run_action (shape_action (Positive bin r)) x i =
 run_action (binder_cut (binder_axis bin)) x i.
Proof. destruct bin; destruct i as [[]|[]]; reflexivity. Qed.

Lemma reduction_grade_depth_mono rho x y X Y :
 depth_le X x -> depth_le y Y -> GradeScopedAssignment x y rho ->
 GradeScopedAssignment X Y rho.
Proof.
 intros HX HY HR a v Hv.
 assert (Hvx : ref_scoped a x v=true) by (apply (ref_scoped_mono _ _ _ _ HX Hv)).
 specialize (HR _ _ Hvx).
 eapply scoped_mono_native; [|exact HR]. intros k; unfold grade_depth; destruct (below k (reference_grade a v)); auto.
Qed.

Lemma reduction_grade_under rho x y sh :
 GradeScopedAssignment x y rho ->
 GradeScopedAssignment (run_action (shape_action sh) x) (run_action (shape_action sh) y) (reduction_under sh rho).
Proof.
 intros HR; destruct sh as [m|bin r|a].
 - apply grade_assignment_restrict; exact HR.
 - cbn [reduction_under]. eapply reduction_grade_depth_mono; [| |apply grade_scoped_under; exact HR].
   + intro i; rewrite reduction_positive_depth; lia.
   + intro i; rewrite reduction_positive_depth; lia.
 - cbn [reduction_under]. eapply reduction_grade_depth_mono; [| |exact HR].
   + intro i; rewrite negative_action_depth_eq; lia.
   + intro i; rewrite negative_action_depth_eq; lia.
Qed.

Lemma reduction_assignment_total rho x y b M :
 GradeScopedAssignment x y rho -> scoped b x M=true ->
 assignment_apply rho M=Some (assignment_tm_map rho M) /\ scoped b y (assignment_tm_map rho M)=true.
Proof.
 intros HR HM. destruct (grade_assignment_preserves_scope _ _ _ _ _ HR HM) as [U [E H]].
 unfold assignment_tm_map; now rewrite E.
Qed.

Lemma reduction_tail_raw rho x y sh M :
 GradeScopedAssignment x y rho ->
 scoped Term (run_action (shape_action sh) x) M=true ->
 fusion_edit rho (compose_action (shape_action sh) identity_action) M =
 fusion_edit (reduction_under sh rho) identity_action M.
Proof.
 intros HR HM; destruct sh as [mode|bin r|a]; cbn [reduction_under].
 - rewrite (fusion_edit_path_eq rho M _ (compose_action identity_action (seal_action mode))).
   + apply fusion_edit_projected with (x:=x) (b:=Term); [apply grade_identity_path|].
     eapply scoped_mono_native; [|exact HM]; intro i; rewrite run_identity; reflexivity.
   + split; intros i; cbn [compose_action keep increment identity_action seal_action shape_action]; rewrite ?andb_true_r,?Nat.mul_0_r,?Nat.add_0_r; reflexivity.
 - rewrite (fusion_edit_path_eq rho M _ (compose_action identity_action (binder_cut (binder_axis bin)))).
   + symmetry. eapply fusion_edit_under with (x:=x) (y:=y) (b:=Term); eauto using grade_identity_path.
     eapply scoped_mono_native; [|exact HM]; intro i; rewrite run_identity,reduction_positive_depth; lia.
   + destruct bin; split; intros [[]|[]]; reflexivity.
 - apply fusion_edit_path_eq. destruct a; split; intros [[]|[]]; reflexivity.
Qed.

Lemma reduction_cell_map rho x y sh xs M :
 GradeScopedAssignment x y rho -> scoped Term x (mkCell sh xs |>> M)=true ->
 assignment_tm_map rho (mkCell sh xs |>> M) =
 mkCell sh (map (assignment_tm_map rho) xs) |>> assignment_tm_map (reduction_under sh rho) M.
Proof.
 intros HR HS. rewrite scoped_prepend in HS. cbn [shape args] in HS.
 apply andb_true_iff in HS as [H HM]; apply andb_true_iff in H as [Harity Hxs].
 pose proof (reduction_grade_under _ _ _ sh HR) as Hunder.
 destruct (reduction_assignment_total _ _ _ _ _ Hunder HM) as [Em Hm].
 apply assignment_raw_from_checked in Em.
 assert (Exs : map_opt (fusion_edit rho identity_action) xs=Some (map (assignment_tm_map rho) xs)).
 { apply map_opt_map_some,Forall_forall; intros u Hu.
   apply assignment_raw_from_checked.
   apply forallb_forall with (x:=u) in Hxs; auto.
   exact (proj1 (reduction_assignment_total _ _ _ _ _ HR Hxs)). }
 assert (Hstr:forallb structuralb (map (assignment_tm_map rho) xs)=true).
 { apply forallb_forall; intros u Hu. apply in_map_iff in Hu as [v [<- Hv]].
   apply forallb_forall with (x:=v) in Hxs; auto.
   exact (scoped_structural _ _ _ (proj2 (reduction_assignment_total _ _ _ _ _ HR Hxs))). }
 apply assignment_tm_map_exact.
 unfold assignment_apply,boundary_apply; rewrite <- fusion_edit_exact,fusion_edit_prepend.
 cbn [args shape]; rewrite Exs. cbn [bind_opt].
 rewrite (reduction_tail_raw _ _ _ _ _ HR HM),Em.
 unfold checked; cbn [option_map bind_opt with_args].
 rewrite structuralb_prepend. cbn [with_args shape args]. rewrite length_map,Harity,Hstr,(scoped_structural _ _ _ Hm). reflexivity.
Qed.

Lemma reduction_peel_map rho x y a M B :
 GradeScopedAssignment x y rho -> scoped Term x M=true ->
 peel a M=Some B ->
 peel a (assignment_tm_map rho M)=Some (assignment_tm_map (assignment_under a rho) B).
Proof.
 revert rho x y B. induction M as [h|c M Ha IH] using tape_ind; intros rho x y B HR HM E; [discriminate|].
 destruct c as [sh xs]. rewrite (reduction_cell_map _ _ _ _ _ _ HR HM).
 rewrite scoped_prepend in HM. apply andb_true_iff in HM as [_ HM].
 rewrite !peel_prepend in *; cbn [shape] in *.
 destruct sh as [mode|bin r|b]; try discriminate.
 - cbn [reduction_under]. eapply IH; [apply grade_assignment_restrict; exact HR|exact HM|exact E].
 - destruct r; try discriminate. destruct (axis_eqb a (binder_axis bin)) eqn:Ea; try discriminate.
   assert (Eaxis:a=binder_axis bin) by (destruct a,bin; try discriminate; reflexivity).
   inversion E; subst B a; reflexivity.
Qed.

Lemma reduction_map_args_scope rho x y b xs :
 GradeScopedAssignment x y rho -> forallb (scoped b x) xs=true ->
 forallb (scoped b y) (map (assignment_tm_map rho) xs)=true.
Proof.
 intros HR Hs; apply forallb_forall; intros u Hu.
 apply in_map_iff in Hu as [v [<- Hv]].
 apply forallb_forall with (x:=v) in Hs; auto.
 exact (proj2 (reduction_assignment_total _ _ _ _ _ HR Hs)).
Qed.

Lemma reduction_args_scope_preserve xs ys : Forall2 Step xs ys ->
 forall b x, forallb (scoped b x) xs=true -> forallb (scoped b x) ys=true.
Proof.
 intro H; apply scoped_args_step_preserve.
 induction H; constructor; eauto using native_step_scope_direct.
Qed.

Lemma reduction_args_steps rho x y b xs ys :
 GradeScopedAssignment x y rho -> free_small y ->
 Forall2 (fun M N => forall rho x y b, GradeScopedAssignment x y rho -> free_small y ->
   scoped b x M=true -> Step (assignment_tm_map rho M) (assignment_tm_map rho N)) xs ys ->
 forallb (scoped b x) xs=true ->
 Forall2 Step (map (assignment_tm_map rho) xs) (map (assignment_tm_map rho) ys).
Proof.
 intros HR HY H; induction H; cbn [map forallb]; intro HS; [constructor|].
 apply andb_true_iff in HS as [Hs Hxs]; constructor; eauto.
Qed.

Theorem grade_assignment_step :
 forall rho x y b M N, GradeScopedAssignment x y rho -> free_small y ->
 scoped b x M=true -> Step M N ->
 Step (assignment_tm_map rho M) (assignment_tm_map rho N).
Proof.
 intros rho x y b M N HR HY HS Hstep. revert rho x y b HR HY HS.
 induction Hstep as [hd|sh xs ys M N out Ha Hside Hargs IHargs Hstep IH Hr] using Step_ind_full;
   intros rho x y b HR HY HS.
 - apply (scoped_reflexive_native _ b y HY (proj2 (reduction_assignment_total _ _ _ _ _ HR HS))).
 - destruct b; [destruct M; discriminate|].
   rewrite (reduction_cell_map _ _ _ _ _ _ HR HS).
   rewrite scoped_prepend in HS. cbn [shape args] in HS.
   apply andb_true_iff in HS as [HC HM]; apply andb_true_iff in HC as [_ Hxs].
   pose proof (reduction_grade_under _ _ _ sh HR) as Hunder.
   pose proof (free_small_action sh y HY) as Hsmall.
   pose proof (IH _ _ _ Term Hunder Hsmall HM) as Htail.
   pose proof (reduction_args_steps rho x y _ _ _ HR HY IHargs Hxs) as Hargstep.
   pose proof (reduction_map_args_scope _ _ _ _ _ HR Hxs) as Hxmap.
   pose proof (proj2 (reduction_assignment_total _ _ _ _ _ Hunder HM)) as Hmmap.
   pose proof (native_step_scope_direct _ _ Hstep _ _ HM) as HN.
   assert (Hys:forallb (scoped (argument_sort sh) x) ys=true).
   { eapply reduction_args_scope_preserve; eauto. }
   eapply (step_cell sh (map (assignment_tm_map rho) xs) (map (assignment_tm_map rho) ys)
     (assignment_tm_map (reduction_under sh rho) M) (assignment_tm_map (reduction_under sh rho) N)).
   + rewrite length_map; exact Ha.
   + assert (Hsc : scoped Term y (mkCell sh (map (assignment_tm_map rho) xs) |>> assignment_tm_map (reduction_under sh rho) M)=true).
     { rewrite scoped_prepend; cbn [shape args]; rewrite length_map,Ha,Hxmap,Hmmap; reflexivity. }
     exact (proj2 (scoped_cell_side_native _ _ _ HY Hsc)).
   + exact Hargstep.
   + exact Htail.
   + destruct Hr as [->|[[Hseal ->]|[a [p [q [B [Hsh [Hxs' [Hys' [Hpeel0 [Hpeel Hsub]]]]]]]]]]].
     * left; rewrite (reduction_cell_map _ x y _ _ _ HR); [reflexivity|].
       rewrite scoped_prepend; cbn [shape args]; rewrite <- (scoped_step_length _ _ Hargs),Ha,Hys,HN; reflexivity.
     * destruct sh as [mode|bin r|ax]; try discriminate. right; left; split; reflexivity.
     * subst sh xs ys. cbn [map reduction_under] in *.
       assert (Hm : scoped Term x M=true).
       { eapply scoped_mono_native; [|exact HM]. intro i; rewrite negative_action_depth_eq; lia. }
       assert (Hn : scoped Term x N=true).
       { eapply scoped_mono_native; [|exact HN]. intro i; rewrite negative_action_depth_eq; lia. }
       assert (Hq : scoped a x q=true).
       { cbn [forallb] in Hys. rewrite andb_true_r in Hys. destruct a; exact Hys. }
       destruct (peel a M) as [B0|] eqn:E0; [|contradiction].
       pose proof (reduction_peel_map _ _ _ _ _ _ HR Hm E0) as Emap0.
       pose proof (reduction_peel_map _ _ _ _ _ _ HR Hn Hpeel) as Emap.
       right; right; exists a,(assignment_tm_map rho p),(assignment_tm_map rho q),
          (assignment_tm_map (assignment_under a rho) B).
       repeat split; auto; [congruence|].
       assert (HB : scoped Term (run_action (binder_cut a) x) B=true).
       { eapply scoped_mono_native; [|eapply scoped_peel_native; eauto].
         intro i; rewrite binder_cut_add_depth_at; lia. }
       pose proof (grade_scoped_under _ _ _ a HR) as Hbunder.
       destruct (reduction_assignment_total _ _ _ _ _ Hbunder HB) as [EB HBmap].
       destruct (reduction_assignment_total _ _ _ _ _ HR Hq) as [Eq Hqmap].
       assert (Ho:scoped Term x out=true).
       { eapply native_sub_scope_zero; [exact Hq| |exact Hsub].
         eapply scoped_mono_native; [|exact HB]; intro i; rewrite binder_cut_add_depth_at; lia. }
       destruct (reduction_assignment_total _ _ _ _ _ HR Ho) as [Eout Hout].
       destruct a.
       -- destruct (scoped_stage_atom_shape _ _ Hq) as [u [Eu _]].
          destruct (scoped_stage_atom_shape _ _ Hqmap) as [U [EU _]].
          assert (Eq':assignment_apply rho (image_as_tm Stage u)=Some (image_as_tm Stage U)) by (cbn [image_as_tm]; rewrite <- Eu,<- EU; exact Eq).
          assert (Hq':scoped Stage x (image_as_tm Stage u)=true) by (cbn [image_as_tm]; rewrite <- Eu; exact Hq).
          pose proof (grade_assignment_beta_exchange _ _ _ Stage u U Term B HR Hq' Eq' HB) as E.
          cbn [image_as_tm] in E. rewrite <- Eu,<- EU,EB,Hsub in E. cbn [bind_opt] in E. rewrite Eout in E. exact E.
       -- pose proof (grade_assignment_beta_exchange _ _ _ Term q (assignment_tm_map rho q) Term B HR Hq Eq HB) as E.
          cbn [image_as_tm] in E. rewrite EB,Hsub in E. cbn [bind_opt] in E. rewrite Eout in E. exact E.
Qed.

Print Assumptions grade_assignment_step.

(** Completion has the same meaning for each declared well-formed stage. *)
Lemma complete_assignment_stage_map C rho s :
  StageWf C s ->
  assignment_stage_map (complete_assignment C rho) s = assignment_stage_map rho s.
Proof.
  destruct s as [[n|[x|i]] k]; intro H; [reflexivity| |reflexivity].
  destruct H as [_ [d [_ HD]]].
  cbn [assignment_stage_map base offset].
  rewrite (complete_assignment_declared C rho Stage (FVar x) d HD).
  reflexivity.
Qed.

Lemma complete_assignment_tm_map C rho M T :
  HasType C M T ->
  assignment_tm_map (complete_assignment C rho) M = assignment_tm_map rho M.
Proof. intro H; unfold assignment_tm_map; now rewrite (complete_assignment_typed C rho M T H). Qed.

Lemma grade_assignment_tm_map_scoped rho x y b M :
  GradeScopedAssignment x y rho -> scoped b x M=true ->
  scoped b y (assignment_tm_map rho M)=true.
Proof.
  intros HR HM.
  destruct (grade_assignment_preserves_scope rho x y b M HR HM) as [N [EN HN]].
  now rewrite (assignment_tm_map_exact rho M N EN).
Qed.

 Lemma grade_assignment_steps rho x y b M N :
  GradeScopedAssignment x y rho -> free_small y ->
  scoped b x M=true -> Steps M N ->
  Steps (assignment_tm_map rho M) (assignment_tm_map rho N).
 Proof.
   intros HR Hy HM HS; revert HM; induction HS; intro HM.
   - constructor.
   - eapply steps_next.
     + eapply grade_assignment_step; eauto.
     + apply IHHS. eapply native_step_scope_direct; eauto.
 Qed.

 Lemma grade_assignment_conv rho x y M N :
  GradeScopedAssignment x y rho -> free_small y ->
  scoped Term x M=true -> scoped Term x N=true ->
  Conv M N -> Conv (assignment_tm_map rho M) (assignment_tm_map rho N).
 Proof.
   intros HR Hy HM HN [_ [_ [W [_ [HMW HNW]]]]].
   assert (HW : scoped Term x W=true)
     by (eapply native_parallel_steps_scoped; eauto).
   split; [eapply scoped_to_raw; [exact Hy|eapply grade_assignment_tm_map_scoped; eauto]|].
   split; [eapply scoped_to_raw; [exact Hy|eapply grade_assignment_tm_map_scoped; eauto]|].
   exists (assignment_tm_map rho W); split.
   - eapply scoped_to_raw; [exact Hy|eapply grade_assignment_tm_map_scoped; eauto].
   - split; eapply grade_assignment_steps; eauto.
 Qed.

 Theorem assignment_cumul_typed rho C D M A B r :
   SealCompatibleAssignment C D rho -> HasType C M A ->
   Cumul C A B -> HasType C B (univ r) ->
   Cumul D (assignment_tm_map rho A) (assignment_tm_map rho B).
 Proof.
   intros HR HM HC HB.
   destruct (native_type_validity_proven C M A HM) as [s HA].
   pose proof (complete_assignment_grade_scoped C D rho HR) as Hg.
   pose proof (proj1 (proj2 (native_typing_scope _ _ _ HA))) as HAs.
   pose proof (proj1 (proj2 (native_typing_scope _ _ _ HB))) as HBs.
   rewrite <- (complete_assignment_tm_map C rho A (univ s) HA).
   rewrite <- (complete_assignment_tm_map C rho B (univ r) HB).
   destruct HC as [HC | [p [q [HAp [Hpq HqB]]]]].
   - left; eapply grade_assignment_conv; eauto using cdepth_small.
   - assert (Hp : scoped Term (cdepth C) (univ p)=true).
     { exact (stage_wf_scope C p (proj1 Hpq)). }
     assert (Hq : scoped Term (cdepth C) (univ q)=true).
     { exact (stage_wf_scope C q (proj1 (proj2 Hpq))). }
     pose proof (grade_assignment_conv _ _ _ _ _ Hg (cdepth_small D) HAs Hp HAp) as H1.
     pose proof (grade_assignment_conv _ _ _ _ _ Hg (cdepth_small D) Hq HBs HqB) as H2.
     rewrite assignment_tm_map_universe, (complete_assignment_stage_map C rho p (proj1 Hpq)) in H1.
     rewrite assignment_tm_map_universe, (complete_assignment_stage_map C rho q (proj1 (proj2 Hpq))) in H2.
     right; exists (assignment_stage_map rho p), (assignment_stage_map rho q).
     split; [exact H1|split; [|exact H2]].
     eapply stage_action_le; [apply typed_assignment_stage_action; exact (proj1 HR)|exact Hpq].
 Qed.

Print Assumptions assignment_cumul_typed.

(** The common typing transport now has both local laws as theorems. *)
Theorem assignment_residual_laws_proven : AssignmentResidualLaws.
Proof.
 constructor.
 - exact seal_assignment_beta_law.
 - exact assignment_cumul_typed.
Qed.

Theorem seal_assignment_typing rho C D M T :
 SealCompatibleAssignment C D rho -> HasType C M T ->
 exists N U, assignment_apply rho M=Some N /\ assignment_apply rho T=Some U /\ HasType D N U.
Proof. exact (seal_assignment_typing_conditional assignment_residual_laws_proven rho C D M T). Qed.

Theorem seal_assignment_check rho C D d q :
 SealCompatibleAssignment C D rho -> Check C d q ->
 Check D (assignment_domain_map rho d) (transport_query assignment_tm_map assignment_stage_map rho q).
Proof. exact (seal_assignment_check_conditional assignment_residual_laws_proven rho C D d q). Qed.

Corollary seal_assignment_typing_map rho C D M T :
 SealCompatibleAssignment C D rho -> HasType C M T ->
 HasType D (assignment_tm_map rho M) (assignment_tm_map rho T).
Proof.
 intros HR HT.
 destruct (seal_assignment_typing rho C D M T HR HT) as [N [U [EM [ET H]]]].
 now rewrite (assignment_tm_map_exact _ _ _ EM), (assignment_tm_map_exact _ _ _ ET).
Qed.

Print Assumptions assignment_residual_laws_proven.
Print Assumptions seal_assignment_typing.
Print Assumptions seal_assignment_check.
Print Assumptions seal_assignment_typing_map.
