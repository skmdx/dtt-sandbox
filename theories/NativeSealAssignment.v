(** * Compatibility of pointwise typed assignments with visibility.

    A typing proof for every image in the ambient target is not enough:
    a seal may erase declarations used by an image. The restricted
    condition is stated over the existing five proper visibility masks
    in addition to the full (unrestricted) assignment. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From VTape Require Import AlgebraicKernel NativeMembership NativeTypedAssignment
  NativeComprehension NativeTypingScope NativeTypingScopeTransfer
  NativeContextProjection NativeScopePath.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition SealCompatibleAssignment C D rho : Prop :=
  TypedAssignment C D rho /\
  forall mode, TypedAssignment (project_ctx (Seal mode) C) (project_ctx (Seal mode) D) rho.

Lemma seal_compatible_typed C D rho :
  SealCompatibleAssignment C D rho -> TypedAssignment C D rho.
Proof. intros [H _]; exact H. Qed.
Lemma seal_compatible_project C D rho mode :
  SealCompatibleAssignment C D rho ->
  TypedAssignment (project_ctx (Seal mode) C) (project_ctx (Seal mode) D) rho.
Proof. intros [_ H]; apply H. Qed.
Lemma seal_compatible_identity C :
  WfCtx C -> SealCompatibleAssignment C C assignment_identity.
Proof.
  intro H; split; [now apply typed_assignment_identity|].
  intros mode; apply typed_assignment_identity,native_project_wf,H.
Qed.
Lemma seal_compatible_project_closed C D rho mode :
  SealCompatibleAssignment C D rho ->
  SealCompatibleAssignment (project_ctx (Seal mode) C)
                           (project_ctx (Seal mode) D) rho.
Proof.
  intros [_ H]; split; [apply H|].
  intro n; rewrite !seal_projection_compose; apply H.
Qed.
Theorem seal_compatible_pointwise C D rho sigma :
  assignment_eq rho sigma -> SealCompatibleAssignment C D rho ->
  SealCompatibleAssignment C D sigma.
Proof.
  intros E [H L]; split; eauto using typed_assignment_pointwise.
Qed.
Lemma seal_meet_comm m n : meet_seal m n = meet_seal n m.
Proof. apply seal_ext; intro a; rewrite !seal_mask_meet, andb_comm; reflexivity. Qed.
Theorem seal_compatible_restriction_inclusion C mode :
  WfCtx C ->
  SealCompatibleAssignment (project_ctx (Seal mode) C) C assignment_identity.
Proof.
  intro H; split; [now apply typed_assignment_restriction_inclusion|].
  intro n; rewrite seal_projection_compose, (seal_meet_comm n mode), <- seal_projection_compose.
  apply typed_assignment_restriction_inclusion,native_project_wf,H.
Qed.

(** A small actual counterexample: the free term reference is retained
    by a seal, but its supplied local image is no longer in scope. *)
Definition seal_cex_empty := emp_ctx d0 d0.
Definition seal_cex_rank n := mkStage (Ordinal 0) n.
Definition seal_cex_type := univ (seal_cex_rank 1).
Definition seal_cex_domain := TermDomain seal_cex_type.
Definition seal_cex_source := pad_ctx 0 0 (push_free seal_cex_domain seal_cex_empty).
Definition seal_cex_target := push_local seal_cex_domain seal_cex_empty.
Definition seal_cex_mode : SealMode := Some (false,true).
Definition seal_cex_rho : Assignment :=
  fun a => match a as b return Ref -> AssignmentImage b with
           | Stage => fun v=>mkStage (StageVar v) 0
           | Term => fun _=>var (BVar 0)
           end.
Definition seal_cex_term := cell_seal seal_cex_mode |>> var (FVar d0).
Definition seal_cex_image := cell_seal seal_cex_mode |>> var (BVar 0).

Lemma seal_cex_univ C :
  WfCtx C -> HasType C seal_cex_type (univ (seal_cex_rank 2)).
Proof.
  intro HC; apply h_head; [exact HC|].
  cbn [seal_cex_type univ]. exists (seal_cex_rank 2). split; [|reflexivity].
  split; [split; [reflexivity|exact I]|split; [split; [reflexivity|exact I]|]].
  intros F B _; vm_compute; auto.
Qed.
Lemma seal_cex_check : Check seal_cex_empty seal_cex_domain (inl (seal_cex_rank 2)).
Proof. apply check_tm; apply seal_cex_univ,ctx_emp. Qed.
Lemma seal_cex_source_wf : WfCtx seal_cex_source.
Proof. eapply ctx_free_pad; [apply ctx_emp|reflexivity|reflexivity|apply seal_cex_check]. Qed.
Lemma seal_cex_target_wf : WfCtx seal_cex_target.
Proof. eapply ctx_local; [apply ctx_emp|apply seal_cex_check]. Qed.
Lemma seal_cex_target_member : Member seal_cex_target Term seal_cex_type (seal_cex_rho Term (FVar d0)).
Proof. apply h_head; [apply seal_cex_target_wf|reflexivity]. Qed.
Theorem unrestricted_typed_assignment_counterexample_typed :
  TypedAssignment seal_cex_source seal_cex_target seal_cex_rho.
Proof.
  split; [apply seal_cex_source_wf|split; [apply seal_cex_target_wf|]].
  intros a v d E; destruct a,v as [x|i].
  - discriminate.
  - destruct i; discriminate.
  - change ((if d_eqb x d0 then Some seal_cex_type else None)=Some d) in E.
    destruct (d_eqb x d0); inversion E; subst.
    exists seal_cex_type; split; [reflexivity|exact seal_cex_target_member].
  - destruct i; discriminate.
Qed.

Theorem seal_cex_source_typing :
  HasType seal_cex_source seal_cex_term seal_cex_type.
Proof.
  eapply h_seal with (s:=seal_cex_rank 2); [apply seal_cex_source_wf| |].
  - apply seal_cex_univ,native_project_wf,seal_cex_source_wf.
  - apply h_head; [apply native_project_wf,seal_cex_source_wf|].
    split; [unfold d_lt,d_diff; cbn; lia|reflexivity].
Qed.
Theorem seal_cex_edit_exact :
  assignment_apply seal_cex_rho seal_cex_term=Some seal_cex_image.
Proof. reflexivity. Qed.
Lemma seal_cex_image_out_of_scope :
  scoped Term (cdepth seal_cex_target) seal_cex_image=false.
Proof. reflexivity. Qed.
Theorem seal_cex_image_not_typed T :
  ~ HasType seal_cex_target seal_cex_image T.
Proof.
  intro H; pose proof (native_typing_scope _ _ _ H) as [_ [HM _]].
  rewrite seal_cex_image_out_of_scope in HM; discriminate.
Qed.
Theorem unrestricted_typed_assignment_fails_seal_transport :
  exists C D rho M T N,
    TypedAssignment C D rho /\ HasType C M T /\
    assignment_apply rho M=Some N /\ forall U, ~ HasType D N U.
Proof.
  exists seal_cex_source,seal_cex_target,seal_cex_rho,seal_cex_term,seal_cex_type,seal_cex_image.
  split; [exact unrestricted_typed_assignment_counterexample_typed|].
  split; [exact seal_cex_source_typing|].
  split; [exact seal_cex_edit_exact|apply seal_cex_image_not_typed].
Qed.
Theorem seal_cex_not_compatible :
  ~ SealCompatibleAssignment seal_cex_source seal_cex_target seal_cex_rho.
Proof.
  intros [_ H]; destruct (H seal_cex_mode) as [_ [_ HA]].
  destruct (HA Term (FVar d0) seal_cex_type eq_refl) as [T [E HM]].
  pose proof (native_typing_scope _ _ _ HM) as [_ [Hscope _]].
  discriminate.
Qed.

(** Weakening and a section along a discarded local grade have no effect
    on the retained declarations or their reference images. *)
From VTape Require Import NativeStageWeakening NativeTermWeakening NativeBoundary NativeMembershipTransport.

Lemma declared_lookup_no_local C a i :
 cdepth C (Local a)=0 -> forall d:DomainAt a, declared_lookup C a (BVar i)<>Some d.
Proof.
 destruct a; unfold cdepth,depth4,depth_stage,depth_term,declared_lookup,declared_layer; cbn.
 all: intro H; apply length_zero_iff_nil in H; rewrite H; discriminate.
Qed.
Lemma lookup_stage_wf C v d :
 WfCtx C -> declared_lookup C Stage v=Some d -> StageDeclWf C d.
Proof.
 intros HC H; destruct (stage_lookup_domain_wf C HC) as [HF HB]; destruct v; [eapply HF|eapply HB]; exact H.
Qed.
Lemma forget_domain_no_local C a b v (d:DomainAt b) :
 WfCtx C -> cdepth C (Local a)=0 ->
 declared_lookup C b v=Some d ->
 assignment_domain (assignment_forget a assignment_identity) b d=Some d.
Proof.
 intros HW Hzero HL. rewrite assignment_domain_forget.
 destruct b.
 - cbn [assignment_domain]; rewrite assignment_stage_decl_identity. destruct a; [|reflexivity].
   cbn [domain_rebase].
   destruct (lookup_stage_wf C v d HW HL) as [Hu Hl].
   assert (K:forall s, StageWf C s -> lift_stage 1 0 s=s).
   { intros [[n|[x|i]] off] [Hs Hg]; try reflexivity.
     change ((i <? depth_stage C)%nat=true) in Hs.
     change (depth_stage C=0)%nat in Hzero; rewrite Hzero in Hs; destruct i; discriminate. }
   destruct d as [l u ls]; unfold lift_decl; cbn [upper lowers limiting] in *.
   rewrite K by exact Hu.
   assert (E:map (lift_stage 1 0) ls=ls).
   { clear HL; induction Hl; cbn; [reflexivity|now rewrite K, IHHl by assumption]. }
   now rewrite E.
 - cbn [domain_rebase assignment_domain].
   pose proof (declaration_lookup_member C Term v d HW HL) as HM.
   pose proof (native_typing_scope _ _ _ HM) as [_ [_ HS]].
   assert (E:lift a 1 0 d=d).
   { destruct a; [eapply lift_stage_scope_id|eapply lift_term_scope_id]; [exact HS| |exact HS|];
     change (cdepth C (Local Stage)<=0)%nat || change (cdepth C (Local Term)<=0)%nat; lia. }
   rewrite E; apply assignment_apply_identity; eapply comprehension_scoped_structural; exact HS.
Qed.
Lemma extend_domain_no_local C a b v (d:DomainAt b) u :
 WfCtx C -> cdepth C (Local a)=0 ->
 declared_lookup C b v=Some d ->
 assignment_domain (assignment_extend a assignment_identity u) b d=Some d.
Proof.
 intros HW Hzero HL. destruct b.
 - unfold assignment_domain,assignment_stage_decl.
   destruct (lookup_stage_wf C v d HW HL) as [Hu Hl].
   assert (K:forall s, StageWf C s -> assignment_stage (assignment_extend a assignment_identity u) s=Some s).
   { intros s Hs. unfold assignment_stage; rewrite assignment_extend_identity_sub.
     assert (E:sub a (image_as_tm a u) 0 (stage s)=Some (stage s)).
     { apply native_sub_scoped_identity with (b:=Stage) (x:=cdepth C); [change (stage_scoped (cdepth C) s=true); now apply stage_wf_scope|lia]. }
     rewrite E; reflexivity. }
   rewrite K by exact Hu. cbn [bind_opt].
   assert (E:map_opt (assignment_stage (assignment_extend a assignment_identity u)) (lowers d)=Some (lowers d)).
   { apply comprehension_map_opt_id. eapply Forall_impl; [|exact Hl]. auto. }
   rewrite E. destruct d; reflexivity.
 - cbn [assignment_domain]. rewrite assignment_extend_identity_sub.
   pose proof (declaration_lookup_member C Term v d HW HL) as HM.
   pose proof (native_typing_scope _ _ _ HM) as [_ [_ HS]].
   eapply native_sub_scoped_identity; [exact HS|lia].
Qed.
Lemma forget_image_no_local C a b v (d:DomainAt b) :
 cdepth C (Local a)=0 -> declared_lookup C b v=Some d ->
 assignment_forget a assignment_identity b v=reference_element b v.
Proof.
 intros Hzero HL; destruct a,b,v as [x|i]; try reflexivity;
 exfalso; eapply declared_lookup_no_local; eauto.
Qed.
Lemma extend_image_no_local C a b v (d:DomainAt b) u :
 cdepth C (Local a)=0 -> declared_lookup C b v=Some d ->
 assignment_extend a assignment_identity u b v=reference_element b v.
Proof.
 intros Hzero HL; destruct a,b,v as [x|[|i]]; try reflexivity;
 exfalso; eapply declared_lookup_no_local; eauto.
Qed.
Lemma typed_assignment_forget_no_local C a :
 WfCtx C -> cdepth C (Local a)=0 ->
 TypedAssignment C C (assignment_forget a assignment_identity).
Proof.
 intros HW Hzero. split; [exact HW|split; [exact HW|]].
 intros b v d H. exists d; split.
 - eapply forget_domain_no_local; eauto.
 - rewrite (forget_image_no_local C a b v d Hzero H).
   eapply declaration_lookup_member; eauto.
Qed.
Lemma typed_assignment_extend_no_local C a u :
 WfCtx C -> cdepth C (Local a)=0 ->
 TypedAssignment C C (assignment_extend a assignment_identity u).
Proof.
 intros HW Hzero. split; [exact HW|split; [exact HW|]].
 intros b v d H. exists d; split.
 - eapply extend_domain_no_local; eauto.
 - rewrite (extend_image_no_local C a b v d u Hzero H).
   eapply declaration_lookup_member; eauto.
Qed.
Lemma projected_grade_zero C mode a :
 seal_mask mode (Local a)=false -> cdepth (project_ctx (Seal mode) C) (Local a)=0.
Proof. destruct a,mode as [[s t]|]; try destruct s,t; try discriminate; reflexivity. Qed.

Lemma retained_stage_layer C mode :
  seal_mask mode (Local Stage)=true -> stages C=stages (project_ctx (Seal mode) C).
Proof. destruct mode as [[s t]|]; try destruct s,t; try discriminate; destruct C as [[] []]; reflexivity. Qed.
Theorem seal_compatible_projection C a (d:DomainAt a) :
 DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d) ->
 SealCompatibleAssignment C (extend_declaration C LocalDeclaration a d) (assignment_forget a assignment_identity).
Proof.
 intro HE; split; [now apply typed_assignment_projection|].
 destruct HE as [_ [[s HF] _]].
 assert (HC:WfCtx C) by exact (formation_context_wf _ _ _ _ HF).
 intro mode; change (TypedAssignment (project_ctx (Seal mode) C)
   (project_ctx (Seal mode) (push_local (pack_domain a d) C)) (assignment_forget a assignment_identity)).
 rewrite project_local_domain,pack_domain_axis.
 destruct (seal_mask mode (Local a)) eqn:K.
 - destruct a; [|rewrite seal_mask_proper in K; discriminate].
   apply typed_assignment_projection.
   split; [exact I|split; [|reflexivity]]. exists s.
   apply formation_check in HF; apply formation_check.
   inversion HF; subst; apply check_stg; [now apply native_project_wf|].
   apply (proj1 (stage_check_stage_layer_eq _ _ _ _ (retained_stage_layer C mode K))); assumption.
 - apply typed_assignment_forget_no_local; [now apply native_project_wf|now apply projected_grade_zero].
Qed.

Theorem seal_compatible_section C a (d:DomainAt a) (p:ElementAt a) :
 Member C a d p ->
 SealCompatibleAssignment (extend_declaration C LocalDeclaration a d) C (assignment_extend a assignment_identity p).
Proof.
 intro HM; split; [now apply typed_assignment_section|].
 assert (HC:WfCtx C) by exact (member_context_wf _ _ _ _ HM).
 intro mode; change (TypedAssignment (project_ctx (Seal mode) (push_local (pack_domain a d) C))
   (project_ctx (Seal mode) C) (assignment_extend a assignment_identity p)).
 rewrite project_local_domain,pack_domain_axis.
 destruct (seal_mask mode (Local a)) eqn:K.
 - destruct a; [|rewrite seal_mask_proper in K; discriminate].
   apply typed_assignment_section.
   apply member_check in HM; apply member_check.
   inversion HM; subst; apply check_stg; [now apply native_project_wf|].
   apply (proj1 (stage_check_stage_layer_eq _ _ _ _ (retained_stage_layer C mode K))); assumption.
 - apply typed_assignment_extend_no_local; [now apply native_project_wf|now apply projected_grade_zero].
Qed.

Theorem reindex_step_seal_compatible C op D :
 ReindexStep C op D ->
 exists rho : Assignment, SealCompatibleAssignment C D rho /\
   forall M, structuralb M=true -> reindex_tm op M=assignment_apply rho M.
Proof.
 induction 1 as [C d s HC HD|C d s P HC HD HP|C mode HC].
 - destruct d as [d|A].
   + exists (assignment_forget Stage assignment_identity); split.
     * apply (seal_compatible_projection C Stage d).
       split; [exact I|split; [exists s; apply formation_check; exact HD|reflexivity]].
     * intros M HM; rewrite reindex_projection_tm,assignment_forget_identity_lift by exact HM; reflexivity.
   + exists (assignment_forget Term assignment_identity); split.
     * apply (seal_compatible_projection C Term A).
       split; [exact I|split; [exists s; apply formation_check; exact HD|reflexivity]].
     * intros M HM; rewrite reindex_projection_tm,assignment_forget_identity_lift by exact HM; reflexivity.
 - destruct d as [d|A].
   + apply (proj1 (member_raw_check C Stage d P)) in HP as [p [-> HM]].
     exists (assignment_extend Stage assignment_identity p); split.
     * exact (seal_compatible_section C Stage d p HM).
     * intros M H; rewrite reindex_section_tm,assignment_extend_identity_sub; reflexivity.
   + apply (proj2 (member_check C Term A P)) in HP.
     exists (assignment_extend Term assignment_identity P); split.
     * exact (seal_compatible_section C Term A P HP).
     * intros M H; rewrite reindex_section_tm,assignment_extend_identity_sub; reflexivity.
 - exists assignment_identity; split; [now apply seal_compatible_restriction_inclusion|].
   intros M H; rewrite assignment_apply_identity by exact H; reflexivity.
Qed.

(** A positive control: stage section by a free stage is compatible, and
    an occurrence below a seal retaining local stages is really replaced. *)
From VTape Require Import NativeMembershipRegression.
Theorem retained_stage_section_positive :
  SealCompatibleAssignment (push_local (StageDomain ex_finite) ex_two) ex_two
    (assignment_extend Stage assignment_identity ex_sx) /\
  assignment_apply (assignment_extend Stage assignment_identity ex_sx)
    (cell_seal (Some (true,false)) |>> univ (mkStage (StageVar (BVar 0)) 0))
   = Some (cell_seal (Some (true,false)) |>> univ ex_sx).
Proof.
 split.
 - apply (seal_compatible_section ex_two Stage ex_finite ex_sx).
   apply (declaration_lookup_member ex_two Stage (FVar ex_x) ex_finite); [exact ex_two_wf|reflexivity].
 - reflexivity.
Qed.

(** Generated, fully typed transport paths can be realized as sequences
    of seal-compatible assignments. This is pointwise correctness of
    the executable sequence, without an unjustified fusion claim for
    arbitrary simultaneous assignments. *)
Inductive SealCompatiblePath : Context -> list Assignment -> Context -> Prop :=
| seal_path_empty C : WfCtx C -> SealCompatiblePath C [] C
| seal_path_extend C rho D rs E : SealCompatibleAssignment C D rho ->
    SealCompatiblePath D rs E -> SealCompatiblePath C (rho::rs) E.

Fixpoint assignment_path (rs : list Assignment) M : option tm :=
  match rs with [] => Some M
  | rho::rest => bind_opt (assignment_apply rho M) (assignment_path rest)
  end.
Theorem assignment_path_append rs ss M :
  assignment_path (rs++ss) M =
  bind_opt (assignment_path rs M) (assignment_path ss).
Proof.
  revert M; induction rs; intro M; cbn [assignment_path app bind_opt]; [reflexivity|].
  destruct (assignment_apply a M); cbn [bind_opt]; auto.
Qed.
Theorem seal_compatible_path_compose C rs D ss E :
  SealCompatiblePath C rs D -> SealCompatiblePath D ss E ->
  SealCompatiblePath C (rs++ss) E.
Proof.
  intro H; induction H as [C HC|C rho D rs Z Hs Hr IH]; intro H2; cbn [app];
    [exact H2|eapply seal_path_extend; eauto].
Qed.
Lemma assignment_apply_structural_result rho M N :
  assignment_apply rho M=Some N -> structuralb N=true.
Proof.
  unfold assignment_apply,boundary_apply,checked.
  destruct (boundary_raw all_axes (assignment_boundary rho) identity_action M) as [U|];
    cbn [bind_opt]; try discriminate.
  destruct (structuralb U) eqn:E; [now intros [= <-]|discriminate].
Qed.
Theorem reindex_path_seal_compatible C ops D :
  ReindexPath C ops D ->
  exists rs : list Assignment, SealCompatiblePath C rs D /\
    forall M, structuralb M=true -> reindex_path reindex_tm ops M=assignment_path rs M.
Proof.
  induction 1 as [C HC|C op D ops E HS HP IH].
  - exists []; split; [constructor; exact HC|reflexivity].
  - destruct (reindex_step_seal_compatible _ _ _ HS) as [rho [HR EF]].
    destruct IH as [rs [Hrs Erest]].
    exists (rho::rs); split; [eapply seal_path_extend; eauto|].
    intros M HM. cbn [reindex_path assignment_path]; rewrite EF by exact HM.
    destruct (assignment_apply rho M) as [U|] eqn:EU; cbn [bind_opt]; [|reflexivity].
    apply Erest. exact (assignment_apply_structural_result _ _ _ EU).
Qed.
Theorem seal_compatible_path_project C rs D m :
  SealCompatiblePath C rs D ->
  SealCompatiblePath (project_ctx (Seal m) C) rs (project_ctx (Seal m) D).
Proof.
  induction 1; [constructor; now apply native_project_wf|].
  eapply seal_path_extend; eauto using seal_compatible_project_closed.
Qed.
