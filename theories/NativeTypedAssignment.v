(** Pointwise typed assignments and local comprehension.  These certify
    images of declared variables, not yet arbitrary judgment substitution. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeComprehension NativeBoundary NativeStageValuation NativeTypingScope NativeCanonicityShapes NativeTermWeakening.
Import ListNotations Algebraic.

Definition assignment_stage rho s : option StageExpr :=
  bind_opt (assignment_apply rho (stage s)) as_stage.
Definition assignment_stage_decl rho d : option StageDecl :=
  bind_opt (assignment_stage rho (upper d)) (fun u =>
    option_map (mkDecl (limiting d) u) (map_opt (assignment_stage rho) (lowers d))).
Definition assignment_domain rho a : DomainAt a -> option (DomainAt a) :=
  match a return DomainAt a -> option (DomainAt a) with
  | Stage => assignment_stage_decl rho
  | Term => assignment_apply rho
  end.

Definition TypedAssignment C D (rho:Assignment) : Prop :=
  WfCtx C /\ WfCtx D /\
  forall a v (d:DomainAt a), declared_lookup C a v=Some d ->
  exists e, assignment_domain rho a d=Some e /\ Member D a e (rho a v).

Lemma assignment_stage_identity s : assignment_stage assignment_identity s=Some s.
Proof. unfold assignment_stage. rewrite assignment_apply_identity by reflexivity. reflexivity. Qed.
Lemma assignment_stage_decl_identity d : assignment_stage_decl assignment_identity d=Some d.
Proof.
  destruct d as [l u ls]; unfold assignment_stage_decl; simpl.
  rewrite assignment_stage_identity. assert (E:map_opt (assignment_stage assignment_identity) ls=Some ls).
  { apply comprehension_map_opt_id. apply Forall_forall; auto using assignment_stage_identity. }
  now rewrite E.
Qed.

Theorem typed_assignment_identity C : WfCtx C -> TypedAssignment C C assignment_identity.
Proof.
  intro HW; split; [exact HW|split; [exact HW|]].
  intros a v d HL. pose proof (declaration_lookup_member _ _ _ _ HW HL) as HM.
  exists d; split.
  - destruct a; simpl; [apply assignment_stage_decl_identity|].
    apply assignment_apply_identity. apply raw_wf_structural.
    exact (proj2 (native_typing_raw_wf _ _ _ HM)).
  - exact HM.
Qed.

Definition domain_rebase a b : DomainAt b -> DomainAt b :=
  match b return DomainAt b -> DomainAt b with
  | Stage => match a with Stage=>lift_decl 1 0 | Term=>fun d=>d end
  | Term => lift a 1 0
  end.

Lemma assignment_stage_forget a rho s :
  assignment_stage (assignment_forget a rho) s =
  assignment_stage rho (match a with Stage=>lift_stage 1 0 s | Term=>s end).
Proof. unfold assignment_stage; rewrite assignment_forget_apply_natural; destruct a; reflexivity. Qed.

Theorem assignment_domain_forget a b rho (d:DomainAt b) :
  assignment_domain (assignment_forget a rho) b d =
  assignment_domain rho b (domain_rebase a b d).
Proof.
  destruct b; [|apply assignment_forget_apply_natural].
  destruct d as [l u ls]; destruct a; cbn [assignment_domain domain_rebase].
  - unfold assignment_stage_decl; cbn [lift_decl upper lowers limiting].
    rewrite assignment_stage_forget, map_opt_map.
    assert (E:map_opt (assignment_stage (assignment_forget Stage rho)) ls
       =map_opt (fun s => assignment_stage rho (lift_stage 1 0 s)) ls).
    { apply map_opt_agree,Forall_forall; intros; apply assignment_stage_forget. }
    now rewrite E.
  - unfold assignment_stage_decl; cbn [upper lowers limiting].
    rewrite assignment_stage_forget.
    assert (E:map_opt (assignment_stage (assignment_forget Term rho)) ls
       =map_opt (assignment_stage rho) ls).
    { apply map_opt_agree,Forall_forall; intros; apply assignment_stage_forget. }
    now rewrite E.
Qed.

Lemma domain_rebase_same a (d:DomainAt a) :
  domain_rebase a a d = lift_decl_at a d.
Proof. destruct a; reflexivity. Qed.

Lemma stage_decl_closed_lift k d :
  DeclClosedBelow k d -> lift_decl 1 0 d=d.
Proof.
  assert (H:forall s, StageClosedBelow k s -> lift_stage 1 0 s=s).
  { intros [[n|[x|i]] off] E; try reflexivity; contradiction. }
  destruct d as [l u ls]; intros [Hu Hl]; cbn [upper lowers] in Hu,Hl; unfold lift_decl; simpl.
  rewrite (H u Hu). f_equal. induction Hl; simpl; [reflexivity|now rewrite (H _ H0),IHHl].
Qed.

Lemma lookup_free_rebase_identity C a b x (d:DomainAt b) :
  WfCtx C -> declared_lookup C b (FVar x)=Some d -> domain_rebase a b d=d.
Proof.
  intros HW HL; destruct b; destruct a; simpl in *; try reflexivity.
  - apply stage_decl_closed_lift with (k:=x).
    exact (proj2 (stage_lookup_key _ _ _ HW HL)).
  - pose proof (declaration_lookup_member C Term (FVar x) d HW HL) as HT.
    destruct (native_typing_scope _ _ _ HT) as [[Hfree _] _].
    pose proof (lookup_free_Forall (fun z=>scoped Term (depth4 (fs C) 0 (ft C) 0) z=true) _ _ _ Hfree HL) as Hs.
    eapply lift_stage_scope_id; [exact Hs|lia].
  - pose proof (declaration_lookup_member C Term (FVar x) d HW HL) as HT.
    destruct (native_typing_scope _ _ _ HT) as [[Hfree _] _].
    pose proof (lookup_free_Forall (fun z=>scoped Term (depth4 (fs C) 0 (ft C) 0) z=true) _ _ _ Hfree HL) as Hs.
    eapply lift_term_scope_id; [exact Hs|lia].
Qed.

Definition assignment_old_ref a b v := if axis_eqb a b then weaken_ref v else v.

Lemma declared_lookup_old C a (d:DomainAt a) b v :
  WfCtx C ->
  declared_lookup (extend_declaration C LocalDeclaration a d) b (assignment_old_ref a b v) =
  option_map (domain_rebase a b) (declared_lookup C b v).
Proof.
  intro HW; destruct v as [x|i].
  - assert (E: declared_lookup (extend_declaration C LocalDeclaration a d) b (assignment_old_ref a b (FVar x)) =
      declared_lookup C b (FVar x)) by (destruct a,b; reflexivity).
    rewrite E. destruct (declared_lookup C b (FVar x)) as [e|] eqn:HE; [|reflexivity].
    cbn [option_map]; now rewrite (lookup_free_rebase_identity C a b x e HW HE).
  - destruct a,b; try reflexivity.
    + change (lookup_local (lift Term 1 0) (map (lift Stage 1 0) (local_decls (terms C))) i =
       option_map (lift Stage 1 0) (lookup_local (lift Term 1 0) (local_decls (terms C)) i)).
      apply lookup_map_stage.
    + change (lookup_local (lift_decl 1 0) (local_decls (stages C)) i =
       option_map (fun d:StageDecl=>d) (lookup_local (lift_decl 1 0) (local_decls (stages C)) i)).
      destruct (lookup_local (lift_decl 1 0) (local_decls (stages C)) i); reflexivity.
Qed.

Lemma declared_lookup_new C a (d:DomainAt a) :
  declared_lookup (extend_declaration C LocalDeclaration a d) a (BVar 0) =
  Some (domain_rebase a a d).
Proof. destruct a; reflexivity. Qed.

Theorem typed_assignment_local_split_forward C D a (d:DomainAt a) rho :
  DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d) ->
  TypedAssignment (extend_declaration C LocalDeclaration a d) D rho ->
  TypedAssignment C D (assignment_forget a rho) /\
    exists e, assignment_domain (assignment_forget a rho) a d=Some e /\
      Member D a e (assignment_newest a rho).
Proof.
  intros HE [_ [HD HR]].
  destruct HE as [_ [[s HF] _]].
  assert (HC:WfCtx C) by exact (formation_context_wf _ _ _ _ HF).
  split.
  - split; [exact HC|split; [exact HD|]].
    intros b v t HL.
    assert (EL:declared_lookup (extend_declaration C LocalDeclaration a d) b (assignment_old_ref a b v)=Some (domain_rebase a b t)).
    { rewrite declared_lookup_old by exact HC. now rewrite HL. }
    destruct (HR _ _ _ EL) as [e [E HM]].
    exists e; split; [now rewrite assignment_domain_forget|exact HM].
  - destruct (HR _ _ _ (declared_lookup_new C a d)) as [e [E HM]].
    exists e; split; [now rewrite assignment_domain_forget|exact HM].
Qed.

Lemma typed_assignment_local_old C D a (d:DomainAt a) rho :
  TypedAssignment C D (assignment_forget a rho) ->
  forall b v t,
  declared_lookup (extend_declaration C LocalDeclaration a d) b (assignment_old_ref a b v)=Some t ->
  exists e, assignment_domain rho b t=Some e /\ Member D b e (rho b (assignment_old_ref a b v)).
Proof.
  intros [HC [_ HR]] b v t HL.
  rewrite declared_lookup_old in HL by exact HC.
  destruct (declared_lookup C b v) as [old|] eqn:E; try discriminate.
  inversion HL; subst t.
  destruct (HR b v old E) as [e [HE HM]].
  exists e; split; [now rewrite <- assignment_domain_forget|exact HM].
Qed.

Theorem typed_assignment_local_split_backward C D a (d:DomainAt a) rho :
  DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d) ->
  TypedAssignment C D (assignment_forget a rho) ->
  (exists e, assignment_domain (assignment_forget a rho) a d=Some e /\
    Member D a e (assignment_newest a rho)) ->
  TypedAssignment (extend_declaration C LocalDeclaration a d) D rho.
Proof.
  intros HE HT [e [HEr HM]].
  split; [eapply declaration_extension_wf; exact HE|split; [exact (proj1 (proj2 HT))|]].
  assert (HN: forall t, declared_lookup (extend_declaration C LocalDeclaration a d) a (BVar 0)=Some t ->
    exists q, assignment_domain rho a t=Some q /\ Member D a q (rho a (BVar 0))).
  { intros t E. rewrite declared_lookup_new in E. inversion E; subst.
    exists e; split; [now rewrite <- assignment_domain_forget|exact HM]. }
  pose proof (typed_assignment_local_old C D a d rho HT) as HO.
  intros b v t HL.
  destruct a,b,v as [x|[|i]]; try solve [eapply HN; exact HL].
  all: try solve [exact (HO _ (FVar x) _ HL)].
  all: try solve [exact (HO _ (BVar i) _ HL)].
  all: try solve [exact (HO _ (BVar (S i)) _ HL)].
  all: exact (HO _ (BVar 0) _ HL).
Qed.

Theorem typed_assignment_local_split C D a (d:DomainAt a) rho :
  DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d) ->
  (TypedAssignment (extend_declaration C LocalDeclaration a d) D rho <->
   TypedAssignment C D (assignment_forget a rho) /\
   exists e, assignment_domain (assignment_forget a rho) a d=Some e /\
     Member D a e (assignment_newest a rho)).
Proof.
  intro HE; split.
  - now apply typed_assignment_local_split_forward.
  - intros [H1 H2]; eapply typed_assignment_local_split_backward; eauto.
Qed.

Lemma assignment_domain_pointwise rho sigma a (d:DomainAt a) :
  assignment_eq rho sigma -> assignment_domain rho a d=assignment_domain sigma a d.
Proof.
  intro H; destruct a; cbn [assignment_domain]; [|now apply assignment_apply_pointwise].
  assert (E:forall s, assignment_stage rho s=assignment_stage sigma s).
  { intro s; unfold assignment_stage; now rewrite (assignment_apply_pointwise _ _ _ H). }
  unfold assignment_stage_decl; rewrite E.
  assert (EL:map_opt (assignment_stage rho) (lowers d)=map_opt (assignment_stage sigma) (lowers d)).
  { apply map_opt_agree,Forall_forall; auto. }
  now rewrite EL.
Qed.

Theorem typed_assignment_pointwise C D rho sigma :
  assignment_eq rho sigma -> TypedAssignment C D rho -> TypedAssignment C D sigma.
Proof.
  intros H [HC [HD HR]]; split; [exact HC|split; [exact HD|]].
  intros a v d HL. destruct (HR _ _ _ HL) as [e [HE HM]].
  exists e; split.
  - now rewrite <- (assignment_domain_pointwise _ _ _ _ H).
  - now rewrite <- (H a v).
Qed.

Corollary typed_assignment_projection C a (d:DomainAt a) :
  DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d) ->
  TypedAssignment C (extend_declaration C LocalDeclaration a d) (assignment_forget a assignment_identity).
Proof.
  intro HE.
  pose proof (declaration_extension_wf _ _ _ _ _ HE) as HW.
  exact (proj1 (typed_assignment_local_split_forward _ _ _ _ _ HE (typed_assignment_identity _ HW))).
Qed.

Theorem typed_assignment_extend C D a (d:DomainAt a) rho u e :
  DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d) ->
  TypedAssignment C D rho ->
  assignment_domain rho a d=Some e -> Member D a e u ->
  TypedAssignment (extend_declaration C LocalDeclaration a d) D (assignment_extend a rho u).
Proof.
  intros HE HT Hdom HM.
  pose proof (assignment_forget_extend a rho u) as Heq.
  apply typed_assignment_local_split_backward; [exact HE| |].
  - eapply typed_assignment_pointwise; [|exact HT].
    intros b v; symmetry; apply Heq.
  - exists e; split.
    + now rewrite (assignment_domain_pointwise _ _ _ _ Heq).
    + now rewrite assignment_newest_extend.
Qed.


Theorem assignment_pair_unique a (rho sigma : Assignment) (u : AssignmentImage a) :
  assignment_eq (assignment_forget a sigma) rho ->
  assignment_newest a sigma=u ->
  assignment_eq sigma (assignment_extend a rho u).
Proof.
  intros H E; eapply assignment_split_unique.
  - intros b v. rewrite (assignment_forget_extend a rho u b v). apply H.
  - now rewrite assignment_newest_extend.
Qed.

From VTape Require Import NativeMembershipTransport.
Lemma formed_domain_assignment_identity C a (d : DomainAt a) s :
  Formation C a d s -> assignment_domain assignment_identity a d=Some d.
Proof.
  destruct a; intro HF; [apply assignment_stage_decl_identity|].
  apply assignment_apply_identity,raw_wf_structural.
  exact (proj1 (native_typing_raw_wf _ _ _ HF)).
Qed.
Theorem typed_assignment_section C a (d : DomainAt a) (p : ElementAt a) :
  Member C a d p ->
  TypedAssignment (extend_declaration C LocalDeclaration a d) C
    (assignment_extend a assignment_identity p).
Proof.
  intro HM. destruct (member_has_formation _ _ _ _ HM) as [s HF].
  assert (HE : DeclarationExtension C LocalDeclaration a d (extend_declaration C LocalDeclaration a d)).
  { split; [exact I|split; [exists s; exact HF|reflexivity]]. }
  eapply typed_assignment_extend; [exact HE| | |exact HM].
  - apply typed_assignment_identity; eapply member_context_wf; exact HM.
  - eapply formed_domain_assignment_identity; exact HF.
Qed.

Lemma declared_lookup_projection_origin C mode a v (d : DomainAt a) :
  declared_lookup (project_ctx (Seal mode) C) a v=Some d ->
  declared_lookup C a v=Some d.
Proof.
  destruct a,v,mode as [[s t]|]; try destruct s,t;
    destruct C as [[sf sc sl] [tf tc tl]];
    cbn [declared_lookup declared_layer project_ctx project_layer seal_mask
      free_decls local_decls stages terms]; try discriminate; auto.
Qed.
Theorem typed_assignment_restriction_inclusion C mode :
  WfCtx C -> TypedAssignment (project_ctx (Seal mode) C) C assignment_identity.
Proof.
  intro HC. assert (HP : WfCtx (project_ctx (Seal mode) C)) by now apply NativeStageValuation.native_project_wf.
  split; [exact HP|split; [exact HC|]]. intros a v d HL.
  pose proof (declaration_lookup_member _ _ _ _ HP HL) as HM.
  destruct (member_has_formation _ _ _ _ HM) as [s HF].
  exists d; split.
  - eapply formed_domain_assignment_identity; exact HF.
  - eapply declaration_lookup_member; [exact HC|eapply declared_lookup_projection_origin; exact HL].
Qed.

(** Checked elementary syntax actions really are actions by typed variable
    assignments. This does not assume that arbitrary pointwise assignments
    transport all judgments. *)
Theorem reindex_step_typed_assignment C op D :
  ReindexStep C op D ->
  exists rho : Assignment, TypedAssignment C D rho /\
    forall M, structuralb M=true -> reindex_tm op M=assignment_apply rho M.
Proof.
  induction 1 as [C d s HC HD|C d s P HC HD HP|C mode HC].
  - destruct d as [d|A].
    + exists (assignment_forget Stage assignment_identity); split.
      * apply (typed_assignment_projection C Stage d).
        split; [exact I|split; [exists s; apply formation_check; exact HD|reflexivity]].
      * intros M HM; rewrite reindex_projection_tm,assignment_forget_identity_lift by exact HM; reflexivity.
    + exists (assignment_forget Term assignment_identity); split.
      * apply (typed_assignment_projection C Term A).
        split; [exact I|split; [exists s; apply formation_check; exact HD|reflexivity]].
      * intros M HM; rewrite reindex_projection_tm,assignment_forget_identity_lift by exact HM; reflexivity.
  - destruct d as [d|A].
    + apply (proj1 (member_raw_check C Stage d P)) in HP as [p [-> HM]].
      exists (assignment_extend Stage assignment_identity p); split.
      * exact (typed_assignment_section C Stage d p HM).
      * intros M H; rewrite reindex_section_tm,assignment_extend_identity_sub; reflexivity.
    + apply (proj2 (member_check C Term A P)) in HP.
      exists (assignment_extend Term assignment_identity P); split.
      * exact (typed_assignment_section C Term A P HP).
      * intros M H; rewrite reindex_section_tm,assignment_extend_identity_sub; reflexivity.
  - exists assignment_identity; split; [now apply typed_assignment_restriction_inclusion|].
    intros M H; rewrite assignment_apply_identity by exact H; reflexivity.
Qed.

(** * Compatibility of pointwise typed assignments with visibility.

    A typing proof for every image in the ambient target is not enough:
    a seal may erase declarations used by an image. The restricted
    condition is stated over the existing five proper visibility masks
    in addition to the full (unrestricted) assignment. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From VTape Require Import AlgebraicKernel NativeMembership NativeComprehension NativeTypingScope NativeStageValuation NativeBoundary.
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
From VTape Require Import NativeTermWeakening NativeBoundary NativeMembershipTransport.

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

(** The declared part of a seal-compatible assignment satisfies the
    principal-ideal support condition. Raw free scoping, in contrast,
    records only availability of the grade, not validity of the key. *)
From Stdlib Require Import List Bool Arith Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeGradeScopedAssignment NativeBoundary NativeTypingScope NativeCanonicityShapes NativeComprehension.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition principal_mode (g:ScopeAxis) : option SealMode :=
  match g with
  | Free Stage => Some (Some (false,false))
  | Free Term => Some (Some (false,true))
  | Local Stage => Some (Some (true,false))
  | Local Term => None
  end.
Definition principal_context (g:ScopeAxis) C :=
  match principal_mode g with
  | None => C
  | Some mode => project_ctx (Seal mode) C
  end.
Lemma principal_mode_exact g b :
 visible (mode_visibility (principal_mode g)) b = below b g.
Proof. destruct g as [[]|[]], b as [[]|[]]; reflexivity. Qed.
Lemma principal_context_depth g C b :
 cdepth (principal_context g C) b=grade_depth g (cdepth C) b.
Proof. destruct g as [[]|[]], b as [[]|[]], C as [[] []]; reflexivity. Qed.
Lemma principal_context_lookup C a v :
 declared_lookup (principal_context (reference_grade a v) C) a v=declared_lookup C a v.
Proof. destruct a,v,C as [[] []]; reflexivity. Qed.

Lemma seal_compatible_principal C D rho g :
 SealCompatibleAssignment C D rho ->
 TypedAssignment (principal_context g C) (principal_context g D) rho.
Proof. intros [H K]; destruct g as [[]|[]]; [apply K|apply K|apply K|exact H]. Qed.

Lemma member_image_scoped C a (d:DomainAt a) (p:ElementAt a) :
 Member C a d p -> scoped a (cdepth C) (image_as_tm a p)=true.
Proof.
 destruct a.
 - intros [_ [Hs _]]; change (stage_scoped (cdepth C) p=true).
   now apply stage_wf_scope.
 - intros H; exact (proj1 (proj2 (native_typing_scope _ _ _ H))).
Qed.
Theorem seal_compatible_declared_support C D rho :
 SealCompatibleAssignment C D rho ->
 forall a v (d:DomainAt a), declared_lookup C a v=Some d ->
 scoped a (grade_depth (reference_grade a v) (cdepth D))
          (image_as_tm a (rho a v))=true.
Proof.
 intros H a v d HL.
 destruct (seal_compatible_principal C D rho (reference_grade a v) H) as [_ [_ HR]].
 rewrite <- principal_context_lookup in HL.
 destruct (HR a v d HL) as [e [_ HM]].
 pose proof (member_image_scoped _ _ _ _ HM) as HS.
 eapply scoped_mono_native; [|exact HS].
 intros b; rewrite principal_context_depth; lia.
Qed.

(** If every syntactically available reference has an actual declaration,
    the declared support law implies the stronger raw-scope condition.
    This premise is deliberately explicit; it is generally false for raw
    scoping of free coordinates. *)
Corollary seal_compatible_implies_grade_scoped_on_covered_refs C D rho :
 SealCompatibleAssignment C D rho ->
 (forall a v, ref_scoped a (cdepth C) v=true ->
   exists d:DomainAt a, declared_lookup C a v=Some d) ->
 GradeScopedAssignment (cdepth C) (cdepth D) rho.
Proof.
 intros H K a v E. destruct (K a v E) as [d HL].
 exact (seal_compatible_declared_support C D rho H a v d HL).
Qed.

Corollary seal_compatible_scope_on_covered_refs C D rho b M :
  SealCompatibleAssignment C D rho ->
  (forall a v, ref_scoped a (cdepth C) v=true ->
    exists d:DomainAt a, declared_lookup C a v=Some d) ->
  scoped b (cdepth C) M=true ->
  exists U, assignment_apply rho M=Some U /\ scoped b (cdepth D) U=true.
Proof.
  intros H K HS. eapply grade_assignment_preserves_scope; [|exact HS].
  eapply seal_compatible_implies_grade_scoped_on_covered_refs; eauto.
Qed.

(** Free coordinates are keys, not positions. Actual typing supplies their
    declaration support, even though raw scoping records only visibility. *)
Definition free_declared C a x :=
  exists d:DomainAt a, declared_lookup C a (FVar x)=Some d.
Definition free_coord_supported C h :=
  match coord_ref h with
  | Some (a,FVar x) => free_declared C a x
  | _ => True
  end.
Definition FreeSupported C M : Prop :=
  tape_para (free_coord_supported C)
    (fun _ rs _ r => Forall (fun Q:Prop => Q) rs /\ r) M.

Lemma free_supported_prepend C c M :
  FreeSupported C (c |>> M) <->
  Forall (FreeSupported C) (args c) /\ FreeSupported C M.
Proof.
  unfold FreeSupported at 1; rewrite tape_para_prepend; cbn beta.
  rewrite Forall_map; reflexivity.
Qed.

Lemma free_supported_mono C D M :
  (forall a x, free_declared C a x -> free_declared D a x) ->
  FreeSupported C M -> FreeSupported D M.
Proof.
  intro H; induction M as [h|c M IHargs IH] using tape_ind.
  - change (free_coord_supported C h -> free_coord_supported D h).
    unfold free_coord_supported; destruct (coord_ref h) as [[a [x|i]]|]; auto.
  - rewrite !free_supported_prepend.
    intros [Ha Hm]; split; [|auto].
    apply Forall_forall. intros u Hu.
    apply Forall_forall with (x:=u) in IHargs; [|exact Hu].
    apply Forall_forall with (x:=u) in Ha; auto.
Qed.

Lemma free_declared_local C d a x :
  free_declared (push_local d C) a x -> free_declared C a x.
Proof. destruct a,d; exact (fun H=>H). Qed.
Lemma free_declared_project C mode a x :
  free_declared (project_ctx (Seal mode) C) a x -> free_declared C a x.
Proof.
  intros [d H]; exists d; destruct a,mode as [[s t]|];
    try destruct s,t; exact H || discriminate.
Qed.
Lemma free_supported_stage C u s :
  StageWf C s -> FreeSupported C (Node [] (StageCoord u s)).
Proof.
  intros [_ H]; destruct s as [[n|[x|i]] k]; cbn [FreeSupported tape_para free_coord_supported coord_ref]; auto.
  destruct H as [d [_ H]]; exists d; exact H.
Qed.
Lemma free_supported_stage_domain C d r :
  StageDeclWf C d -> Forall (FreeSupported C) (args (domain_cell r (StageDomain d))).
Proof.
  intros [Hu Hl]. change (Forall (FreeSupported C) (map stage (upper d :: lowers d))). rewrite Forall_map; constructor.
  - now apply free_supported_stage.
  - eapply Forall_impl; [|exact Hl]; intros; now apply free_supported_stage.
Qed.
Lemma typing_free_support_mutual :
  (forall C d q, Check C d q ->
     match q with
     | inl _ => forall r, Forall (FreeSupported C) (args (domain_cell r d))
     | inr P => FreeSupported C P
     end) /\
  (forall C M T, HasType C M T -> FreeSupported C M).
Proof.
  assert (HM : (forall C, WfCtx C -> True) /\
    (forall C d q, Check C d q ->
     match q with
     | inl _ => forall r, Forall (FreeSupported C) (args (domain_cell r d))
     | inr P => FreeSupported C P
     end) /\
    (forall C M T, HasType C M T -> FreeSupported C M)).
  {
    apply typing_ind; try solve [intros; exact I].
    - intros C d [s|P] HW _ H.
      + destruct H as [_ [H _]]; intro r; now apply free_supported_stage_domain.
      + destruct H as [s [-> [H _]]]; now apply free_supported_stage.
    - intros C A [s|P] H IH; cbn [query_subject query_type] in IH.
      + intro r; simpl; constructor; auto.
      + exact IH.
    - intros C h T HW _ H.
      destruct h as [u s|[x|i]].
      + destruct u; simpl in H; [contradiction|].
        destruct H as [r [H _]]; apply free_supported_stage; exact (proj1 H).
      + destruct H as [_ E]; cbn [FreeSupported tape_para free_coord_supported coord_ref]; exists T; exact E.
      + exact I.
    - intros C d M B sd sb HD IHD HB IHB HT IHT.
      apply free_supported_prepend; split; [apply IHD|].
      eapply free_supported_mono; [|exact IHT].
      apply free_declared_local.
    - intros C d B sd s HD IHD HL HB IHB.
      apply free_supported_prepend; split; [apply IHD|].
      eapply free_supported_mono; [|exact IHB].
      apply free_declared_local.
    - intros C d P M B B' HM IHM HP IHP HS.
      apply free_supported_prepend; split; [simpl; constructor; auto|exact IHM].
    - intros C m E T s HW _ HT IHT HE IHE.
      apply free_supported_prepend; split; [constructor|].
      eapply free_supported_mono; [|exact IHE]; apply free_declared_project.
    - intros; assumption.
  }
  exact (proj2 HM).
Qed.
Theorem typed_free_support C M T : HasType C M T -> FreeSupported C M.
Proof. exact (proj2 typing_free_support_mutual C M T). Qed.

(** Outside the declared free keys, choose harmless closed defaults; these
    images are never consulted by a typed source term. *)
Definition default_assignment_image (a:Axis) : AssignmentImage a :=
  match a return AssignmentImage a with
  | Stage => mkStage (Ordinal 0) 0
  | Term => univ (mkStage (Ordinal 0) 0)
  end.
Definition complete_assignment C (rho:Assignment) : Assignment :=
  fun a v =>
    match v with
    | FVar x => match declared_lookup C a (FVar x) with
                | Some _ => rho a v
                | None => default_assignment_image a
                end
    | BVar _ => rho a v
    end.
Lemma complete_assignment_declared C rho a v d :
  declared_lookup C a v=Some d ->
  complete_assignment C rho a v=rho a v.
Proof. destruct v; cbn [complete_assignment]; [intros ->|intro]; reflexivity. Qed.

Lemma complete_assignment_leaf C rho p h :
  free_coord_supported C h ->
  boundary_leaf (assignment_boundary (complete_assignment C rho)) p h =
  boundary_leaf (assignment_boundary rho) p h.
Proof.
  unfold free_coord_supported,boundary_leaf.
  destruct (coord_ref h) as [[a [x|i]]|]; auto.
  - unfold entrance. destruct (keep p (Free a)); [|reflexivity].
    intros [d E]; unfold assignment_boundary,complete_assignment; now rewrite E.
  - unfold entrance; destruct (keep p (Local a) && (increment p (Local a) <=? i)); reflexivity.
Qed.
Lemma complete_assignment_raw C rho M :
  FreeSupported C M -> forall p,
  boundary_raw all_axes (assignment_boundary (complete_assignment C rho)) p M =
  boundary_raw all_axes (assignment_boundary rho) p M.
Proof.
  induction M as [h|c M IHargs IH] using tape_ind; intros HS p.
  - exact (complete_assignment_leaf C rho p h HS).
  - apply free_supported_prepend in HS as [Ha Hm].
    unfold boundary_raw at 1 2; rewrite !edit_prepend.
    assert (E: map_opt (boundary_raw all_axes (assignment_boundary (complete_assignment C rho)) p) (args c) =
               map_opt (boundary_raw all_axes (assignment_boundary rho) p) (args c)).
    { apply map_opt_agree,Forall_forall; intros u Hu.
      apply Forall_forall with (x:=u) in IHargs; [|exact Hu].
      apply Forall_forall with (x:=u) in Ha; auto. }
    change (map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary (complete_assignment C rho))) p) (args c) =
               map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p) (args c)) in E.
    rewrite E.
    destruct (map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p) (args c)); simpl; [|reflexivity].
    destruct (boundary_advance all_axes (shape c) p) as [q|]; [|reflexivity].
    unfold boundary_raw in IH; now rewrite (IH Hm q).
Qed.
Theorem complete_assignment_typed C rho M T :
  HasType C M T -> assignment_apply (complete_assignment C rho) M=assignment_apply rho M.
Proof.
  intro HT; unfold assignment_apply,boundary_apply.
  now rewrite complete_assignment_raw by (eapply typed_free_support; exact HT).
Qed.

Lemma lookup_local_total_native {A} (f:A->A) L i :
  i < length L -> exists d, lookup_local f L i=Some d.
Proof.
  revert i; induction L as [|d L IH]; intros [|i] H; simpl in *; try lia.
  - exists (f d); reflexivity.
  - destruct (IH i ltac:(lia)) as [e E]. rewrite E; exists (f e); reflexivity.
Qed.
Theorem complete_assignment_grade_scoped C D rho :
  SealCompatibleAssignment C D rho ->
  GradeScopedAssignment (cdepth C) (cdepth D) (complete_assignment C rho).
Proof.
  intros H a [x|i] HS.
  - destruct (declared_lookup C a (FVar x)) as [d|] eqn:E.
    + rewrite complete_assignment_declared with (d:=d) by exact E.
      exact (seal_compatible_declared_support C D rho H a (FVar x) d E).
    + unfold complete_assignment; rewrite E; destruct a; reflexivity.
  - assert (HL : exists d, declared_lookup C a (BVar i)=Some d).
    { destruct a; apply lookup_local_total_native;
      apply Nat.ltb_lt; exact HS. }
    destruct HL as [d E].
    rewrite complete_assignment_declared with (d:=d) by exact E.
    exact (seal_compatible_declared_support C D rho H a (BVar i) d E).
Qed.

Theorem seal_compatible_scope_typed C D rho M T :
  SealCompatibleAssignment C D rho -> HasType C M T ->
  exists U, assignment_apply rho M=Some U /\ scoped Term (cdepth D) U=true.
Proof.
  intros H HT.
  destruct (grade_assignment_preserves_scope (complete_assignment C rho)
     (cdepth C) (cdepth D) Term M (complete_assignment_grade_scoped C D rho H)
     (proj1 (proj2 (native_typing_scope C M T HT)))) as [U [E HU]].
  rewrite complete_assignment_typed with (T:=T) in E by exact HT.
  exists U; auto.
Qed.

(** The stage part of every pointwise typed assignment is a semantic
    membership action. This proof uses only actual declared stage images,
    not arbitrary substitution preservation for dependent typing. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary NativeComprehension NativeMembership NativeStageValuation.
Import ListNotations Algebraic.

Definition assignment_stage_map (rho:Assignment) (s:StageExpr) : StageExpr :=
  match base s with
  | Ordinal _ => s
  | StageVar v =>
    let t := rho Stage v in mkStage (base t) (offset t + offset s)
  end.

Lemma assignment_identity_entrance a v :
  entrance identity_action a v=Some v.
Proof.
  destruct v; cbn [entrance identity_action keep increment].
  - reflexivity.
  - now rewrite Nat.sub_0_r.
Qed.

Lemma assignment_stage_apply_exact rho s :
  assignment_apply rho (stage s)=Some (stage (assignment_stage_map rho s)).
Proof.
  change (checked (boundary_leaf (assignment_boundary rho) identity_action (StageCoord Atom s)) =
    Some (stage (assignment_stage_map rho s))).
  destruct s as [[n|v] off]; [reflexivity|].
  cbn [boundary_leaf coord_ref base].
  rewrite assignment_identity_entrance.
  cbn [assignment_boundary image_as_tm lift_image path_depth identity_action increment fst].
  unfold assignment_stage_map; cbn [base offset].
  destruct (rho Stage v) as [[j|[x|i]] k]; try reflexivity.
  change (checked (Some (stage (mkStage (StageVar (BVar (i+0))) (k+off)))) =
    Some (stage (mkStage (StageVar (BVar i)) (k+off)))).
  now rewrite Nat.add_0_r.
Qed.

Theorem assignment_stage_map_exact rho s :
  assignment_stage rho s=Some (assignment_stage_map rho s).
Proof. unfold assignment_stage; now rewrite assignment_stage_apply_exact. Qed.

Theorem assignment_stage_decl_map_exact rho d :
  assignment_stage_decl rho d=Some (map_stage_decl (assignment_stage_map rho) d).
Proof.
  unfold assignment_stage_decl,map_stage_decl.
  rewrite assignment_stage_map_exact.
  assert (E:forall ls, map_opt (assignment_stage rho) ls=Some (map (assignment_stage_map rho) ls)).
  { induction ls; [reflexivity|].
    cbn [map_opt map]; now rewrite assignment_stage_map_exact,IHls. }
  cbn [bind_opt]; now rewrite E.
Qed.

Definition assignment_pull_free (rho:Assignment) F B x :=
  eval_stage F B (rho Stage (FVar x)).
Definition assignment_pull_local (rho:Assignment) F B i :=
  eval_stage F B (rho Stage (BVar i)).

Lemma assignment_stage_eval rho F B s :
  eval_stage F B (assignment_stage_map rho s)=
  eval_stage (assignment_pull_free rho F B) (assignment_pull_local rho F B) s.
Proof.
  destruct s as [[n|[x|i]] off]; [reflexivity| |];
    unfold assignment_stage_map,assignment_pull_free,assignment_pull_local,eval_stage,ord_add;
    cbn [base offset];
    [destruct (rho Stage (FVar x)) as [[n|[y|j]] k]|
     destruct (rho Stage (BVar i)) as [[n|[y|j]] k]];
    cbn [base offset ord_tier ord_fin]; f_equal; lia.
Qed.

Lemma assignment_lookup_local_total {A} (f:A->A) L i :
  i < length L -> exists d, lookup_local f L i=Some d.
Proof.
  revert i; induction L as [|x xs IH]; intros [|i] Hi; simpl in *; try lia.
  - now exists (f x).
  - destruct (IH i) as [d E]; [lia|]. rewrite E. now exists (f d).
Qed.

Lemma assignment_stage_member_image C D rho v d :
  TypedAssignment C D rho -> declared_lookup C Stage v=Some d ->
  Member D Stage (map_stage_decl (assignment_stage_map rho) d) (rho Stage v).
Proof.
  intros [_ [_ H]] HL.
  destruct (H Stage v d HL) as [e [E HM]].
  change (assignment_stage_decl rho d=Some e) in E.
  rewrite assignment_stage_decl_map_exact in E; inversion E; subst; exact HM.
Qed.

Lemma assignment_stage_wf rho C D s :
  TypedAssignment C D rho -> StageWf C s -> StageWf D (assignment_stage_map rho s).
Proof.
  intros H [Hs Hfree].
  destruct s as [[n|[x|i]] off].
  - split; [reflexivity|exact I].
  - destruct Hfree as [d [_ HD]].
    pose proof (assignment_stage_member_image _ _ _ (FVar x) d H HD) as [_ [HM _]].
    unfold assignment_stage_map; cbn [base offset]; destruct (rho Stage (FVar x)) as [b k]; exact HM.
  - change ((i <? depth_stage C)=true) in Hs. apply Nat.ltb_lt in Hs.
    destruct (assignment_lookup_local_total (lift_decl 1 0) (local_decls (stages C)) i Hs) as [d HD].
    pose proof (assignment_stage_member_image _ _ _ (BVar i) d H HD) as [_ [HM _]].
    unfold assignment_stage_map; cbn [base offset]; destruct (rho Stage (BVar i)) as [b k]; exact HM.
Qed.

Lemma assignment_stage_valid_pullback C D rho F B :
  TypedAssignment C D rho -> ValidStageVal D F B ->
  ValidStageVal C (assignment_pull_free rho F B) (assignment_pull_local rho F B).
Proof.
  intros HT HV.
  set (G:=assignment_pull_free rho F B).
  set (H:=assignment_pull_local rho F B).
  assert (E:forall s, eval_stage F B (assignment_stage_map rho s)=eval_stage G H s)
    by (intro s; apply assignment_stage_eval).
  split.
  - intros x d Hlt HL.
    pose proof (assignment_stage_member_image _ _ _ (FVar x) d HT HL) as [_ [_ [_ HS]]].
    specialize (HS F B HV).
    apply (proj1 (sat_decl_closed_local G H (fun _=>ord_zero) x d (G x)
      (proj2 (stage_lookup_key _ _ _ (proj1 HT) HL)))).
    apply (proj1 (sat_decl_stage_action _ _ _ _ _ _ _ E)); exact HS.
  - intros i d Hi HL.
    pose proof (assignment_stage_member_image _ _ _ (BVar i) d HT HL) as [_ [_ [_ HS]]].
    apply (proj1 (sat_decl_stage_action _ _ _ _ _ _ _ E)); now apply HS.
Qed.

Theorem typed_assignment_stage_action C D rho :
  TypedAssignment C D rho -> StageMembershipAction C D (assignment_stage_map rho).
Proof.
  intro HT; constructor.
  - intros s H; eapply assignment_stage_wf; eauto.
  - intros F B HV. exists (assignment_pull_free rho F B),(assignment_pull_local rho F B).
    split; [eapply assignment_stage_valid_pullback; eauto|apply assignment_stage_eval].
Qed.

Corollary typed_assignment_stage_formation C D rho d r :
  TypedAssignment C D rho -> Formation C Stage d r ->
  Formation D Stage (map_stage_decl (assignment_stage_map rho) d) (assignment_stage_map rho r).
Proof.
  intros HA [_ [-> HI]]. split; [exact (proj1 (proj2 HA))|].
  split; [reflexivity|]. eapply stage_action_formation; [apply typed_assignment_stage_action; exact HA|exact HI].
Qed.

Corollary typed_assignment_stage_member C D rho d p :
  TypedAssignment C D rho -> Member C Stage d p ->
  Member D Stage (map_stage_decl (assignment_stage_map rho) d) (assignment_stage_map rho p).
Proof.
  intros HA [_ HM]; split; [exact (proj1 (proj2 HA))|].
  eapply stage_action_member; [apply typed_assignment_stage_action; exact HA|exact HM].
Qed.
