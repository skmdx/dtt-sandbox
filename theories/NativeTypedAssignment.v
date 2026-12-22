(** Pointwise typed assignments and local comprehension.  These certify
    images of declared variables, not yet arbitrary judgment substitution. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeComprehension
 NativeBoundary NativeStageValuation NativeAssignmentNaturality NativeTypingScope NativeTypingScopeTransfer NativeCanonicityShapes
 NativeStageWeakening NativeTermWeakening.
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
  intro HC. assert (HP : WfCtx (project_ctx (Seal mode) C)) by now apply NativeContextProjection.native_project_wf.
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
