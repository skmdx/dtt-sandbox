(** * Sort-indexed formation and membership over the native kernel.

    Domain and element types are selected by their axis: stage elements
    are stage expressions, not arbitrary terms, whereas term elements are
    terms. The formation judgment is independent of actual membership:
    a stage declaration can be inhabited valuation by valuation without
    having a single syntactic element uniform over all valuations. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition DomainAt (a : Axis) : Type :=
  match a with Stage => StageDecl | Term => tm end.
Definition ElementAt (a : Axis) : Type :=
  match a with Stage => StageExpr | Term => tm end.

Definition pack_domain (a : Axis) : DomainAt a -> Domain :=
  match a with Stage => StageDomain | Term => TermDomain end.
Definition pack_element (a : Axis) : ElementAt a -> tm :=
  match a with Stage => stage | Term => fun p => p end.

Definition Formation (C : Context) (a : Axis) :
    DomainAt a -> StageExpr -> Prop :=
  match a with
  | Stage => fun d s => WfCtx C /\ s = upper d /\ Inhabited C d
  | Term => fun A s => HasType C A (univ s)
  end.

Definition Member (C : Context) (a : Axis) :
    DomainAt a -> ElementAt a -> Prop :=
  match a with
  | Stage => fun d s => WfCtx C /\ StageIn C s d
  | Term => fun A p => HasType C p A
  end.

Theorem formation_check C a (d : DomainAt a) s :
  Formation C a d s <-> Check C (pack_domain a d) (inl s).
Proof.
  destruct a; simpl.
  - split.
    + intros [HW [E HI]]; apply check_stg; [exact HW|now split].
    + inversion 1; subst; now split.
  - split; [intro H; exact (check_tm C d (inl s) H)|].
    inversion 1; subst; assumption.
Qed.

Theorem member_check C a (d : DomainAt a) (p : ElementAt a) :
  Member C a d p <-> Check C (pack_domain a d) (inr (pack_element a p)).
Proof.
  destruct a; simpl.
  - split.
    + intros [HW HP]; apply check_stg; [exact HW|now exists p].
    + inversion 1; subst. split; [assumption|].
      match goal with H : StageCheck _ _ _ |- _ =>
        destruct H as [s [E HP]]; inversion E; subst; exact HP end.
  - split; [intro H; exact (check_tm C d (inr p) H)|].
    inversion 1; subst; assumption.
Qed.

Theorem member_raw_check C a (d : DomainAt a) t :
  Check C (pack_domain a d) (inr t) <->
  exists p : ElementAt a, t = pack_element a p /\ Member C a d p.
Proof.
  split.
  - destruct a; simpl; intro H.
    + inversion H; subst. match goal with H : StageCheck _ _ _ |- _ =>
        destruct H as [s [E HS]]; exists s; split; [exact E|split; assumption] end.
    + exists t; split; [reflexivity|]. inversion H; subst; assumption.
  - intros [p [-> H]]. now apply member_check.
Qed.

Lemma pack_domain_axis a (d : DomainAt a) :
  domain_axis (pack_domain a d) = a.
Proof. destruct a; reflexivity. Qed.

Lemma pack_element_inj a (p q : ElementAt a) :
  pack_element a p = pack_element a q -> p=q.
Proof. destruct a; simpl; [intro H; now inversion H|auto]. Qed.

Lemma stage_formation_unique C d s t :
  Formation C Stage d s -> Formation C Stage d t -> s = t.
Proof. intros [_ [-> _]] [_ [-> _]]; reflexivity. Qed.

(** Free declaration addition has exactly the existing empty-local and
    padding policy; local comprehension does not erase local declarations. *)
Inductive DeclarationMode : Type :=
| LocalDeclaration
| FreeDeclaration (stage_padding term_padding : nat).

Definition extension_allowed (mode : DeclarationMode) (C : Context) : Prop :=
  match mode with
  | LocalDeclaration => True
  | FreeDeclaration _ _ => depth_stage C = 0 /\ depth_term C = 0
  end.

Definition extend_declaration (C : Context) (mode : DeclarationMode)
    (a : Axis) (d : DomainAt a) : Context :=
  match mode with
  | LocalDeclaration => push_local (pack_domain a d) C
  | FreeDeclaration rs rt => pad_ctx rs rt (push_free (pack_domain a d) C)
  end.

Definition DeclarationExtension C mode a (d : DomainAt a) C' : Prop :=
  extension_allowed mode C /\
  (exists s, Formation C a d s) /\
  C' = extend_declaration C mode a d.

Lemma declaration_extension_deterministic C k a (d : DomainAt a) D E :
  DeclarationExtension C k a d D -> DeclarationExtension C k a d E -> D=E.
Proof. intros [_ [_ ->]] [_ [_ ->]]; reflexivity. Qed.

Inductive FormationContext : Context -> Prop :=
| fc_empty s t : FormationContext (emp_ctx s t)
| fc_extend C mode a (d : DomainAt a) C' :
    FormationContext C -> DeclarationExtension C mode a d C' ->
    FormationContext C'.

Lemma formation_context_wf C a (d:DomainAt a) s :
  Formation C a d s -> WfCtx C.
Proof. destruct a; simpl; [tauto|eauto using typing_context_wf]. Qed.

Lemma member_context_wf C a (d:DomainAt a) p :
  Member C a d p -> WfCtx C.
Proof. destruct a; simpl; [tauto|eauto using typing_context_wf]. Qed.

Lemma declaration_extension_wf C k a (d:DomainAt a) D :
  DeclarationExtension C k a d D -> WfCtx D.
Proof.
  intros [HP [[s HF] ->]].
  pose proof (formation_context_wf _ _ _ _ HF) as HW.
  apply formation_check in HF. destruct k; simpl in *.
  - eapply ctx_local; eauto.
  - destruct HP; eapply ctx_free_pad; eauto.
Qed.

Theorem formation_context_equiv C : FormationContext C <-> WfCtx C.
Proof.
  split.
  - induction 1; [constructor|eauto using declaration_extension_wf].
  - intro HW. induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
    + constructor.
    + destruct d as [d|A].
      * eapply (fc_extend C (FreeDeclaration rs rt) Stage d); [exact IHHW|].
        split; [now split|split; [exists s; now apply formation_check|reflexivity]].
      * eapply (fc_extend C (FreeDeclaration rs rt) Term A); [exact IHHW|].
        split; [now split|split; [exists s; now apply formation_check|reflexivity]].
    + destruct d as [d|A].
      * eapply (fc_extend C LocalDeclaration Stage d); [exact IHHW|].
        split; [exact I|split; [exists s; now apply formation_check|reflexivity]].
      * eapply (fc_extend C LocalDeclaration Term A); [exact IHHW|].
        split; [exact I|split; [exists s; now apply formation_check|reflexivity]].
Qed.

Lemma stage_member_formation C d p :
  Member C Stage d p -> Formation C Stage d (upper d).
Proof.
  intros [HW [_ [HD HV]]]; split; [exact HW|split; [reflexivity|split; [exact HD|]]].
  intros F B H; exists (eval_stage F B p); now apply HV.
Qed.

(** Declaration lookup genuinely implies membership, including the stage
    valuation rule.  A free declaration is locally closed; its stored
    constraint can therefore be evaluated in any local valuation. *)
Definition declared_layer (a:Axis) (C:Context) : Layer (DomainAt a) :=
  match a return Layer (DomainAt a) with Stage => stages C | Term => terms C end.
Definition lift_decl_at (a:Axis) : DomainAt a -> DomainAt a :=
  match a return DomainAt a -> DomainAt a with Stage => lift_decl 1 0 | Term => lift Term 1 0 end.
Definition reference_element (a:Axis) : Ref -> ElementAt a :=
  match a return Ref -> ElementAt a with Stage => fun v => mkStage (StageVar v) 0 | Term => var end.
Definition declared_lookup C a (v:Ref) : option (DomainAt a) :=
  match v with
  | FVar x => lookup_free (free_decls (declared_layer a C)) x
  | BVar i => lookup_local (lift_decl_at a) (local_decls (declared_layer a C)) i
  end.

Lemma membership_lookup_local_bound {V} (f:V->V) L i d :
  lookup_local f L i = Some d -> i < length L.
Proof.
  revert i d; induction L as [|u L IH]; intros [|i] d H; cbn in *; try discriminate; try lia.
  destruct (lookup_local f L i) eqn:E; cbn in H; try discriminate.
  pose proof (IH _ _ E); lia.
Qed.

Lemma stage_lookup_key C x d :
  WfCtx C -> lookup_free (free_decls (stages C)) x = Some d ->
  d_lt x (next_free (stages C)) /\ DeclClosedBelow x d.
Proof.
  intros HW HL. pose proof (wfctx_free_order _ HW) as H.
  unfold FreeStageOrder in H; apply Forall_forall with (x:=(x,d)) in H; [exact H|].
  now apply lookup_free_in_native.
Qed.

Lemma term_lookup_key C :
  WfCtx C -> forall x A, lookup_free (free_decls (terms C)) x=Some A ->
  d_lt x (next_free (terms C)).
Proof.
  intro HW. induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
  - intros; discriminate.
  - intros x T HL. destruct d as [D|A].
    + change (lookup_free (free_decls (terms C)) x=Some T) in HL.
      change (d_lt x (d_shift (next_free (terms C)) (Z.of_nat rt))).
      apply d_lt_shift_native; eauto.
    + change ((if d_eqb x (next_free (terms C)) then Some A else lookup_free (free_decls (terms C)) x)=Some T) in HL.
      destruct (d_eqb x (next_free (terms C))) eqn:E.
      * apply d_eqb_true_native in E; subst x. apply d_lt_next_native.
      * apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 (IHHW x T HL)).
  - destruct d; exact IHHW.
Qed.

Lemma member_decl_wf_mono C D e :
  depth_stage C <= depth_stage D ->
  (forall x d, d_lt x (next_free (stages C)) ->
    lookup_free (free_decls (stages C)) x=Some d ->
    d_lt x (next_free (stages D)) /\ lookup_free (free_decls (stages D)) x=Some d) ->
  StageDeclWf C e -> StageDeclWf D e.
Proof.
  intros Hdep Hfree.
  assert (H : forall s, StageWf C s -> StageWf D s).
  { intros [[n|[x|i]] off] [Hs Hf]; split; cbn [base] in *; try reflexivity; try exact I.
    - destruct Hf as [d [Hx Hd]]. exists d; auto.
    - change ((i <? depth_stage C)=true) in Hs.
      change ((i <? depth_stage D)=true).
      apply Nat.ltb_lt in Hs; apply Nat.ltb_lt; lia. }
  intros [Hu Hl]; split; [auto|]. eapply Forall_impl; [|exact Hl]; auto.
Qed.

Lemma member_decl_wf_free_pad C d rs rt e :
  StageDeclWf C e -> StageDeclWf (pad_ctx rs rt (push_free d C)) e.
Proof.
  eapply member_decl_wf_mono; [destruct d; reflexivity|].
  intros x d' Hx HL. destruct d.
  - split; [apply d_lt_shift_native; exact (d_lt_shift_native _ _ 1 Hx)|].
    change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x)=Some d').
    rewrite d_eqb_false_lt_native; assumption.
  - split; [now apply d_lt_shift_native|exact HL].
Qed.

Lemma member_decl_wf_push_stage C d e :
  StageDeclWf C e -> StageDeclWf (push_local (StageDomain d) C) (lift_decl 1 0 e).
Proof.
  assert (H : forall s, StageWf C s -> StageWf (push_local (StageDomain d) C) (lift_stage 1 0 s)).
  { intros [[n|[x|i]] off] [Hs Hf]; cbn [lift_stage lift_ref base] in *.
    - split; [reflexivity|exact I].
    - split; [reflexivity|exact Hf].
    - split; [|exact I].
      change ((i <? depth_stage C)=true) in Hs.
      change (((i+1) <? S (depth_stage C))=true).
      apply Nat.ltb_lt in Hs; apply Nat.ltb_lt; lia. }
  destruct e as [lim up lows]; intros [Hu Hl].
  unfold StageDeclWf; cbn [lift_decl upper lowers]; split; [auto|].
  rewrite Forall_map. eapply Forall_impl; [|exact Hl]; auto.
Qed.

Theorem stage_lookup_domain_wf C :
  WfCtx C ->
  (forall x d, lookup_free (free_decls (stages C)) x=Some d -> StageDeclWf C d) /\
  (forall i d, lookup_local (lift_decl 1 0) (local_decls (stages C)) i=Some d -> StageDeclWf C d).
Proof.
  intro HW. induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
  - split; intros; [discriminate|destruct i; discriminate].
  - destruct IHHW as [HF HL]. split.
    + intros x v E. destruct d as [d|A].
      * change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x)=Some v) in E.
        destruct (d_eqb x (next_free (stages C))) eqn:Ex.
        -- inversion E; subst v. apply member_decl_wf_free_pad.
           exact (proj1 (checked_stage_inhabited _ _ _ c)).
        -- apply member_decl_wf_free_pad; eauto.
      * apply member_decl_wf_free_pad; eauto.
    + intros i v E. apply membership_lookup_local_bound in E.
      destruct d; change (i < depth_stage C) in E; lia.
  - destruct IHHW as [HF HL]. destruct d as [d|A].
    + split.
      * intros x v E. eapply (member_decl_wf_mono C (push_local (StageDomain d) C) v).
        -- change (depth_stage C <= S (depth_stage C)); lia.
        -- intros; now split.
        -- exact (HF x v E).
      * intros [|i] v E.
        -- change (Some (lift_decl 1 0 d) = Some v) in E.
           inversion E; subst v; apply member_decl_wf_push_stage.
           exact (proj1 (checked_stage_inhabited _ _ _ c)).
        -- change (option_map (lift_decl 1 0) (lookup_local (lift_decl 1 0) (local_decls (stages C)) i)=Some v) in E.
           destruct (lookup_local (lift_decl 1 0) (local_decls (stages C)) i) as [d'|] eqn:Ed; try discriminate.
           inversion E; subst v; apply member_decl_wf_push_stage; eauto.
    + split; assumption.
Qed.

Lemma eval_stage_closed_local F B B' k s :
  StageClosedBelow k s -> eval_stage F B s = eval_stage F B' s.
Proof. destruct s as [[n|[x|i]] off]; cbn [StageClosedBelow eval_stage base offset]; intuition. Qed.

Lemma sat_decl_closed_local F B B' k d v :
  DeclClosedBelow k d -> sat_decl F B v d <-> sat_decl F B' v d.
Proof.
  intros [Hu Hl]; unfold sat_decl.
  rewrite (eval_stage_closed_local F B B' k _ Hu), !Forall_forall.
  split; intros [Hlim [Hup Hlo]]; split; [exact Hlim|split; [exact Hup|]|exact Hlim|split; [exact Hup|]]; intros s Hs.
  - rewrite <- (eval_stage_closed_local F B B' k s); [auto|eapply Forall_forall; eauto].
  - rewrite (eval_stage_closed_local F B B' k s); [auto|eapply Forall_forall; eauto].
Qed.

Theorem declaration_lookup_member C a v (d:DomainAt a) :
  WfCtx C -> declared_lookup C a v=Some d ->
  Member C a d (reference_element a v).
Proof.
  intros HW HL. destruct a; destruct v as [x|i]; simpl in *.
  - destruct (stage_lookup_key _ _ _ HW HL) as [Hkey Hclosed].
    split; [exact HW|]. split.
    + split; [reflexivity|exists d; auto].
    + split.
      * eapply (proj1 (stage_lookup_domain_wf _ HW)); exact HL.
      * intros F B [HF HB].
        assert (E: eval_stage F B (mkStage (StageVar (FVar x)) 0) = F x).
        { unfold eval_stage,ord_add; simpl; destruct (F x); simpl; f_equal; lia. }
        rewrite E. apply (proj1 (sat_decl_closed_local F (fun _ => ord_zero) B x _ _ Hclosed)).
        exact (HF x d Hkey HL).
  - pose proof (membership_lookup_local_bound _ _ _ _ HL) as Hlen.
    split; [exact HW|]. split.
    + split; [apply Nat.ltb_lt; exact Hlen|exact I].
    + split.
      * eapply (proj2 (stage_lookup_domain_wf _ HW)); exact HL.
      * intros F B [_ HB].
        assert (E: eval_stage F B (mkStage (StageVar (BVar i)) 0) = B i).
        { unfold eval_stage,ord_add; simpl; destruct (B i); simpl; f_equal; lia. }
        rewrite E. exact (HB i d Hlen HL).
  - apply h_head; [exact HW|]. split; [eapply term_lookup_key; eauto|exact HL].
  - apply h_head; assumption.
Qed.

(** The newly declared name is a distinguished member of the transported
    domain, with exactly one lift for a local declaration and none for a
    free declaration. Padding reserves names but does not change the name
    which was just declared. *)
Definition extension_reference C mode a : Ref :=
  match mode with
  | LocalDeclaration => BVar 0
  | FreeDeclaration _ _ => FVar (next_free (declared_layer a C))
  end.
Definition extension_domain mode a (d : DomainAt a) : DomainAt a :=
  match mode with
  | LocalDeclaration => lift_decl_at a d
  | FreeDeclaration _ _ => d
  end.

Lemma extension_reference_lookup C mode a (d:DomainAt a) :
  declared_lookup (extend_declaration C mode a d) a (extension_reference C mode a)
    = Some (extension_domain mode a d).
Proof.
  assert (E : forall x:D, d_eqb x x=true).
  { intro x; unfold d_eqb,d_diff; rewrite Z.sub_diag; reflexivity. }
  destruct mode,a; cbn [declared_lookup extend_declaration declared_layer extension_reference
    extension_domain pack_domain lift_decl_at push_free push_local pad_ctx pad_layer
    append_free append_local terms stages local_decls free_decls lookup_free lookup_local];
    try rewrite E; reflexivity.
Qed.

Theorem declaration_extension_member C mode a (d:DomainAt a) C' :
  DeclarationExtension C mode a d C' ->
  Member C' a (extension_domain mode a d)
    (reference_element a (extension_reference C mode a)).
Proof.
  intro HE. apply declaration_lookup_member.
  - eapply declaration_extension_wf; exact HE.
  - destruct HE as [_ [_ ->]]. apply extension_reference_lookup.
Qed.

