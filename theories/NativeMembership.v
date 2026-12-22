(** * Visibility and membership in a graded declaration family.
    No logical principle of functional extensionality is required. Visibility
    is an ideal of a decidable poset, not an arbitrary collection of flags.
    Declaration families preserve unrelated grades by construction. *)
From Stdlib Require Import List Bool Arith Lia Eqdep_dec.
From VTape Require Import AlgebraicKernel.
Import ListNotations.

Record GradeOrder (G : Type) := mkGradeOrder {
  grade_le : G -> G -> bool;
  grade_refl : forall a, grade_le a a = true;
  grade_trans : forall a b c, grade_le a b = true -> grade_le b c = true -> grade_le a c = true;
  grade_antisym : forall a b, grade_le a b = true -> grade_le b a = true -> a = b
}.
Arguments grade_le {G} _ _ _.
Arguments grade_refl {G} _ _.
Arguments grade_trans {G} _ _ _ _ _ _.
Arguments grade_antisym {G} _ _ _ _ _.
Definition grade_eq_dec {G} (P : GradeOrder G) (a b : G) : {a=b}+{a<>b}.
Proof.
  destruct (grade_le P a b && grade_le P b a) eqn:E.
  - apply andb_true_iff in E as [E F]. left; eapply grade_antisym; eauto.
  - right; intros ->. rewrite grade_refl in E; discriminate.
Defined.

Record Visibility {G} (P : GradeOrder G) := mkVisibility {
  visible : G -> bool;
  visible_lower : forall a b, grade_le P a b = true -> visible b=true -> visible a=true
}.
Arguments mkVisibility {G} P _ _.
Arguments visible {G P} _ _.
Arguments visible_lower {G P} _ _ _ _ _.
Definition visibility_eq {G P} (V W : @Visibility G P) : Prop :=
  forall g, visible V g = visible W g.
Definition visibility_le {G P} (V W : @Visibility G P) : Prop :=
  forall g, visible V g = true -> visible W g=true.

Section VisibilityLaws.
 Context {G} (P : GradeOrder G).
 Definition full_visibility : Visibility P.
 Proof. refine (mkVisibility P (fun _=>true) _); auto. Defined.
 Definition empty_visibility : Visibility P.
 Proof. refine (mkVisibility P (fun _=>false) _); auto. Defined.
 Definition principal_visibility (a:G) : Visibility P.
 Proof. refine (mkVisibility P (fun b=>grade_le P b a) _); eauto using grade_trans. Defined.
 Definition meet_visibility (V W : Visibility P) : Visibility P.
 Proof.
   refine (mkVisibility P (fun g=>visible V g && visible W g) _).
   intros a b H E. apply andb_true_iff in E as [E F]; apply andb_true_iff.
   split; eauto using visible_lower.
 Defined.
 Definition join_visibility (V W : Visibility P) : Visibility P.
 Proof.
   refine (mkVisibility P (fun g=>visible V g || visible W g) _).
   intros a b H E. apply orb_true_iff in E as [E|F]; apply orb_true_iff;
     [left|right]; eauto using visible_lower.
 Defined.
 Lemma visibility_meet_glb V W X :
   visibility_le X (meet_visibility V W) <->
   visibility_le X V /\ visibility_le X W.
 Proof.
   unfold visibility_le; cbn. split.
   - intro H; split; intros g E; specialize (H g E); now apply andb_true_iff in H.
   - intros [H I] g E; apply andb_true_iff; auto.
 Qed.
 Lemma visibility_join_lub V W X :
   visibility_le (join_visibility V W) X <->
   visibility_le V X /\ visibility_le W X.
 Proof.
   unfold visibility_le; cbn. split.
   - intros H; split; intros g E; apply H; now rewrite E, ?orb_true_r.
   - intros [H I] g E; apply orb_true_iff in E as [E|E]; auto.
 Qed.
 Lemma visibility_principal_le a V :
   visibility_le (principal_visibility a) V <-> visible V a=true.
 Proof.
   split.
   - intro H. apply H; apply grade_refl.
   - intros H b E. exact (visible_lower V b a E H).
 Qed.
 Lemma visibility_meet_assoc V W X :
   visibility_eq (meet_visibility (meet_visibility V W) X)
                 (meet_visibility V (meet_visibility W X)).
 Proof. intro g; cbn; symmetry; apply andb_assoc. Qed.
 Lemma visibility_meet_comm V W :
   visibility_eq (meet_visibility V W) (meet_visibility W V).
 Proof. intro g; cbn; apply andb_comm. Qed.
 Lemma visibility_meet_full V :
   visibility_eq (meet_visibility V full_visibility) V.
 Proof. intro g; cbn; now rewrite andb_true_r. Qed.
 Lemma visibility_meet_empty V :
   visibility_eq (meet_visibility V empty_visibility) empty_visibility.
 Proof. intro g; cbn; now rewrite andb_false_r. Qed.
 Lemma visibility_meet_idem V :
   visibility_eq (meet_visibility V V) V.
 Proof. intro g; cbn; apply andb_diag. Qed.
End VisibilityLaws.

(** The list at a grade may have its own declaration type. The family is
    newest-first within each grade, so restriction preserves local indices
    rather than recomputing them from an interleaved list. *)
Definition GradeFamily {G : Type} (F : G -> Type) := forall g, list (F g).
Definition family_eq {G F} (C D : @GradeFamily G F) := forall g, C g = D g.
Definition grade_member {G F} (C : @GradeFamily G F) g (d:F g) := In d (C g).
Definition grade_indexed {G F} (C : @GradeFamily G F) g i (d:F g) :=
  nth_error (C g) i = Some d.
Definition grade_count {G F} (C : @GradeFamily G F) g := length (C g).
Definition restrict_family {G P F} (V : @Visibility G P) (C : @GradeFamily G F) : GradeFamily F :=
  fun g => if visible V g then C g else [].
Definition extend_family {G} (P : GradeOrder G) {F} (C : @GradeFamily G F)
    a (d:F a) : GradeFamily F :=
  fun b => match grade_eq_dec P a b with
           | left E => eq_rect a F d b E :: C b
           | right _ => C b
           end.

Section Membership.
 Context {G} (P : GradeOrder G).
 Context {F : G -> Type}.
 Lemma extend_same (C : GradeFamily F) a d :
   extend_family P C a d a = d::C a.
 Proof.
   unfold extend_family; destruct (grade_eq_dec P a a) as [E|E]; [|contradiction].
   replace E with (eq_refl a) by (apply UIP_dec; apply grade_eq_dec, P).
   reflexivity.
 Qed.
 Lemma extend_other (C : GradeFamily F) a d b :
   a<>b -> extend_family P C a d b=C b.
 Proof. unfold extend_family; destruct (grade_eq_dec P a b); congruence. Qed.
 Lemma restrict_member (V : Visibility P) (C : GradeFamily F) g d :
   grade_member (restrict_family V C) g d <-> visible V g=true /\ grade_member C g d.
 Proof. unfold grade_member,restrict_family. destruct (visible V g); cbn; intuition discriminate. Qed.
 Lemma restrict_indexed (V : Visibility P) (C : GradeFamily F) g i d :
   grade_indexed (restrict_family V C) g i d <-> visible V g=true /\ grade_indexed C g i d.
 Proof.
   unfold grade_indexed,restrict_family. destruct (visible V g); cbn; [tauto|].
   destruct i; cbn; intuition discriminate.
 Qed.
 Lemma extend_member_here (C : GradeFamily F) a d e :
   grade_member (extend_family P C a d) a e <-> d=e \/ grade_member C a e.
 Proof. unfold grade_member; rewrite extend_same; reflexivity. Qed.
 Lemma extend_new (C : GradeFamily F) a d :
   grade_indexed (extend_family P C a d) a 0 d.
 Proof. unfold grade_indexed; now rewrite extend_same. Qed.
 Lemma extend_old (C : GradeFamily F) a d e i :
   grade_indexed (extend_family P C a d) a (S i) e <-> grade_indexed C a i e.
 Proof. unfold grade_indexed; rewrite extend_same; reflexivity. Qed.
 Lemma extend_unrelated (C : GradeFamily F) a d b i e :
   a<>b -> (grade_indexed (extend_family P C a d) b i e <-> grade_indexed C b i e).
 Proof. unfold grade_indexed; intro H; now rewrite extend_other. Qed.
 Lemma restrict_full (C : GradeFamily F) :
   family_eq (restrict_family (full_visibility P) C) C.
 Proof. intro g; reflexivity. Qed.
 Lemma restrict_empty (C : GradeFamily F) :
   family_eq (restrict_family (empty_visibility P) C) (fun _=>[]).
 Proof. intro g; reflexivity. Qed.
 Lemma restrict_meet (V W : Visibility P) (C : GradeFamily F) :
   family_eq (restrict_family V (restrict_family W C))
             (restrict_family (meet_visibility P V W) C).
 Proof. intro g; unfold restrict_family; cbn. now destruct (visible V g), (visible W g). Qed.
 Lemma restrict_extend (V : Visibility P) (C : GradeFamily F) a d :
   family_eq (restrict_family V (extend_family P C a d))
             (if visible V a then extend_family P (restrict_family V C) a d
                             else restrict_family V C).
 Proof.
   intro b. destruct (grade_eq_dec P a b) as [->|N].
   - destruct (visible V b) eqn:E; unfold restrict_family; cbn;
     rewrite ?extend_same, ?E; reflexivity.
   - destruct (visible V a); rewrite ?extend_other by exact N;
     unfold restrict_family; destruct (visible V b); now rewrite ?extend_other.
 Qed.
 Lemma restrict_dependency (V : Visibility P) (C : GradeFamily F) a b i (d:F b) :
   visible V a=true -> grade_le P b a=true -> grade_indexed C b i d ->
   grade_indexed (restrict_family V C) b i d.
 Proof. intros H E D; apply restrict_indexed; split; eauto using visible_lower. Qed.
 Lemma restrict_count (V : Visibility P) (C:GradeFamily F) g :
   grade_count (restrict_family V C) g=bit (visible V g)*grade_count C g.
 Proof. unfold grade_count,restrict_family,bit; destruct (visible V g); cbn; lia. Qed.
 Lemma extend_count (C : GradeFamily F) a d b :
   grade_count (extend_family P C a d) b =
   grade_count C b + (if grade_eq_dec P a b then 1 else 0).
 Proof. unfold grade_count. destruct (grade_eq_dec P a b) as [->|N];
   rewrite ?extend_same, ?extend_other by assumption; cbn; lia.
 Qed.
 Definition restriction_action (V : Visibility P) : ScopeAction G :=
   {| keep:=visible V; increment:=fun _=>0 |}.
 Definition extension_action a : ScopeAction G :=
   {| keep:=fun _=>true; increment:=fun b=>if grade_eq_dec P a b then 1 else 0 |}.
 Lemma restrict_count_action (V : Visibility P) (C : GradeFamily F) g :
   grade_count (restrict_family V C) g=run_action (restriction_action V) (grade_count C) g.
 Proof. unfold run_action; cbn; rewrite restrict_count; lia. Qed.
 Lemma extend_count_action (C : GradeFamily F) a d g :
   grade_count (extend_family P C a d) g=run_action (extension_action a) (grade_count C) g.
 Proof. unfold run_action; cbn; rewrite extend_count; lia. Qed.
End Membership.

(** Exactly the existing diamond; the full ideal acts as identity,
    and proper ideals are exactly the five existing SealMode choices. *)
Definition diamond_order : GradeOrder ScopeAxis.
Proof.
 refine (mkGradeOrder ScopeAxis below _ _ _).
 - intros [[]|[]]; reflexivity.
 - intros [[]|[]] [[]|[]] [[]|[]]; cbn; intuition congruence.
 - intros [[]|[]] [[]|[]]; cbn; intuition congruence.
Defined.
Definition seal_visibility m : Visibility diamond_order :=
 mkVisibility diamond_order (seal_mask m) (seal_mask_downset m).
Definition mode_visibility (m : option SealMode) : Visibility diamond_order :=
 match m with None=>full_visibility diamond_order | Some s=>seal_visibility s end.
Lemma mode_visibility_injective m n :
 visibility_eq (mode_visibility m) (mode_visibility n) -> m=n.
Proof.
 destruct m as [m|],n as [n|]; intro H; try reflexivity.
 - f_equal; apply seal_ext; exact H.
 - specialize (H (Local Term)); cbn in H; rewrite seal_mask_proper in H; discriminate.
 - specialize (H (Local Term)); cbn in H; rewrite seal_mask_proper in H; discriminate.
Qed.
Theorem diamond_visibility_exact (V : Visibility diamond_order) :
 exists m, visibility_eq (mode_visibility m) V /\
   forall n, visibility_eq (mode_visibility n) V -> n=m.
Proof.
 assert (H : Downset (visible V)) by (intros a b E H; exact (visible_lower V a b E H)).
 destruct (visible V (Local Term)) eqn:E.
 - exists None. assert (I : visibility_eq (mode_visibility None) V).
   { intro g; cbn. symmetry. apply (H g (Local Term)); [destruct g as [[]|[]]; reflexivity|exact E]. }
   split; [exact I|]. intros n N. apply mode_visibility_injective. intro g; rewrite N,I; reflexivity.
 - destruct (seal_ideal_exact (visible V) H E) as [m [I U]].
   exists (Some m). split; [exact I|].
   intros n N. apply mode_visibility_injective. intro g; rewrite N. symmetry; apply I.
Qed.
Lemma diamond_restrict_seal_action m x g :
 run_action (restriction_action diamond_order (seal_visibility m)) x g=
 run_action (shape_action (Seal m)) x g.
Proof. reflexivity. Qed.
Lemma diamond_restrict_full_action x g :
 run_action (restriction_action diamond_order (full_visibility diamond_order)) x g=x g.
Proof. apply run_identity. Qed.

(** The adapter retains free keys, and records local declarations in the
    existing de Bruijn order. Projection discards inaccessible declarations;
    the empty free cursor is a separate administrative field. *)
Import Algebraic.
Definition context_decl_type (g : ScopeAxis) : Type :=
 match g with
 | Free Stage => (D * StageDecl)%type
 | Free Term => (D * tm)%type
 | Local Stage => StageDecl
 | Local Term => tm
 end.
Definition context_family (C : Context) : GradeFamily context_decl_type :=
 fun g => match g as g' return list (context_decl_type g') with
 | Free Stage => free_decls (stages C)
 | Free Term => free_decls (terms C)
 | Local Stage => local_decls (stages C)
 | Local Term => local_decls (terms C)
 end.
Lemma context_projection_membership C m :
 family_eq (context_family (project_ctx (Seal m) C))
           (restrict_family (seal_visibility m) (context_family C)).
Proof. intros [[]|[]]; reflexivity. Qed.
Lemma context_projection_indexed C m g i d :
 grade_indexed (context_family (project_ctx (Seal m) C)) g i d <->
 seal_mask m g=true /\ grade_indexed (context_family C) g i d.
Proof.
 pose proof (context_projection_membership C m g) as E.
 unfold grade_indexed at 1; rewrite E; apply (restrict_indexed diamond_order (seal_visibility m)).
Qed.

(** Stage extension requires transport of stored term declarations across
    the new stage binder. This is explicitly separated from insertion. *)
Definition rebase_stage_family (C : GradeFamily context_decl_type) : GradeFamily context_decl_type :=
 fun g => match g as g' return list (context_decl_type g') with
 | Local Term => map (lift Stage 1 0) (C (Local Term))
 | Free Stage => C (Free Stage)
 | Free Term => C (Free Term)
 | Local Stage => C (Local Stage)
 end.
Lemma rebase_grade_count C g :
 grade_count (rebase_stage_family C) g=grade_count C g.
Proof. destruct g as [[]|[]]; unfold grade_count; cbn [rebase_stage_family]; now rewrite ?length_map. Qed.
Lemma context_push_local_stage C d :
 family_eq (context_family (push_local (StageDomain d) C))
   (extend_family diamond_order (rebase_stage_family (context_family C)) (Local Stage) d).
Proof. intros [[]|[]]; rewrite ?extend_same, ?extend_other by discriminate; reflexivity. Qed.
Lemma context_push_local_term C T :
 family_eq (context_family (push_local (TermDomain T) C))
   (extend_family diamond_order (context_family C) (Local Term) T).
Proof. intros [[]|[]]; rewrite ?extend_same, ?extend_other by discriminate; reflexivity. Qed.
Lemma context_push_free_stage C d :
 family_eq (context_family (push_free (StageDomain d) C))
   (extend_family diamond_order (context_family C) (Free Stage) (next_free (stages C),d)).
Proof. intros [[]|[]]; rewrite ?extend_same, ?extend_other by discriminate; reflexivity. Qed.
Lemma context_push_free_term C T :
 family_eq (context_family (push_free (TermDomain T) C))
   (extend_family diamond_order (context_family C) (Free Term) (next_free (terms C),T)).
Proof. intros [[]|[]]; rewrite ?extend_same, ?extend_other by discriminate; reflexivity. Qed.
Lemma context_grade_count_project C m g :
 grade_count (context_family (project_ctx (Seal m) C)) g=
 run_action (shape_action (Seal m)) (grade_count (context_family C)) g.
Proof.
 unfold grade_count at 1. rewrite context_projection_membership.
 apply (restrict_count_action diamond_order (seal_visibility m)).
Qed.

Lemma context_grade_count_local C d g :
 grade_count (context_family (push_local d C)) g=
 run_action (shape_action (shape (domain_cell Pi d))) (grade_count (context_family C)) g.
Proof.
 destruct C as [[sf sn sl] [tf tn tl]],d as [d|T], g as [[]|[]]; try destruct d;
 unfold grade_count,run_action; cbn [context_family push_local append_local map_local shape_action shape domain_cell cell_stage cell_term binder_axis scope_axis_eqb axis_eqb keep increment bit stages terms free_decls local_decls length]; rewrite ?length_map; cbn; lia.
Qed.
Lemma context_grade_count_free C d g :
 grade_count (context_family (push_free d C)) g=
 run_action (extension_action diamond_order (Free (domain_axis d))) (grade_count (context_family C)) g.
Proof.
 destruct d as [d|T].
 - unfold grade_count at 1; rewrite context_push_free_stage.
   apply extend_count_action.
 - unfold grade_count at 1; rewrite context_push_free_term.
   apply extend_count_action.
Qed.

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
