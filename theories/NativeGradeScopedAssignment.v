(** A grade-compatible boundary assignment is safe for every syntactically
    scoped term, independently of the typing rules. The hypothesis is
    deliberately stronger than typed lookup: raw free scoping records
    availability but does not itself prove that a key is declared. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeBoundary NativeComprehension
  NativeMembership NativeCanonicityScope NativeCanonicityShapes NativeScopeOperations NativeScopePath.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition reference_grade (a : Axis) (v : Ref) : ScopeAxis :=
  match v with FVar _ => Free a | BVar _ => Local a end.
Definition grade_depth (g : ScopeAxis) (x : Depth) : Depth :=
  fun b => if below b g then x b else 0.
Definition GradeScopedAssignment (x y : Depth) (rho : Assignment) : Prop :=
  forall a v, ref_scoped a x v=true ->
  scoped a (grade_depth (reference_grade a v) y) (image_as_tm a (rho a v))=true.

Definition grade_path_ok (p : ScopeAction ScopeAxis) : Prop :=
  Downset (keep p) /\ forall a, increment p (Free a)=0.
Lemma grade_identity_path : grade_path_ok identity_action.
Proof. split; [intros a b H _; reflexivity|reflexivity]. Qed.
Lemma grade_shape_path sh : grade_path_ok (shape_action sh).
Proof.
  split.
  - destruct sh; cbn [shape_action keep]; [apply seal_mask_downset|intros c e H E; reflexivity|intros c e H E; reflexivity].
  - intros a; destruct sh as [m|b r|b]; [reflexivity|destruct a,b; reflexivity|reflexivity].
Qed.
Lemma grade_path_compose f g :
  grade_path_ok f -> grade_path_ok g -> grade_path_ok (compose_action f g).
Proof.
  intros [Df If] [Dg Ig]; split.
  - intros a b H E; cbn [compose_action keep] in *.
    apply andb_true_iff in E as [Ef Eg].
    apply andb_true_iff; split; eauto.
  - intro a; cbn [compose_action increment]; rewrite If,Ig; lia.
Qed.

Lemma grade_entrance_sound p a v w x :
  grade_path_ok p -> ref_scoped a (run_action p x) v=true ->
  entrance p a v=Some w ->
  ref_scoped a x w=true /\ keep p (reference_grade a w)=true.
Proof.
  intros [_ HF] H E. destruct v as [z|i]; unfold entrance in E.
  - destruct (keep p (Free a)) eqn:K; try discriminate; inversion E; subst.
    cbn [ref_scoped] in H. unfold run_action in H. rewrite K,HF in H; cbn [bit] in H.
    rewrite Nat.mul_1_l,Nat.add_0_r in H. split; [exact H|exact K].
  - destruct (keep p (Local a)) eqn:K; cbn [andb] in E; try discriminate.
    destruct (increment p (Local a) <=? i)%nat eqn:Ei; try discriminate.
    inversion E; subst. split; [|exact K].
    cbn [ref_scoped] in H |- *. unfold run_action in H. rewrite K in H; cbn [bit] in H.
    apply Nat.ltb_lt in H; apply Nat.leb_le in Ei; apply Nat.ltb_lt; lia.
Qed.
Lemma grade_entrance_none_scope p a v x y :
  grade_path_ok p -> ref_scoped a (run_action p x) v=true ->
  entrance p a v=None -> ref_scoped a (run_action p y) v=true.
Proof.
  intros [_ HF] H E. destruct v as [z|i]; unfold entrance in E.
  - destruct (keep p (Free a)) eqn:K; try discriminate.
    cbn [ref_scoped] in H; unfold run_action in H; rewrite K,HF in H; discriminate.
  - cbn [ref_scoped] in H |- *. unfold run_action in H |- *.
    destruct (keep p (Local a)) eqn:K; cbn [bit andb] in H,E |- *;
    [destruct (increment p (Local a) <=? i)%nat eqn:Ei; try discriminate; apply Nat.leb_gt in Ei|];
    apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.
Lemma grade_depth_bound p g y :
  grade_path_ok p -> keep p g=true ->
  forall a, grade_depth g y a <= bit (keep p a)*y a.
Proof.
  intros [HD _] H a; unfold grade_depth.
  destruct (below a g) eqn:E; [rewrite (HD a g E H); cbn [bit]; lia|lia].
Qed.

Lemma grade_lift_image_scoped rho p x y a v :
  grade_path_ok p -> GradeScopedAssignment x y rho ->
  ref_scoped a x v=true -> keep p (reference_grade a v)=true ->
  scoped a (run_action p y) (lift_image a (image_as_tm a (rho a v)) (path_depth p))=true.
Proof.
  intros Hpath HR Hv HK.
  specialize (HR _ _ Hv).
  pose proof (grade_depth_bound p (reference_grade a v) y Hpath HK) as Hbound.
  destruct a; cbn [lift_image path_depth fst snd].
  - eapply scoped_mono_native; [|eapply native_scope_lift; exact HR].
    intros b; specialize (Hbound b). unfold run_action,add_depth.
    destruct b as [[]|[]]; cbn [scope_axis_eqb axis_eqb]; lia.
  - eapply scoped_mono_native; [|eapply native_scope_lift; eapply native_scope_lift; exact HR].
    intros b; specialize (Hbound b). unfold run_action,add_depth.
    destruct b as [[]|[]]; cbn [scope_axis_eqb axis_eqb]; lia.
Qed.

Lemma coord_reference_scoped h a v b x :
  coord_ref h=Some (a,v) -> coord_scoped b x h=true -> ref_scoped a x v=true.
Proof.
  destruct h as [u [[n|w] off]|w],b; try destruct u; cbn [coord_ref coord_scoped stage_scoped base];
    try discriminate; intros E H; inversion E; subst; exact H.
Qed.
Lemma coord_reference_scope_transfer h a v b x y :
  coord_ref h=Some (a,v) -> coord_scoped b x h=true -> ref_scoped a y v=true -> coord_scoped b y h=true.
Proof.
  destruct h as [u [[n|w] off]|w],b; try destruct u; cbn [coord_ref coord_scoped stage_scoped base];
    try discriminate; intros E H1 H2; inversion E; subst; exact H2.
Qed.
Lemma coord_no_reference_scope h b x y :
  coord_ref h=None -> coord_scoped b x h=true -> coord_scoped b y h=true.
Proof. destruct h as [u [[n|w] off]|w],b; try destruct u; simpl; intuition congruence. Qed.

Lemma scoped_splice_reference h a v Q b x y :
  coord_ref h=Some (a,v) -> coord_scoped b x h=true ->
  scoped a y Q=true ->
  exists U, splice h Q=Some U /\ scoped b y U=true.
Proof.
  destruct h as [u [[n|w] off]|w],b; try destruct u;
    cbn [coord_ref coord_scoped stage_scoped base]; try discriminate;
    intros E H HQ; inversion E; subst.
  all: try solve [destruct (scoped_stage_atom_shape _ _ HQ) as [s [-> Hs]];
    destruct s as [base' off']; eexists; split; [reflexivity|exact Hs]].
  destruct Q; exists (Node cells head); split; [reflexivity|exact HQ].
Qed.

Lemma grade_boundary_leaf_scope rho p x y b h :
  grade_path_ok p -> GradeScopedAssignment x y rho ->
  coord_scoped b (run_action p x) h=true ->
  exists U, boundary_leaf (assignment_boundary rho) p h=Some U /\
            scoped b (run_action p y) U=true.
Proof.
  intros HP HR HS. unfold boundary_leaf.
  destruct (coord_ref h) as [[a v]|] eqn:E.
  - pose proof (coord_reference_scoped _ _ _ _ _ E HS) as Href.
    destruct (entrance p a v) as [w|] eqn:He.
    + destruct (grade_entrance_sound _ _ _ _ _ HP Href He) as [Hw Hk].
      cbn [assignment_boundary]. eapply scoped_splice_reference; [exact E|exact HS|].
      eapply grade_lift_image_scoped; eauto.
    + exists (Node [] h); split; [reflexivity|].
      change (coord_scoped b (run_action p y) h=true).
      eapply coord_reference_scope_transfer; [exact E|exact HS|].
      eapply grade_entrance_none_scope; eauto.
  - exists (Node [] h); split; [reflexivity|].
    change (coord_scoped b (run_action p y) h=true).
    eapply coord_no_reference_scope; eauto.
Qed.

Lemma grade_path_scope_compose p sh x a M :
  scoped a (run_action (shape_action sh) (run_action p x)) M=true <->
  scoped a (run_action (compose_action (shape_action sh) p) x) M=true.
Proof.
  split; intro H. all: eapply scoped_mono_native; [|exact H]; intro b; rewrite run_compose; lia.
Qed.
Lemma grade_path_blocked p :
  existsb (keep p) all_axes=false -> forall g, keep p g=false.
Proof.
  intros E [[]|[]]; unfold all_axes in E; cbn [existsb] in E;
  repeat rewrite orb_false_iff in E; tauto.
Qed.
Lemma grade_path_blocked_scope p x y b M :
  (forall g, keep p g=false) ->
  scoped b (run_action p x) M=true -> scoped b (run_action p y) M=true.
Proof.
  intros H E; eapply scoped_mono_native; [|exact E].
  intro a; unfold run_action; rewrite H; reflexivity.
Qed.

Theorem grade_boundary_raw_scoped M : forall rho p x y b,
  grade_path_ok p -> GradeScopedAssignment x y rho ->
  scoped b (run_action p x) M=true ->
  exists U, boundary_raw all_axes (assignment_boundary rho) p M=Some U /\
            scoped b (run_action p y) U=true.
Proof.
  induction M as [h|c M Hargs IH] using tape_ind; intros rho p x y b HP HR HS.
  - exact (grade_boundary_leaf_scope _ _ _ _ _ _ HP HR HS).
  - destruct b; [destruct M; discriminate|].
    rewrite scoped_prepend in HS.
    apply andb_true_iff in HS as [Hc HM]; apply andb_true_iff in Hc as [Ha Hxs].
    assert (Eargs : exists ys, map_opt (boundary_raw all_axes (assignment_boundary rho) p) (args c)=Some ys /\
      length ys=length (args c) /\
      forallb (scoped (argument_sort (shape c)) (run_action p y)) ys=true).
    { clear Ha. induction Hargs as [|u us Hu Hus IHus]; cbn [forallb] in Hxs; [exists []; auto|].
      apply andb_true_iff in Hxs as [Hu' Hus'].
      destruct (Hu _ _ _ _ _ HP HR Hu') as [v [Ev Hv]].
      destruct (IHus Hus') as [vs [Evs [El Hvs]]].
      exists (v::vs); cbn [map_opt bind_opt length forallb]; rewrite Ev,Evs,El,Hv,Hvs; auto. }
    destruct Eargs as [ys [Eys [El Hys]]].
    unfold boundary_raw at 1; rewrite edit_prepend.
    change (map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p) (args c)=Some ys) in Eys.
    rewrite Eys; cbn [bind_opt].
    unfold boundary_advance at 1.
    set (q:=compose_action (shape_action (shape c)) p).
    assert (HQ : grade_path_ok q) by (unfold q; apply grade_path_compose; auto using grade_shape_path).
    destruct (existsb (keep q) all_axes) eqn:E.
    + apply grade_path_scope_compose in HM.
      destruct (IH _ q _ _ Term HQ HR HM) as [N [EN HN]].
      change (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) q M=Some N) in EN.
      rewrite EN. exists (with_args ys c |>> N); split; [reflexivity|].
      rewrite scoped_prepend; cbn [with_args shape args].
      apply grade_path_scope_compose in HN.
      rewrite El,Ha,Hys,HN; reflexivity.
    + exists (with_args ys c |>> M); split; [reflexivity|].
      rewrite scoped_prepend; cbn [with_args shape args]; rewrite El,Ha,Hys; cbn [andb].
      apply grade_path_scope_compose. apply grade_path_scope_compose in HM.
      eapply grade_path_blocked_scope; [|exact HM]; apply grade_path_blocked; exact E.
Qed.

Theorem grade_assignment_preserves_scope rho x y b M :
  GradeScopedAssignment x y rho -> scoped b x M=true ->
  exists U, assignment_apply rho M=Some U /\ scoped b y U=true.
Proof.
  intros HR HS.
  assert (H : scoped b (run_action identity_action x) M=true).
  { eapply scoped_mono_native; [|exact HS]; intro a; rewrite run_identity; lia. }
  destruct (grade_boundary_raw_scoped M rho identity_action x y b grade_identity_path HR H) as [U [EU HU]].
  assert (HU' : scoped b y U=true).
  { eapply scoped_mono_native; [|exact HU]; intro a; rewrite run_identity; lia. }
  exists U; split; [|exact HU'].
  unfold assignment_apply,boundary_apply; rewrite EU.
  unfold checked; cbn [bind_opt]. rewrite (scoped_structural _ _ _ HU'); reflexivity.
Qed.

Lemma reference_grade_ref_scoped a v x :
  ref_scoped a x v=true -> 0 < x (reference_grade a v).
Proof.
  destruct v; cbn [ref_scoped reference_grade];
    [rewrite Nat.leb_le|rewrite Nat.ltb_lt]; lia.
Qed.
Lemma grade_depth_below g x a v :
  ref_scoped a (grade_depth g x) v=true ->
  below (reference_grade a v) g=true /\ ref_scoped a x v=true.
Proof.
  intro H. pose proof (reference_grade_ref_scoped _ _ _ H) as E.
  unfold grade_depth in E.
  destruct (below (reference_grade a v) g) eqn:K; try lia.
  split; [reflexivity|].
  destruct v; cbn [ref_scoped reference_grade] in K,H |- *; unfold grade_depth in H;
    rewrite K in H; exact H.
Qed.
Lemma below_transitive a b c : below a b=true -> below b c=true -> below a c=true.
Proof. destruct a as [[]|[]],b as [[]|[]],c as [[]|[]]; intuition discriminate. Qed.
Lemma below_reflexive a : below a a=true.
Proof. destruct a as [[]|[]]; reflexivity. Qed.

Theorem grade_scoped_identity x : GradeScopedAssignment x x assignment_identity.
Proof.
  intros a v H; destruct a,v; cbn [assignment_identity image_as_tm scoped tape_para
    coord_scoped stage_scoped ref_scoped base reference_grade] in H |- *;
    unfold grade_depth; try rewrite below_reflexive; exact H.
Qed.

(** Restriction of the entrance and destination preserves compatibility.
    The downset law is exactly what permits all dependencies of an
    admissible image to survive whenever its declaration survives. *)
Theorem grade_assignment_restrict x y rho m :
  GradeScopedAssignment x y rho ->
  GradeScopedAssignment (run_action (shape_action (Seal m)) x)
    (run_action (shape_action (Seal m)) y) rho.
Proof.
  intros H a v Hv.
  pose proof (grade_shape_path (Seal m)) as HP.
  assert (E : exists w, entrance (shape_action (Seal m)) a v=Some w /\ w=v).
  { destruct v as [z|i]; cbn [entrance shape_action keep increment].
    - cbn [ref_scoped] in Hv; unfold run_action in Hv; cbn [shape_action keep increment] in Hv.
      destruct (seal_mask m (Free a)); [eexists; auto|discriminate].
    - cbn [ref_scoped] in Hv; unfold run_action in Hv; cbn [shape_action keep increment] in Hv.
      destruct (seal_mask m (Local a)); [|discriminate].
      cbn [andb].  assert (Ez : (0 <=? i)%nat=true) by (apply Nat.leb_le; lia). rewrite Ez, Nat.sub_0_r; eexists; auto. }
  destruct E as [w [Hw ->]].
  destruct (grade_entrance_sound _ _ _ _ _ HP Hv Hw) as [Hx HK].
  specialize (H _ _ Hx).
  eapply scoped_mono_native; [|exact H].
  intros b; unfold grade_depth; destruct (below b (reference_grade a v)) eqn:Kb; [|lia].
  pose proof (seal_mask_downset m b _ Kb HK) as Hkeep.
  unfold run_action; cbn [shape_action keep increment]; rewrite Hkeep; cbn [bit]; lia.
Qed.

(** Compatibility is inherited by a principal (dependency-closed) grade
    restriction as well as by the five concrete seals. *)
Lemma grade_assignment_principal x y rho g :
  GradeScopedAssignment x y rho ->
  GradeScopedAssignment (grade_depth g x) (grade_depth g y) rho.
Proof.
  intros H a v Hv. destruct (grade_depth_below _ _ _ _ Hv) as [Hg Hx].
  specialize (H _ _ Hx). eapply scoped_mono_native; [|exact H].
  intro b; unfold grade_depth; destruct (below b (reference_grade a v)) eqn:E; [|lia].
  rewrite (below_transitive _ _ _ E Hg); lia.
Qed.

(** The composed image is total as data by using an identity image on
    failed or irrelevant ports. At every live source port the grade-safe
    hypotheses prove that this fallback is never used. This is closure of
    compatibility of the images; it is not a claim of unrestricted Kleisli
    fusion on arbitrary malformed syntax. *)
Definition assignment_compose (rho sigma : Assignment) : Assignment :=
  fun a v => match a as b return AssignmentImage b with
             | Stage =>
                 match assignment_apply sigma (image_as_tm Stage (rho Stage v)) with
                 | Some Q => match as_stage Q with Some s => s | None => reference_element Stage v end
                 | None => reference_element Stage v
                 end
             | Term =>
                 match assignment_apply sigma (image_as_tm Term (rho Term v)) with
                 | Some Q => Q | None => reference_element Term v
                 end
             end.

Theorem grade_assignment_compose_image x y z rho sigma :
  GradeScopedAssignment x y rho -> GradeScopedAssignment y z sigma ->
  forall a v, ref_scoped a x v=true ->
  assignment_apply sigma (image_as_tm a (rho a v))=
  Some (image_as_tm a (assignment_compose rho sigma a v)) /\
  scoped a (grade_depth (reference_grade a v) z) (image_as_tm a (assignment_compose rho sigma a v))=true.
Proof.
  intros HR HS a v Hv.
  pose proof (grade_assignment_principal _ _ _ (reference_grade a v) HS) as H.
  destruct (grade_assignment_preserves_scope _ _ _ _ _ H (HR _ _ Hv)) as [Q [EQ HQ]].
  destruct a.
  - destruct (scoped_stage_atom_shape _ _ HQ) as [s [-> _]].
    cbn [assignment_compose]; rewrite EQ; cbn [as_stage image_as_tm]; auto.
  - cbn [assignment_compose]; rewrite EQ; auto.
Qed.
Theorem grade_assignment_compose_closed x y z rho sigma :
  GradeScopedAssignment x y rho -> GradeScopedAssignment y z sigma ->
  GradeScopedAssignment x z (assignment_compose rho sigma).
Proof.
  intros HR HS a v Hv. exact (proj2 (grade_assignment_compose_image _ _ _ _ _ HR HS _ _ Hv)).
Qed.
