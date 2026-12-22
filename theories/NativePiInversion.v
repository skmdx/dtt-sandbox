(** * Inversion of products for the native calculus.
    Both axes retain their head and domain shape through reduction. *)
From Stdlib Require Import List Bool Arith.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity NativeCanonicityScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma step_positive_inv b r xs M N :
  Step (mkCell (Positive b r) xs |>> M) N ->
  exists ys M', N = mkCell (Positive b r) ys |>> M' /\
    Forall2 Step xs ys /\ Step M M'.
Proof.
  intro H; inversion H as [hd E|sh zs ys m m' out Ha Hs Hargs Hbody Hr E].
  - destruct M; discriminate.
  - apply prepend_inj in E as [E1 E2]. inversion E1; subst.
    destruct Hr as [->|[[Hbad _]|[a [p [p' [body [Hbad _]]]]]]]; try discriminate.
    eauto.
Qed.

Lemma steps_list_comp xs ys zs :
  Forall2 Step xs ys -> Forall2 Steps ys zs -> Forall2 Steps xs zs.
Proof.
  intros H; revert zs; induction H; intros zs Hs; inversion Hs; subst; constructor; eauto using steps_next.
Qed.
Lemma steps_list_refl xs : Forall2 Steps xs xs.
Proof. induction xs; constructor; auto using steps_refl. Qed.

Lemma steps_positive_inv b r xs M N :
  Steps (mkCell (Positive b r) xs |>> M) N ->
  exists ys M', N = mkCell (Positive b r) ys |>> M' /\
    Forall2 Steps xs ys /\ Steps M M'.
Proof.
  intro H. remember (mkCell (Positive b r) xs |>> M) as src eqn:E.
  revert xs M E; induction H; intros xs M E; subst t.
  - exists xs,M; repeat split; auto using steps_list_refl,steps_refl.
  - destruct (step_positive_inv _ _ _ _ _ H) as [ys [M' [-> [Ha HM]]]].
    destruct (IHSteps ys M' eq_refl) as [zs [M'' [-> [Hb HN]]]].
    exists zs,M''; repeat split; eauto using steps_list_comp, steps_next.
Qed.

Lemma steps_stage_identity s N : Steps (stage s) N -> N = stage s.
Proof.
  intro H; remember (stage s) as T eqn:E; induction H; [reflexivity|].
  subst t. assert (E : u = stage s).
  { inversion H; subst; [reflexivity|destruct m; discriminate]. }
  now subst u; apply IHSteps.
Qed.

Lemma stages_steps_identity ss ys :
  Forall2 Steps (map stage ss) ys -> ys = map stage ss.
Proof.
  revert ys; induction ss; intros ys H; inversion H; subst; [reflexivity|].
  simpl; f_equal; eauto using steps_stage_identity.
Qed.

Lemma stage_inj s t : stage s = stage t -> s = t.
Proof. unfold stage; congruence. Qed.
Lemma stage_list_inj ss ts : map stage ss = map stage ts -> ss = ts.
Proof.
  revert ts; induction ss; intros [|t ts] H; simpl in *; try congruence.
  inversion H; f_equal; eauto using stage_inj.
Qed.

Lemma domain_cell_inj r d e : domain_cell r d = domain_cell r e -> d = e.
Proof.
  destruct d as [[lim up lows]|A], e as [[lim' up' lows']|A']; simpl;
    intros E; try discriminate.
  - inversion E. apply stage_list_inj in H2; congruence.
  - inversion E; reflexivity.
Qed.

Definition DomainSteps d e : Prop :=
  match d,e with
  | StageDomain d, StageDomain e => d = e
  | TermDomain A, TermDomain B => Steps A B
  | _,_ => False
  end.

Lemma steps_domain_pi_inv d B N :
  Steps (domain_cell Pi d |>> B) N ->
  exists e B', N = domain_cell Pi e |>> B' /\ DomainSteps d e /\ Steps B B'.
Proof.
  destruct d as [[lim up lows]|A]; simpl.
  - intro H. destruct (steps_positive_inv _ _ _ _ _ H) as [ys [B' [E [Hys HB]]]].
    apply stages_steps_identity in Hys; subst ys.
    exists (StageDomain (mkDecl lim up lows)),B'; auto.
  - intro H. destruct (steps_positive_inv _ _ _ _ _ H) as [ys [B' [E [Hys HB]]]].
    inversion Hys as [|x y xs ys' Hxy Hrest]; subst; inversion Hrest; subst.
    exists (TermDomain y), B'; auto.
Qed.

Lemma raw_pi_parts d B : raw_wf (domain_cell Pi d |>> B) ->
  raw_wf B /\ match d with TermDomain A => raw_wf A | StageDomain _ => True end.
Proof.
  intros [m [n H]]. rewrite scoped_prepend in H.
  apply andb_true_iff in H as [H Hbody]. apply andb_true_iff in H as [_ Ha].
  split.
  - apply (scoped_to_raw B (run_action (shape_action (shape (domain_cell Pi d))) (depth4 1 m 1 n))); [apply free_small_action; intros []; apply Nat.le_refl|exact Hbody].
  - destruct d; [exact I|].
    cbn [domain_cell cell_term shape args argument_sort forallb] in Ha.
    apply andb_true_iff in Ha as [HA _]. exists m,n; exact HA.
Qed.

Definition DomainConv d e : Prop :=
  match d,e with
  | StageDomain d, StageDomain e => d = e
  | TermDomain A, TermDomain B => Conv A B
  | _,_ => False
  end.

Theorem pi_conv_injective d e B D :
  Conv (domain_cell Pi d |>> B) (domain_cell Pi e |>> D) ->
  DomainConv d e /\ Conv B D.
Proof.
  intros [H1 [H2 [w [Hw [HS HT]]]]].
  destruct (steps_domain_pi_inv _ _ _ HS) as [f [V [E [Hd HB]]]].
  destruct (steps_domain_pi_inv _ _ _ HT) as [g [W [F [He HD]]]].
  rewrite E in F; apply prepend_inj in F as [Eg EV]; apply domain_cell_inj in Eg; subst g W.
  subst w.
  apply raw_pi_parts in H1 as [HBraw HD1].
  apply raw_pi_parts in H2 as [HDraw HD2].
  apply raw_pi_parts in Hw as [HVraw HDV].
  split.
  - destruct d as [d|A],e as [e|A'],f as [f|A'']; simpl in *; try contradiction; try congruence.
    repeat split; auto; exists A''; auto.
  - repeat split; auto; exists V; auto.
Qed.

Theorem pi_cumul_injective C d e B D :
  Cumul C (domain_cell Pi d |>> B) (domain_cell Pi e |>> D) ->
  DomainConv d e /\ Conv B D.
Proof.
  intros [H|[s [t [HC _]]]]; [now apply pi_conv_injective|].
  exfalso. exact (conv_pi_univ _ s _ (pi_axis_domain d B) HC).
Qed.

Section LambdaInversion.
  Variable conf : RawConfluence.
  Variable step_raw : forall t u, Step t u -> raw_wf t -> raw_wf u.
  Variable typing_raw : forall C M T, HasType C M T -> raw_wf T.

  Lemma steps_raw_native t u : Steps t u -> raw_wf t -> raw_wf u.
  Proof. induction 1; auto; intro Hraw; apply IHSteps; eauto. Qed.

  Lemma conv_refl_native t : raw_wf t -> Conv t t.
  Proof. intro H; split; [exact H|split; [exact H|exists t; auto using steps_refl]]. Qed.

  Lemma conv_trans_native A B C : Conv A B -> Conv B C -> Conv A C.
  Proof.
    intros [HA [HB [u [Hu [HAu HBu]]]]] [_ [HC [v [Hv [HBv HCv]]]]].
    destruct (conf B u v HB HBu HBv) as [w [Huw Hvw]].
    split; [exact HA|split; [exact HC|]].
    exists w. split; [eapply steps_raw_native; eauto|].
    split; eapply steps_append; eauto.
  Qed.

  Lemma cumul_after_pi C d B A T :
    Conv (domain_cell Pi d |>> B) A -> Cumul C A T ->
    Conv (domain_cell Pi d |>> B) T.
  Proof.
    intros HP [HC|[s [t [HC _]]]].
    - eapply conv_trans_native; eauto.
    - exfalso. eapply (conv_pi_univ _ s _ (pi_axis_domain d B)).
      eapply conv_trans_native; eauto.
  Qed.

  Theorem lambda_typing_inversion C M T (HT : HasType C M T) :
    forall d N, M = domain_cell Lambda d |>> N ->
      exists B sd sb, Check C d (inl sd) /\
        HasType (push_local d C) B (univ sb) /\
        HasType (push_local d C) N B /\
        Conv (domain_cell Pi d |>> B) T.
  Proof.
    induction HT using hastype_ind with (P := fun _ _ => True)
      (P0 := fun _ _ _ _ => True); try exact I; intros dom N E0.
    - destruct N; discriminate.
    - apply prepend_inj in E0 as [E1 E2]; apply domain_cell_inj in E1; subst dom N.
      exists B,s_dom,s_cod. repeat split; auto.
      all: try solve [apply conv_refl_native; eapply typing_raw; eapply h_lam; eauto].
    - apply prepend_inj in E0 as [E1 _]; destruct d,dom; discriminate.
    - apply prepend_inj in E0 as [E1 _]; destruct dom; discriminate.
    - apply prepend_inj in E0 as [E1 _]; destruct dom; discriminate.
    - destruct (IHHT1 dom N E0) as [V [sd [sb [Hd [HB [HM HC]]]]]].
      exists V,sd,sb; split; [exact Hd|split; [exact HB|split; [exact HM|]]].
      eapply cumul_after_pi; eauto.
  Qed.

  Theorem lambda_product_inversion C d N e T :
    HasType C (domain_cell Lambda d |>> N) (domain_cell Pi e |>> T) ->
    exists B sd sb, Check C d (inl sd) /\
      HasType (push_local d C) B (univ sb) /\
      HasType (push_local d C) N B /\ DomainConv d e /\ Conv B T.
  Proof.
    intro HT. destruct (lambda_typing_inversion _ _ _ HT d N eq_refl)
      as [B [sd [sb [Hd [HB [HN HC]]]]]].
    apply pi_conv_injective in HC as [HD HE].
    exists B,sd,sb; auto.
  Qed.
End LambdaInversion.
