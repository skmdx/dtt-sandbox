(** * Composition of native one-hole frames and continuation prefixes.

    Paths list their outermost frame first.  Typing is a relation, not a
    total operation on arbitrary cells: each frame supplies both endpoint
    typings in its outer context and the type-formation witness.  No
    variance or categorical universal property is asserted. *)
From Stdlib Require Import List Bool.
From VTape Require Import AlgebraicKernel NativeStrictReduction NativeCanonicityScope NativeCanonicityShapes NativeCanonicityProgress NativeReductionScope NativeScopePath NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition plug_prefix := prepend_prefix.

Lemma plug_prefix_tape ps cs hd :
  plug_prefix ps (Node cs hd) = Node (ps ++ cs) hd.
Proof. unfold plug_prefix; induction ps; simpl; [reflexivity|now rewrite IHps]. Qed.

Lemma plug_prefix_app ps qs M :
  plug_prefix (ps ++ qs) M = plug_prefix ps (plug_prefix qs M).
Proof. unfold plug_prefix; induction ps; simpl; congruence. Qed.

Fixpoint plug_frames (fs : list EqFrame) (M : tm) : tm :=
  match fs with [] => M | f :: rest => frame_fill f (plug_frames rest M) end.

Lemma plug_frames_app fs gs M :
  plug_frames (fs ++ gs) M = plug_frames fs (plug_frames gs M).
Proof. induction fs; simpl; congruence. Qed.

Definition continuation_frame (c : Cell tm) : EqFrame := (c,None).
Definition continuation_frames := map continuation_frame.

Lemma plug_continuation_frames ps M :
  plug_frames (continuation_frames ps) M = plug_prefix ps M.
Proof. unfold plug_prefix; induction ps; simpl; [reflexivity|now rewrite IHps]. Qed.

Fixpoint frame_path_ctx (fs : list EqFrame) (C : Context) : option Context :=
  match fs with
  | [] => Some C
  | f :: rest => bind_opt (frame_ctx f C) (frame_path_ctx rest)
  end.

Lemma frame_path_ctx_app fs gs C :
  frame_path_ctx (fs ++ gs) C =
  bind_opt (frame_path_ctx fs C) (frame_path_ctx gs).
Proof.
  revert C; induction fs as [|f fs IH]; intros C; simpl; [reflexivity|].
  destruct (frame_ctx f C); simpl; auto.
Qed.

Lemma frame_path_ctx_app_some fs gs C E :
  frame_path_ctx (fs ++ gs) C = Some E <->
  exists D, frame_path_ctx fs C = Some D /\ frame_path_ctx gs D = Some E.
Proof.
  rewrite frame_path_ctx_app. destruct (frame_path_ctx fs C) as [D|] eqn:H; simpl.
  - split; [intro E0; now exists D|intros [D' [E' H']]; inversion E'; subst; assumption].
  - split; [discriminate|intros [D [H0 _]]; discriminate].
Qed.

Fixpoint prefix_ctx (ps : list (Cell tm)) (C : Context) : option Context :=
  match ps with [] => Some C | c :: rest =>
    bind_opt (step_ctx c C) (prefix_ctx rest)
  end.

Lemma prefix_ctx_frames ps C :
  prefix_ctx ps C = frame_path_ctx (continuation_frames ps) C.
Proof.
  revert C; induction ps as [|c ps IH]; intro C; [reflexivity|].
  change (bind_opt (step_ctx c C) (prefix_ctx ps) =
          bind_opt (step_ctx c C) (frame_path_ctx (continuation_frames ps))).
  destruct (step_ctx c C); simpl; auto.
Qed.

Lemma prefix_ctx_app ps qs C :
  prefix_ctx (ps ++ qs) C = bind_opt (prefix_ctx ps C) (prefix_ctx qs).
Proof.
  revert C; induction ps; intro C; simpl; [reflexivity|].
  destruct (step_ctx a C); simpl; auto.
Qed.

(** A path relates two endpoint terms of the same type.  Each intermediate
    frame is checked at a shared type: independent typings of the endpoint
    terms need not give a common type for a congruence proof. *)
Inductive TypedFramePath :
    Context -> list EqFrame -> Context -> tm -> tm -> tm -> tm -> Prop :=
| tfp_empty C M N U :
    HasType C M U -> HasType C N U ->
    (exists r, HasType C U (univ r)) ->
    TypedFramePath C [] C M N U U
| tfp_cons C D E f fs M N U V T :
    frame_ok f -> frame_ctx f C = Some D ->
    TypedFramePath D fs E M N U V ->
    HasType C (frame_fill f (plug_frames fs M)) T ->
    HasType C (frame_fill f (plug_frames fs N)) T ->
    (exists r, HasType C T (univ r)) ->
    TypedFramePath C (f :: fs) E M N U T.

Lemma typed_frame_path_input C fs E M N U T :
  TypedFramePath C fs E M N U T ->
  HasType E M U /\ HasType E N U /\ (exists r, HasType E U (univ r)).
Proof. induction 1; auto. Qed.

Lemma typed_frame_path_output C fs E M N U T :
  TypedFramePath C fs E M N U T ->
  HasType C (plug_frames fs M) T /\ HasType C (plug_frames fs N) T /\
  (exists r, HasType C T (univ r)).
Proof. induction 1; simpl; auto. Qed.

Theorem typed_frame_path_ctx C fs E M N U T :
  TypedFramePath C fs E M N U T -> frame_path_ctx fs C = Some E.
Proof.
  induction 1 as [C M N U HM HN HU|C D E f fs M N U V T HF HC HP IH HM HN HT];
    simpl; [reflexivity|now rewrite HC].
Qed.

Lemma typed_frame_path_ok C fs E M N U T :
  TypedFramePath C fs E M N U T -> Forall frame_ok fs.
Proof. induction 1; constructor; assumption. Qed.

Theorem typed_frame_path_compose C fs D M N V T :
  TypedFramePath C fs D M N V T ->
  forall gs E P Q U,
    M = plug_frames gs P ->
    N = plug_frames gs Q ->
    TypedFramePath D gs E P Q U V ->
    TypedFramePath C (fs ++ gs) E P Q U T.
Proof.
  induction 1 as [C M N V HM HN HV|C D E f fs M N U V T HF HC HP IH HM HN HT];
    intros gs E0 P Q U0 EM EN HG; subst M N.
  - exact HG.
  - simpl. eapply tfp_cons with (D:=D) (V:=V).
    + exact HF.
    + exact HC.
    + eapply IH; eauto.
    + now rewrite plug_frames_app.
    + now rewrite plug_frames_app.
    + exact HT.
Qed.

Corollary typed_frame_path_append C fs D gs E M N U V T :
  TypedFramePath C fs D (plug_frames gs M) (plug_frames gs N) V T ->
  TypedFramePath D gs E M N U V ->
  TypedFramePath C (fs ++ gs) E M N U T.
Proof. intros H K; eapply typed_frame_path_compose; eauto. Qed.

Theorem typed_frame_path_split fs gs C E M N U T :
  TypedFramePath C (fs ++ gs) E M N U T ->
  exists D V,
    TypedFramePath C fs D (plug_frames gs M) (plug_frames gs N) V T /\
    TypedFramePath D gs E M N U V.
Proof.
  revert C T; induction fs as [|f fs IH]; intros C T HP.
  - simpl in HP. exists C,T; split; [|exact HP].
    destruct (typed_frame_path_output _ _ _ _ _ _ _ HP) as [HM [HN HT]].
    now constructor.
  - simpl in HP.
    inversion HP as [|C' D' E' f' fs' M' N' U' V' T' HF HC Hinner HM HN HT]; subst.
    destruct (IH _ _ Hinner) as [D [V [HL HR]]].
    exists D,V; split; [|exact HR].
    eapply tfp_cons; eauto.
    + rewrite <- plug_frames_app; exact HM.
    + rewrite <- plug_frames_app; exact HN.
Qed.

Theorem typed_frame_path_defeq C fs E M N U T :
  TypedFramePath C fs E M N U T -> DefEq E M N U ->
  DefEq C (plug_frames fs M) (plug_frames fs N) T.
Proof.
  induction 1; simpl; intro HE; [exact HE|].
  eapply eq_frame; eauto.
Qed.

(** Syntactic contraction congruence is independent of typing.  A side
    frame replaces its entire argument list by a singleton, as specified
    by [frame_fill]; it is not a general multi-argument hole. *)
Lemma contract1_frame_fill f M N :
  Contract1 M N -> Contract1 (frame_fill f M) (frame_fill f N).
Proof.
  destruct f as [[sh xs] [m|]]; simpl; intro H.
  - exact (contract1_arg sh [] [] M N m H).
  - now apply contract1_tail.
Qed.

Theorem contract1_plug_frames fs M N :
  Contract1 M N -> Contract1 (plug_frames fs M) (plug_frames fs N).
Proof. induction fs; simpl; auto using contract1_frame_fill. Qed.

Theorem contract_steps_plug_frames fs M N :
  ContractSteps M N -> ContractSteps (plug_frames fs M) (plug_frames fs N).
Proof. induction 1; eauto using cs_refl,cs_next,contract1_plug_frames. Qed.

Corollary contract1_plug_prefix ps M N :
  Contract1 M N -> Contract1 (plug_prefix ps M) (plug_prefix ps N).
Proof. rewrite <- !plug_continuation_frames; apply contract1_plug_frames. Qed.

Corollary contract_steps_plug_prefix ps M N :
  ContractSteps M N -> ContractSteps (plug_prefix ps M) (plug_prefix ps N).
Proof. rewrite <- !plug_continuation_frames; apply contract_steps_plug_frames. Qed.

(** Lifting a parallel rewrite through a frame needs a scoped source.
    The other arguments can then take reflexive parallel steps. *)
Definition frame_depth (f : EqFrame) (x : Depth) : Depth :=
  match snd f with
  | None => run_action (shape_action (shape (fst f))) x
  | Some _ => x
  end.

Lemma frame_depth_small f x :
  free_small x -> free_small (frame_depth f x).
Proof.
  destruct f as [c [m|]]; cbn [frame_depth snd fst]; auto using free_small_action.
Qed.

Lemma frame_fill_scope_inv f M x :
  frame_ok f -> scoped Term x (frame_fill f M) = true ->
  scoped Term (frame_depth f x) M = true.
Proof.
  destruct f as [[sh xs] [m|]]; simpl; intros HF HS.
  - change (scoped Term x (mkCell sh [M] |>> m) = true) in HS.
    rewrite scoped_prepend in HS.
    apply andb_true_iff in HS as [HS _].
    apply andb_true_iff in HS as [_ HS].
    cbn [shape args forallb] in HS.
    rewrite HF in HS; now apply andb_true_iff in HS as [HS _].
  - change (scoped Term x (mkCell sh xs |>> M) = true) in HS.
    rewrite scoped_prepend in HS. now apply andb_true_iff in HS as [_ HS].
Qed.

Lemma step_frame_fill_scoped f M N x :
  free_small x -> scoped Term x (frame_fill f M) = true -> Step M N ->
  Step (frame_fill f M) (frame_fill f N).
Proof.
  destruct f as [[sh xs] [m|]]; simpl; intros Hsmall Hsc Hstep.
  - change (scoped Term x (mkCell sh [M] |>> m) = true) in Hsc.
    pose proof (scoped_cell_side_native _ _ _ Hsmall Hsc) as [Ha Hside].
    rewrite scoped_prepend in Hsc; apply andb_true_iff in Hsc as [_ Hm].
    eapply (step_cell sh [M] [N] m m (mkCell sh [N] |>> m));
      [exact Ha|exact Hside|constructor; [exact Hstep|constructor]| |left; reflexivity].
    eapply scoped_reflexive_native; [apply free_small_action; exact Hsmall|exact Hm].
  - change (scoped Term x (mkCell sh xs |>> M) = true) in Hsc.
    pose proof (scoped_cell_side_native _ _ _ Hsmall Hsc) as [Ha Hside].
    rewrite scoped_prepend in Hsc; apply andb_true_iff in Hsc as [Hargs _].
    apply andb_true_iff in Hargs as [_ Hargs].
    eapply (step_cell sh xs xs M N (mkCell sh xs |>> N));
      [exact Ha|exact Hside| |exact Hstep|left; reflexivity].
    eapply scoped_arguments_refl; eauto.
Qed.

Theorem step_plug_frames_scoped fs M N :
  Forall frame_ok fs -> Step M N ->
  forall x, free_small x -> scoped Term x (plug_frames fs M) = true ->
  Step (plug_frames fs M) (plug_frames fs N).
Proof.
  induction 1 as [|f fs HF Hfs IH]; intros HS x Hsmall Hsc; simpl in *; [exact HS|].
  eapply step_frame_fill_scoped; [exact Hsmall|exact Hsc|].
  apply (IH HS (frame_depth f x)); [now apply frame_depth_small|].
  now apply frame_fill_scope_inv.
Qed.

Theorem steps_plug_frames_scoped fs M N :
  Forall frame_ok fs -> Steps M N ->
  forall x, free_small x -> scoped Term x (plug_frames fs M) = true ->
  Steps (plug_frames fs M) (plug_frames fs N).
Proof.
  intros Hok HS; induction HS as [M|M N P Hstep Hsteps IH]; intros x Hsmall Hsc.
  - constructor.
  - pose proof (step_plug_frames_scoped fs M N Hok Hstep x Hsmall Hsc) as Hlifted.
    eapply steps_next; [exact Hlifted|].
    apply (IH x Hsmall). eapply native_step_scope_direct; eauto.
Qed.


(** A typed context path and its syntactic scope action are two views
    of the same frame path. *)
Definition frame_edge (f : EqFrame) : ScopeEdge :=
  match snd f with
  | None => ContinueEdge (shape (fst f))
  | Some _ => BranchEdge (shape (fst f))
  end.
Lemma step_ctx_depth c C E a :
  step_ctx c C=Some E ->
  cdepth E a=run_action (shape_action (shape c)) (cdepth C) a.
Proof.
  destruct c as [[m|b r|ax] xs]; cbn [step_ctx shape].
  - intros [= <-]; symmetry; apply depth_seal.
  - destruct b as [lim|]; unfold as_domain; cbn [shape args].
    + destruct xs as [|u ls]; [discriminate|].
      cbn [bind_opt]; destruct (as_stage u) as [s|]; [|discriminate].
      cbn [bind_opt]; destruct (map_opt as_stage ls) as [ss|]; [|discriminate].
      intros [= <-]. symmetry. exact (depth_push_local C (StageDomain (mkDecl lim s ss)) a).
    + destruct xs as [|u [|v vs]]; try discriminate.
      intros [= <-]. symmetry. exact (depth_push_local C (TermDomain u) a).
  - intros [= <-]; symmetry; apply negative_scope_identity.
Qed.
Lemma frame_ctx_scope_action f C E a :
  frame_ctx f C=Some E ->
  cdepth E a=run_action (edge_action (frame_edge f)) (cdepth C) a.
Proof.
  destruct f as [c [M|]]; cbn [frame_ctx frame_edge snd fst edge_action].
  - intros [= <-]. symmetry; apply run_identity.
  - apply step_ctx_depth.
Qed.
Theorem frame_path_scope_action fs C E a :
  frame_path_ctx fs C=Some E ->
  cdepth E a=run_action (edge_path_action (map frame_edge fs)) (cdepth C) a.
Proof.
  revert C E a; induction fs as [|f fs IH]; intros C E a H.
  - inversion H; symmetry; apply run_identity.
  - cbn [frame_path_ctx] in H. destruct (frame_ctx f C) as [D|] eqn:ED; [|discriminate].
    cbn [bind_opt] in H. rewrite (IH D E a H).
    cbn [edge_path_action map path_action]. rewrite run_compose.
    unfold run_action at 1 2. now rewrite <- (frame_ctx_scope_action f C D a ED).
Qed.
