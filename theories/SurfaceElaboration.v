(** * Elaboration of the conventional de Bruijn fragment into the independent
    algebraic tape kernel. No numerical reference implementation is imported. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT AlgebraicKernel.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition level (n : nat) : StageExpr := mkStage (Ordinal 0) n.
Fixpoint elaborate (s : S.Expr) : tm :=
  match s with
  | S.Var i => var (BVar i)
  | S.TypeAt i => univ (level i)
  | S.Lam A M => cell_term Lambda (elaborate A) |>> elaborate M
  | S.Pi A B => cell_term Pi (elaborate A) |>> elaborate B
  | S.App F P => cell_apply Term (elaborate P) |>> elaborate F
  end.

Definition elaborate_ctx (G : S.Context) : Context :=
  mkContext (mkLayer [] d0 []) (mkLayer [] d0 (map elaborate G)).
Definition elaborate_checked n s : option tm :=
  if S.scopedb n s then Some (elaborate s) else None.

Lemma ctx_cons_elaborate G A :
  elaborate_ctx (A :: G) = K.push_local (TermDomain (elaborate A)) (elaborate_ctx G).
Proof. reflexivity. Qed.
Lemma ctx_length_elaborate G : K.depth_term (elaborate_ctx G) = length G.
Proof. unfold K.depth_term,elaborate_ctx; simpl; apply length_map. Qed.

Theorem elaborate_structural s : structuralb (elaborate s) = true.
Proof.
  induction s; simpl; try reflexivity;
    rewrite structuralb_prepend; cbn [shape args cell_term cell_apply arity_ok length forallb];
    now rewrite IHs1, IHs2.
Qed.

Lemma elaborate_binder_scope r x A M :
  K.scoped Term x (cell_term r A |>> M) =
  (K.scoped Term x A && K.scoped Term (run_action (shape_action (Positive Trm r)) x) M).
Proof. rewrite K.scoped_prepend; cbn [shape args cell_term arity_ok length forallb argument_sort]; now rewrite andb_true_r. Qed.
Lemma elaborate_app_scope x F P :
  K.scoped Term x (cell_apply Term P |>> F) =
  (K.scoped Term x P && K.scoped Term (run_action (shape_action (Negative Term)) x) F).
Proof. rewrite K.scoped_prepend; cbn [shape args cell_apply arity_ok length forallb argument_sort]; now rewrite andb_true_r. Qed.

Theorem elaborate_scope s : forall x,
  K.scoped Term x (elaborate s) = S.scopedb (x (Local Term)) s.
Proof.
  induction s; intro x; try reflexivity.
  - simpl elaborate; rewrite elaborate_binder_scope, IHs1, IHs2.
    unfold run_action,shape_action; simpl; try rewrite Nat.mul_1_l; try rewrite Nat.add_0_r; replace (x (Local Term)+1) with (S (x (Local Term))) by lia; reflexivity.
  - simpl elaborate; rewrite elaborate_binder_scope, IHs1, IHs2.
    unfold run_action,shape_action; simpl; try rewrite Nat.mul_1_l; try rewrite Nat.add_0_r; replace (x (Local Term)+1) with (S (x (Local Term))) by lia; reflexivity.
  - simpl elaborate; rewrite elaborate_app_scope, IHs1, IHs2, negative_scope_identity; simpl; apply andb_comm.
Qed.
Theorem elaborate_checked_spec n s t :
  elaborate_checked n s = Some t <->
  t = elaborate s /\ K.scoped Term (K.depth4 1 0 1 n) t = true.
Proof.
  unfold elaborate_checked; destruct (S.scopedb n s) eqn:E.
  - split; intros H; [inversion H; subst; split; [reflexivity|now rewrite elaborate_scope]|].
    destruct H as [-> _]; reflexivity.
  - split; [discriminate|intros [-> H]; rewrite elaborate_scope in H; simpl in H; congruence].
Qed.

Lemma elaborate_stage_lift s : forall k n, K.lift Stage k n (elaborate s) = elaborate s.
Proof.
  induction s; intros k cut; try reflexivity;
    simpl elaborate; rewrite K.lift_prepend_native; cbn [shape args cell_term cell_apply shape_action keep increment scope_axis_eqb axis_eqb binder_axis map with_args bit];
    rewrite ?IHs1, ?IHs2; reflexivity.
Qed.
Theorem elaborate_lift s : forall k n,
  K.lift Term k n (elaborate s) = elaborate (S.lift k n s).
Proof.
  induction s; intros k cut.
  - simpl; destruct (cut <=? i); reflexivity.
  - reflexivity.
  - cbn [elaborate S.lift]; rewrite K.lift_prepend_native.
    cbn [shape args cell_term shape_action keep increment scope_axis_eqb axis_eqb binder_axis map with_args bit].
    rewrite IHs1; replace (cut+1) with (Datatypes.S cut) by lia; rewrite IHs2; reflexivity.
  - cbn [elaborate S.lift]; rewrite K.lift_prepend_native.
    cbn [shape args cell_term shape_action keep increment scope_axis_eqb axis_eqb binder_axis map with_args bit].
    rewrite IHs1; replace (cut+1) with (Datatypes.S cut) by lia; rewrite IHs2; reflexivity.
  - cbn [elaborate S.lift]; rewrite K.lift_prepend_native.
    cbn [shape args cell_apply shape_action keep increment map with_args].
    rewrite Nat.add_0_r, IHs1, IHs2; reflexivity.
Qed.
Theorem elaborate_sub_raw s : forall p ds dt,
  K.sub_at_raw Term (elaborate p) ds dt (elaborate s) =
  Some (elaborate (S.sub p dt s)).
Proof.
  induction s; intros p ds dt.
  - cbn [K.sub_at_raw K.edit K.sub_leaf K.local_index K.selected_depth fst snd elaborate var S.sub].
    destruct (i <? dt); [reflexivity|].
    destruct (i =? dt); [|reflexivity].
    unfold K.lift_image; simpl fst; simpl snd.
    rewrite elaborate_lift, elaborate_stage_lift.
    unfold K.splice; destruct (elaborate (S.lift dt 0 p)); reflexivity.
  - reflexivity.
  - cbn [elaborate S.sub]; unfold K.sub_at_raw in *; rewrite K.edit_prepend.
    cbn [args shape cell_term K.map_opt K.bind_opt].
    rewrite IHs1; simpl.
    cbn [K.advance_sub shape_action keep increment run_action scope_axis_eqb axis_eqb binder_axis bit K.depth4 fst snd].
    try rewrite !Nat.add_0_r; try rewrite !Nat.mul_1_l; replace (dt+1) with (Datatypes.S dt) by lia;
      rewrite IHs2; unfold run_action,shape_action,K.depth4; simpl; replace (dt+0+1) with (Datatypes.S dt) by lia; try replace (dt+1) with (Datatypes.S dt) by lia; reflexivity.
  - cbn [elaborate S.sub]; unfold K.sub_at_raw in *; rewrite K.edit_prepend.
    cbn [args shape cell_term K.map_opt K.bind_opt].
    rewrite IHs1; simpl.
    cbn [K.advance_sub shape_action keep increment run_action scope_axis_eqb axis_eqb binder_axis bit K.depth4 fst snd].
    try rewrite !Nat.add_0_r; try rewrite !Nat.mul_1_l; replace (dt+1) with (Datatypes.S dt) by lia;
      rewrite IHs2; unfold run_action,shape_action,K.depth4; simpl; replace (dt+0+1) with (Datatypes.S dt) by lia; try replace (dt+1) with (Datatypes.S dt) by lia; reflexivity.
  - cbn [elaborate S.sub]; unfold K.sub_at_raw in *; rewrite K.edit_prepend.
    cbn [args shape cell_apply K.map_opt K.bind_opt].
    rewrite IHs2; simpl.
    cbn [K.advance_sub shape_action keep increment run_action scope_axis_eqb axis_eqb binder_axis bit K.depth4 fst snd].
    try rewrite !Nat.add_0_r; try rewrite !Nat.mul_1_l; rewrite IHs1; unfold run_action,shape_action,K.depth4; simpl; now rewrite !Nat.add_0_r.
Qed.
Theorem elaborate_sub p s n :
  K.sub Term (elaborate p) n (elaborate s) = Some (elaborate (S.sub p n s)).
Proof. unfold K.sub,K.sub_at,K.checked; cbn [axis_eqb]; rewrite elaborate_sub_raw; simpl; now rewrite elaborate_structural. Qed.

Lemma elab_raw_wf n s : S.Scoped n s -> K.raw_wf (elaborate s).
Proof. intros H; exists 0,n; rewrite elaborate_scope; exact H. Qed.
Lemma elab_side_one sh A M n m :
  argument_sort sh = Term -> is_seal sh = false ->
  S.Scoped n A -> S.Scoped m M ->
  K.side_ok sh [elaborate A] (elaborate M).
Proof.
  intros Ea Es HA HM. unfold K.side_ok.
  split; [eapply elab_raw_wf; exact HM|split].
  - constructor; [|constructor]. exists 0,n; rewrite Ea, elaborate_scope; exact HA.
  - now rewrite Es.
Qed.
Lemma elab_congruence sh A A' M M' n m :
  argument_sort sh = Term -> is_seal sh = false -> arity_ok sh 1 = true ->
  S.Scoped n A -> S.Scoped m M ->
  K.Step (elaborate A) (elaborate A') ->
  K.Step (elaborate M) (elaborate M') ->
  K.Step (mkCell sh [elaborate A] |>> elaborate M)
         (mkCell sh [elaborate A'] |>> elaborate M').
Proof.
  intros Ea Es Har HA HM HS HT.
  eapply K.step_cell with (ys := [elaborate A']) (m' := elaborate M').
  - exact Har.
  - eapply elab_side_one; eauto.
  - constructor; [exact HS|constructor].
  - exact HT.
  - left; reflexivity.
Qed.
Theorem elaborate_parallel n M N :
  S.Parallel n M N -> K.Step (elaborate M) (elaborate N).
Proof.
  induction 1 as [n i Hi|n i|n A A' M M' HA IHA HM IHM|
    n A A' B B' HA IHA HB IHB|n F F' P P' HF IHF HP IHP|
    n A A' M M' P P' HA IHA HM IHM HP IHP].
  - apply K.step_leaf.
  - apply K.step_leaf.
  - simpl elaborate; eapply elab_congruence; try reflexivity; eauto using S.parallel_source.
  - simpl elaborate; eapply elab_congruence; try reflexivity; eauto using S.parallel_source.
  - simpl elaborate; eapply elab_congruence; try reflexivity; eauto using S.parallel_source.
  - assert (HL : K.Step (elaborate (S.Lam A M)) (elaborate (S.Lam A' M'))).
    { simpl elaborate; eapply elab_congruence; try reflexivity; eauto using S.parallel_source. }
    assert (Hs : S.Scoped n (S.Lam A M)) by
      (unfold S.Scoped; simpl; apply andb_true_iff; split; [exact (S.parallel_source _ _ _ HA)|exact (S.parallel_source _ _ _ HM)]).
    change (K.Step (mkCell (Negative Term) [elaborate P] |>> elaborate (S.Lam A M))
      (elaborate (S.sub P' 0 M'))).
    eapply K.step_cell with (ys := [elaborate P']) (m' := elaborate (S.Lam A' M')).
    + reflexivity.
    + eapply elab_side_one; try reflexivity; eauto using S.parallel_source.
    + constructor; [exact IHP|constructor].
    + exact HL.
    + right; right; exists Term, (elaborate P), (elaborate P'), (elaborate M');
        repeat split; try reflexivity.
      * simpl elaborate; rewrite K.peel_prepend; discriminate.
      * simpl elaborate; rewrite K.peel_prepend; reflexivity.
      * apply elaborate_sub.
Qed.

Theorem elaborate_steps n M N : S.Steps n M N -> K.Steps (elaborate M) (elaborate N).
Proof. induction 1; eauto using K.steps_refl,K.steps_next,elaborate_parallel. Qed.

Theorem elaborate_conversion n M N : S.Conv n M N -> K.Conv (elaborate M) (elaborate N).
Proof.
  intros [HM [HN [w [Hw [HMw HNw]]]]].
  split; [eapply elab_raw_wf; exact HM|].
  split; [eapply elab_raw_wf; exact HN|].
  exists (elaborate w); split; [eapply elab_raw_wf; exact Hw|split; eauto using elaborate_steps].
Qed.

Lemma finite_stage_wf C i : K.StageWf C (level i).
Proof. split; [reflexivity|exact I]. Qed.
Lemma finite_stage_le C i j : i <= j -> K.StageLe C (level i) (level j).
Proof.
  intros H; split; [apply finite_stage_wf|split; [apply finite_stage_wf|]].
  intros F B _; unfold K.eval_stage,K.ord_le,K.ord_add,K.ord_lim,level; simpl; right; lia.
Qed.
Lemma finite_stage_lt C i j : i < j -> K.StageLt C (level i) (level j).
Proof.
  intros H; split; [apply finite_stage_wf|split; [apply finite_stage_wf|]].
  intros F B _; unfold K.eval_stage,K.ord_lt,K.ord_le,K.ord_add,K.ord_lim,level; simpl; right; lia.
Qed.
Lemma kernel_univ_type C i j : K.WfCtx C -> i < j ->
  K.HasType C (univ (level i)) (univ (level j)).
Proof.
  intros H L; apply K.h_head; [exact H|].
  exists (level j); split; [apply finite_stage_lt; exact L|reflexivity].
Qed.
Lemma kernel_univ_conv i : K.Conv (univ (level i)) (univ (level i)).
Proof.
  assert (H : K.raw_wf (univ (level i))) by (exists 0,0; reflexivity).
  split; [exact H|split; [exact H|]].
  exists (univ (level i)); repeat split; auto using K.steps_refl.
Qed.
Lemma kernel_univ_cumul C i j : i <= j -> K.Cumul C (univ (level i)) (univ (level j)).
Proof.
  intro H; right; exists (level i),(level j).
  split; [apply kernel_univ_conv|split; [apply finite_stage_le; exact H|apply kernel_univ_conv]].
Qed.

Theorem elaborate_cumul G n A B : S.Cumul n A B ->
  K.Cumul (elaborate_ctx G) (elaborate A) (elaborate B).
Proof.
  intros [H|[i [j [HA [Hle HB]]]]].
  - left; eapply elaborate_conversion; exact H.
  - right; exists (level i),(level j); split; [exact (elaborate_conversion n A (S.TypeAt i) HA)|].
    split; [apply finite_stage_le; exact Hle|exact (elaborate_conversion n (S.TypeAt j) B HB)].
Qed.

Lemma lookup_elaborate G i :
  K.lookup_local (K.lift Term 1 0) (map elaborate G) i = option_map elaborate (S.lookup G i).
Proof.
  revert i; induction G as [|A G IH]; intros [|i]; simpl; try reflexivity.
  - rewrite elaborate_lift; reflexivity.
  - rewrite IH; destruct (S.lookup G i); simpl; [rewrite elaborate_lift|]; reflexivity.
Qed.

Lemma kernel_typing_wfctx :
  (forall C, K.WfCtx C -> K.WfCtx C) /\
  (forall C d q, K.Check C d q -> K.WfCtx C) /\
  (forall C M T, K.HasType C M T -> K.WfCtx C).
Proof. apply K.typing_ind; intros; eauto using K.ctx_emp,K.ctx_free_pad,K.ctx_local. Qed.
Lemma typed_context C M T : K.HasType C M T -> K.WfCtx C.
Proof. exact (proj2 (proj2 kernel_typing_wfctx) C M T). Qed.
Lemma domain_checked C A i : K.HasType C A (univ (level i)) ->
  K.Check C (TermDomain A) (inl (level i)).
Proof. exact (K.check_tm C A (inl (level i))). Qed.

Theorem elaborate_typing :
  (forall G, S.WfCtx G -> K.WfCtx (elaborate_ctx G)) /\
  (forall G M A, S.HasType G M A -> K.HasType (elaborate_ctx G) (elaborate M) (elaborate A)).
Proof.
  apply S.typing_ind.
  - apply K.ctx_emp.
  - intros G A i HA IH; rewrite ctx_cons_elaborate.
    eapply K.ctx_local; [eapply typed_context; exact IH|exact (domain_checked _ _ i IH)].
  - intros G i A Hw IHw Hlookup; apply (K.h_head _ (TermCoord (BVar i))); [exact IHw|].
    change (K.lookup_local (K.lift Term 1 0) (map elaborate G) i = Some (elaborate A)).
    now rewrite lookup_elaborate,Hlookup.
  - intros G i j Hw IHw Hij; now apply kernel_univ_type.
  - intros G A M B i j HA IHA HB IHB HM IHM.
    simpl elaborate; eapply (K.h_lam (elaborate_ctx G) (TermDomain (elaborate A)) _ _ (level i) (level j)).
    + exact (domain_checked _ _ i IHA).
    + rewrite <- ctx_cons_elaborate; exact IHB.
    + rewrite <- ctx_cons_elaborate; exact IHM.
  - intros G A B i j HA IHA HB IHB.
    simpl elaborate.
    eapply (K.h_pi (elaborate_ctx G) (TermDomain (elaborate A)) _ (level i) (level (Nat.max i j))).
    + exact (domain_checked _ _ i IHA).
    + apply finite_stage_le, Nat.le_max_l.
    + change (K.HasType (K.push_local (TermDomain (elaborate A)) (elaborate_ctx G)) (elaborate B) (univ (level (Nat.max i j)))).
      rewrite <- ctx_cons_elaborate.
      eapply K.ty_cumul with (A := univ (level j)) (s := level (S (Nat.max i j))).
      * exact IHB.
      * apply kernel_univ_cumul, Nat.le_max_r.
      * apply kernel_univ_type; [eapply typed_context; exact IHB|lia].
  - intros G F P A B HF IHF HP IHP; simpl elaborate.
    eapply (K.h_elim (elaborate_ctx G) (TermDomain (elaborate A)) (elaborate P) (elaborate F) (elaborate B)).
    + exact IHF.
    + exact (K.check_tm _ _ (inr (elaborate P)) IHP).
    + apply elaborate_sub.
  - intros G M A B i HM IHM HC HB IHB.
    eapply K.ty_cumul with (A := elaborate A) (s := level i).
    + exact IHM.
    + eapply elaborate_cumul; exact HC.
    + exact IHB.
Qed.

Theorem elaborate_has_type G M A :
  S.HasType G M A -> K.HasType (elaborate_ctx G) (elaborate M) (elaborate A).
Proof. exact (proj2 elaborate_typing G M A). Qed.

(** Typed elaboration returns a term together with its explicitly given type,
    with a kernel derivation certified from the source judgment. *)
Definition Elaborates G s T (m ty : tm) : Prop :=
  S.HasType G s T /\ m = elaborate s /\ ty = elaborate T.
Theorem certified_elaboration G s T m ty :
  Elaborates G s T m ty -> K.HasType (elaborate_ctx G) m ty.
Proof. intros [H [-> ->]]; now apply elaborate_has_type. Qed.

(** A reifier for exactly the ordinary surface fragment. Extension cells,
    free variables, stage atoms and non-finite literal tiers are rejected
    instead of being silently discarded. *)
Definition quote_head (hd : Coord) : option S.Expr :=
  match hd with
  | TermCoord (BVar i) => Some (S.Var i)
  | StageCoord Universe (mkStage (Ordinal 0) i) => Some (S.TypeAt i)
  | _ => None
  end.
Definition quote_cell (sh : Shape) (a m : S.Expr) : option S.Expr :=
  match sh with
  | Positive Trm Lambda => Some (S.Lam a m)
  | Positive Trm Pi => Some (S.Pi a m)
  | Negative Term => Some (S.App m a)
  | _ => None
  end.
Fixpoint quote (t : tm) : option S.Expr :=
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : option S.Expr :=
    match cs with
    | [] => quote_head hd
    | c :: rest =>
        match args c with
        | [a] => K.bind_opt (quote a) (fun a' =>
                 K.bind_opt (go_cells rest hd) (fun m' => quote_cell (shape c) a' m'))
        | _ => None
        end
    end
  in match t with Node cs hd => go_cells cs hd end.
Lemma quote_prepend c m :
  quote (c |>> m) =
  match args c with
  | [a] => K.bind_opt (quote a) (fun a' => K.bind_opt (quote m) (fun m' => quote_cell (shape c) a' m'))
  | _ => None
  end.
Proof. destruct m; reflexivity. Qed.
Theorem quote_elaborate s : quote (elaborate s) = Some s.
Proof.
  induction s; try reflexivity; simpl elaborate; rewrite quote_prepend;
    cbn [args shape cell_term cell_apply]; rewrite IHs1,IHs2; reflexivity.
Qed.
Theorem elaborate_injective s t : elaborate s = elaborate t -> s = t.
Proof. intro H; apply (f_equal quote) in H; now rewrite !quote_elaborate in H; injection H. Qed.

Lemma quote_head_sound h s :
  quote_head h = Some s -> elaborate s = Node [] h.
Proof.
  destruct h as [[] [[n|v] off]|[x|i]]; try discriminate;
    try destruct n; try discriminate; intro H; inversion H; reflexivity.
Qed.
Theorem quote_sound t s : quote t = Some s -> elaborate s = t.
Proof.
  revert s; induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind; intros s H.
  - apply quote_head_sound; exact H.
  - rewrite quote_prepend in H; destruct c as [sh xs]; simpl args in *.
    destruct xs as [|a [|a' xs]]; try discriminate; simpl in H.
    inversion IHargs as [|? ? IHa _]; subst.
    destruct (quote a) as [aa|] eqn:Ea; [|discriminate].
    destruct (quote m) as [mt|] eqn:Em; [|discriminate].
    specialize (IHa aa eq_refl); specialize (IHm mt eq_refl).
    destruct sh as [mode|b r|ax]; try destruct b; try destruct r; try destruct ax;
      try discriminate; inversion H; subst s; simpl; now rewrite IHa,IHm.
Qed.
Theorem quote_exact t s : quote t = Some s <-> elaborate s = t.
Proof. split; [apply quote_sound|intros <-; apply quote_elaborate]. Qed.

Definition elaborate_role (r : S.BinderRole) : Role :=
  match r with S.LambdaRole => Lambda | S.PiRole => Pi end.
Definition elaborate_frame (f : S.Frame) : K.EqFrame :=
  match f with
  | S.BindBody r A => (cell_term (elaborate_role r) (elaborate A), None)
  | S.BindDomain r M => (mkCell (Positive Trm (elaborate_role r)) [], Some (elaborate M))
  | S.AppFun P => (cell_apply Term (elaborate P), None)
  | S.AppArg F => (mkCell (Negative Term) [], Some (elaborate F))
  end.
Lemma elaborate_frame_fill f x :
  elaborate (S.fill f x) = K.frame_fill (elaborate_frame f) (elaborate x).
Proof. destruct f as [[] A|[] M|P|F]; reflexivity. Qed.
Lemma elaborate_frame_ok f : K.frame_ok (elaborate_frame f).
Proof. destruct f as [[] A|[] M|P|F]; unfold K.frame_ok, elaborate_frame; simpl; reflexivity || exact I. Qed.
Lemma elaborate_frame_context f G :
  K.frame_ctx (elaborate_frame f) (elaborate_ctx G) = Some (elaborate_ctx (S.frame_context f G)).
Proof. destruct f as [[] A|[] M|P|F]; reflexivity. Qed.
Lemma elaborate_eta A M :
  elaborate (S.eta_expand A M) = K.eta_expand (TermDomain (elaborate A)) (elaborate M).
Proof. unfold S.eta_expand, K.eta_expand; simpl; now rewrite elaborate_lift. Qed.

Theorem elaborate_defeq G M N T :
  S.DefEq G M N T ->
  K.DefEq (elaborate_ctx G) (elaborate M) (elaborate N) (elaborate T).
Proof.
  induction 1 as [G M N T HM HN HC |
       G M N P T H1 IH1 H2 IH2 |
       G M N A B i HE IH HC HB |
       G A M B f HM |
       G f M N T U HL HR HM IH].
  - eapply K.eq_conv; eauto using elaborate_has_type,elaborate_conversion.
  - eauto using K.eq_trans.
  - eapply K.eq_cumul with (s := level i); [exact IH|exact (elaborate_cumul G (length G) A B HC)|exact (elaborate_has_type _ _ _ HB)].
  - destruct f.
    + rewrite elaborate_eta.
      exact (K.eq_eta_dir (elaborate_ctx G) (TermDomain (elaborate A)) (elaborate M) (elaborate B) true
               (elaborate_has_type _ _ _ HM)).
    + rewrite elaborate_eta.
      exact (K.eq_eta_dir (elaborate_ctx G) (TermDomain (elaborate A)) (elaborate M) (elaborate B) false
               (elaborate_has_type _ _ _ HM)).
  - rewrite !elaborate_frame_fill.
    eapply K.eq_frame with (C' := elaborate_ctx (S.frame_context f G)).
    + apply elaborate_frame_ok.
    + apply elaborate_frame_context.
    + pose proof (elaborate_has_type _ _ _ HL) as H; now rewrite elaborate_frame_fill in H.
    + pose proof (elaborate_has_type _ _ _ HR) as H; now rewrite elaborate_frame_fill in H.
    + exact IH.
Qed.

(** Computational entry point with explicit scope validation on the context
    as well as the term. It does not guess types or solve metavariables. *)
Fixpoint context_scopedb (G : S.Context) : bool :=
  match G with [] => true
  | A :: rest => S.scopedb (length rest) A && context_scopedb rest end.
Definition elaborate_program G s : option (Context * tm) :=
  if context_scopedb G then option_map (fun m => (elaborate_ctx G,m))
    (elaborate_checked (length G) s) else None.
Theorem elaborate_program_spec G s C m :
  elaborate_program G s = Some (C,m) <->
  context_scopedb G = true /\ C = elaborate_ctx G /\ m = elaborate s /\
  K.scoped Term (K.depth4 1 0 1 (length G)) m = true.
Proof.
  unfold elaborate_program; destruct (context_scopedb G) eqn:HG; simpl.
  - destruct (elaborate_checked (length G) s) eqn:E.
    + apply elaborate_checked_spec in E as [-> Hw].
      split; [intro H; inversion H; subst; auto|intros [_ [-> [-> _]]]; reflexivity].
    + split; [discriminate|intros [_ [_ [-> Hw]]]].
      assert (H : elaborate_checked (length G) s = Some (elaborate s)).
      { apply elaborate_checked_spec; auto. } congruence.
  - split; [discriminate|intros [H _]; discriminate].
Qed.
Definition elaborate_certified G s T (d : S.HasType G s T) :
  { m : tm & K.HasType (elaborate_ctx G) m (elaborate T) } :=
  existT _ (elaborate s) (elaborate_has_type G s T d).
