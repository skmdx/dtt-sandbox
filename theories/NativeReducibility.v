(** Ordinal-indexed construction by two nested finite prefixes.
    The layer receives access only to strictly earlier entries. *)
From Stdlib Require Import List Arith Lia Wf_nat Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations.

Lemma ord_lt_lex a b :
  ord_lt a b <-> ord_tier a < ord_tier b \/
    (ord_tier a = ord_tier b /\ ord_fin a < ord_fin b).
Proof. unfold ord_lt, ord_le, ord_add; simpl; lia. Qed.

Theorem ord_lt_well_founded : well_founded ord_lt.
Proof.
  intros [tier fin].
  revert fin.
  induction tier as [tier IHT] using lt_wf_ind.
  intro fin. induction fin as [fin IHF] using lt_wf_ind.
  constructor. intros [t f] H.
  apply ord_lt_lex in H; simpl in H.
  destruct H as [Ht|[<- Hf]]; auto.
Qed.

Section Prefix.
  Context {V : Type}.
  Variable extend : nat -> list V -> V.
  Fixpoint prefix (n : nat) : list V :=
    match n with
    | 0 => []
    | S k => let prev := prefix k in prev ++ [extend k prev]
    end.
  Lemma prefix_length n : length (prefix n) = n.
  Proof. induction n; simpl; auto. rewrite length_app, IHn; simpl; lia. Qed.
  Lemma prefix_nth n i : i<n ->
    nth_error (prefix n) i = Some (extend i (prefix i)).
  Proof.
    induction n; intro H; [lia|]. simpl.
    destruct (Nat.eq_dec i n) as [->|E].
    - rewrite nth_error_app2, prefix_length by (rewrite prefix_length; lia).
      now rewrite Nat.sub_diag.
    - rewrite nth_error_app1 by (rewrite prefix_length; lia). apply IHn; lia.
  Qed.
  Lemma prefix_none n i : n<=i -> nth_error (prefix n) i = None.
  Proof. rewrite nth_error_None, prefix_length; auto. Qed.
End Prefix.

Section Tower.
  Context {V : Type}.
  Variable layer : ord_w2 -> (ord_w2 -> option V) -> V.

  Definition lower_lookup (lower : list (nat -> V)) (tier : nat)
      (prior : list V) (b : ord_w2) : option V :=
    if Nat.ltb (ord_tier b) tier then
      option_map (fun row => row (ord_fin b)) (nth_error lower (ord_tier b))
    else if Nat.eqb (ord_tier b) tier then nth_error prior (ord_fin b)
    else None.

  Definition row_prefix (lower : list (nat -> V)) tier n : list V :=
    prefix (fun i prior => layer (Ord tier i) (lower_lookup lower tier prior)) n.
  Definition row_value (lower : list (nat -> V)) tier n : V :=
    layer (Ord tier n) (lower_lookup lower tier (row_prefix lower tier n)).

  Definition tier_prefix (tier : nat) : list (nat -> V) :=
    prefix (fun i lower => row_value lower i) tier.
  Definition tower (a : ord_w2) : V :=
    row_value (tier_prefix (ord_tier a)) (ord_tier a) (ord_fin a).
  Definition tower_lookup (a : ord_w2) :=
    lower_lookup (tier_prefix (ord_tier a)) (ord_tier a)
      (row_prefix (tier_prefix (ord_tier a)) (ord_tier a) (ord_fin a)).

  Theorem tower_lookup_lower a b :
    ord_lt b a -> tower_lookup a b = Some (tower b).
  Proof.
    intro H. apply ord_lt_lex in H. unfold tower_lookup, tower, lower_lookup.
    destruct H as [H|[H E]].
    - rewrite (proj2 (Nat.ltb_lt _ _) H).
      unfold tier_prefix. rewrite prefix_nth by exact H. reflexivity.
    - assert (L : Nat.ltb (ord_tier b) (ord_tier a) = false)
        by (apply Nat.ltb_ge; lia).
      rewrite L, (proj2 (Nat.eqb_eq _ _) H).
      unfold row_prefix. rewrite prefix_nth by exact E.
      now rewrite H.
  Qed.
  Theorem tower_lookup_not_lower a b :
    ~ ord_lt b a -> tower_lookup a b = None.
  Proof.
    rewrite ord_lt_lex. intro H. unfold tower_lookup, lower_lookup.
    destruct (Nat.ltb (ord_tier b) (ord_tier a)) eqn:E.
    - apply Nat.ltb_lt in E. contradiction H; auto.
    - destruct (Nat.eqb (ord_tier b) (ord_tier a)) eqn:F; auto.
      apply Nat.eqb_eq in F. unfold row_prefix. apply prefix_none. lia.
  Qed.
  Theorem tower_unfold a : tower a = layer a (tower_lookup a).
  Proof. destruct a; reflexivity. Qed.

  (** Layer congruence is an explicit pointwise premise, not functional
      extensionality. *)
  Hypothesis layer_ext : forall a f g,
    (forall b, f b = g b) -> layer a f = layer a g.
  Definition lessb a b :=
    Nat.ltb (ord_tier a) (ord_tier b) ||
      (Nat.eqb (ord_tier a) (ord_tier b) && Nat.ltb (ord_fin a) (ord_fin b)).
  Lemma lessb_spec a b : lessb a b = true <-> ord_lt a b.
  Proof.
    unfold lessb; rewrite Bool.orb_true_iff, Bool.andb_true_iff,
    !Nat.ltb_lt, Nat.eqb_eq, ord_lt_lex. tauto.
  Qed.
  Theorem tower_equation a :
    tower a = layer a (fun b => if lessb b a then Some (tower b) else None).
  Proof.
    rewrite tower_unfold at 1. apply layer_ext. intro b.
    destruct (lessb b a) eqn:E.
    - apply tower_lookup_lower. now apply lessb_spec.
    - apply tower_lookup_not_lower. intro H. apply lessb_spec in H. congruence.
  Qed.
  (** The recurrence determines all entries uniquely, pointwise. *)
  Theorem tower_unique (f : ord_w2 -> V) :
    (forall a, f a = layer a (fun b => if lessb b a then Some (f b) else None)) ->
    forall a, f a = tower a.
  Proof.
    intros E. apply (well_founded_induction ord_lt_well_founded).
    intros a IH. rewrite E at 1. rewrite tower_equation at 1.
    apply layer_ext. intro b. destruct (lessb b a) eqn:H; auto.
    f_equal. apply IH. now apply lessb_spec.
  Qed.
End Tower.

From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity.
Import ListNotations Algebraic.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition NativePred := tm -> Prop.
Definition NativeLower := K.ord_w2 -> tm -> NativePred -> Prop.
Definition literal_stage (i : K.ord_w2) : StageExpr :=
  mkStage (Ordinal (K.ord_tier i)) (K.ord_fin i).
Definition NativeClosed (a : Axis) (M : tm) :=
  K.scoped a (K.depth4 0 0 0 0) M = true.
Definition NativeTypeHead (M : tm) :=
  (exists i, M = univ (literal_stage i)) \/
  (exists d B, M = K.domain_cell Pi d |>> B).
Definition NativeValue (M : tm) :=
  NativeTypeHead M \/ (exists d B, M = K.domain_cell Lambda d |>> B).
Definition native_reaches H M := exists N, K.Steps M N /\ H N.
Definition native_reaches_lambda (a : Axis) (M : tm) :=
  exists d B, K.domain_axis d = a /\ K.Steps M (K.domain_cell Lambda d |>> B).
Definition stage_argument (d : StageDecl) (p : tm) :=
  exists i, p = stage (literal_stage i) /\
    K.sat_decl (fun _ => K.ord_zero) (fun _ => K.ord_zero) i d.
Definition native_product (a : Axis) (RA : NativePred) (RB : tm -> NativePred) : NativePred :=
  fun f => NativeClosed Term f /\ native_reaches_lambda a f /\
    forall p, RA p -> RB p (cell_apply a p |>> f).

(** Candidate families are indexed by a strict ordinal rank. Product
    codomain interpretations use only successful checked substitutions. *)
Inductive NativeRedTy (rank : K.ord_w2) (lower : NativeLower) : tm -> NativePred -> Prop :=
| nr_univ i : K.ord_lt i rank ->
    NativeRedTy rank lower (univ (literal_stage i)) (fun t => exists R, lower i t R)
| nr_pi_term A B RA RB :
    NativeClosed Term (K.domain_cell Pi (TermDomain A) |>> B) ->
    NativeRedTy rank lower A RA ->
    (forall p, RA p -> exists B', K.sub Term p 0 B = Some B') ->
    (forall p, RA p -> forall B', K.sub Term p 0 B = Some B' ->
      NativeRedTy rank lower B' (RB p)) ->
    NativeRedTy rank lower (K.domain_cell Pi (TermDomain A) |>> B) (native_product Term RA RB)
| nr_pi_stage d B RB :
    NativeClosed Term (K.domain_cell Pi (StageDomain d) |>> B) ->
    (exists p, stage_argument d p) ->
    (forall p, stage_argument d p -> exists B', K.sub Stage p 0 B = Some B') ->
    (forall p, stage_argument d p -> forall B', K.sub Stage p 0 B = Some B' ->
      NativeRedTy rank lower B' (RB p)) ->
    NativeRedTy rank lower (K.domain_cell Pi (StageDomain d) |>> B) (native_product Stage (stage_argument d) RB)
| nr_expand A B R :
    NativeClosed Term A -> K.Steps A B -> NativeRedTy rank lower B R ->
    NativeRedTy rank lower A R
| nr_ext A R Q :
    NativeRedTy rank lower A R -> (forall t, R t <-> Q t) ->
    NativeRedTy rank lower A Q.

Lemma native_steps_trans t u v : K.Steps t u -> K.Steps u v -> K.Steps t v.
Proof. induction 1; eauto using K.steps_next. Qed.
Lemma stage_argument_closed d p : stage_argument d p -> NativeClosed Stage p.
Proof. intros [i [-> _]]; reflexivity. Qed.
Lemma native_closed_application a p f :
  NativeClosed a p -> NativeClosed Term f -> NativeClosed Term (cell_apply a p |>> f).
Proof.
  unfold NativeClosed; intros Hp Hf; rewrite K.scoped_prepend.
  assert (Hfa : K.scoped Term (run_action (shape_action (Negative a)) (K.depth4 0 0 0 0)) f = true).
  { eapply scoped_mono_native; [|exact Hf]. intro b; rewrite negative_scope_identity; lia. }
  assert (Harg : arity_ok (shape (cell_apply a p)) (length (args (cell_apply a p))) && forallb (K.scoped (argument_sort (shape (cell_apply a p))) (K.depth4 0 0 0 0)) (args (cell_apply a p)) = true).
  { destruct a; simpl; rewrite Hp; reflexivity. }
  rewrite Harg; exact Hfa.
Qed.

Definition NativeStepClosed := forall f g, NativeClosed Term f -> K.Step f g -> NativeClosed Term g.
Definition NativeAppCongruence := forall a p f g,
  NativeClosed a p -> NativeClosed Term f -> K.Steps f g ->
  K.Steps (cell_apply a p |>> f) (cell_apply a p |>> g).
Lemma native_app_step a p f g :
  NativeClosed a p -> NativeClosed Term f -> K.Step f g ->
  K.Step (cell_apply a p |>> f) (cell_apply a p |>> g).
Proof.
  intros Hp Hf Hstep.
  pose proof (native_closed_application _ _ _ Hp Hf) as H.
  assert (Hs : free_small (K.depth4 0 0 0 0)) by (intros []; simpl; lia).
  pose proof (scoped_cell_side_native _ _ _ Hs H) as [Ha Hside].
  eapply (K.step_cell (Negative a) [p] [p] f g (cell_apply a p |>> g)).
  - exact Ha.
  - exact Hside.
  - constructor; [eapply scoped_reflexive_native; eauto|constructor].
  - exact Hstep.
  - left; reflexivity.
Qed.
Theorem native_app_congruence_from_scope : NativeStepClosed -> NativeAppCongruence.
Proof.
  intros Hsc a p f g Hp Hf Hstep; induction Hstep.
  - constructor.
  - eapply K.steps_next; [eapply native_app_step; eauto|apply IHHstep; eauto].
Qed.

Theorem native_redty_type_head rank L A R :
  NativeRedTy rank L A R -> NativeClosed Term A /\ native_reaches NativeTypeHead A.
Proof.
  induction 1 as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext].
  - split; [reflexivity|exists (univ (literal_stage i)); split; [constructor|left; eauto]].
  - split; [exact Hs|exists (K.domain_cell Pi (TermDomain A) |>> B); split; [constructor|right; eauto]].
  - split; [exact Hs|exists (K.domain_cell Pi (StageDomain d) |>> B); split; [constructor|right; eauto]].
  - destruct IHB as [_ [u [HBu Hu]]]; split; [exact Hs|exists u; eauto using native_steps_trans].
  - exact IHR.
Qed.

Definition NativeGood (R : NativePred) :=
  (forall t, R t -> NativeClosed Term t /\ native_reaches NativeValue t) /\
  (forall t u, NativeClosed Term t -> K.Steps t u -> R u -> R t).

Theorem native_redty_good rank L A R :
  (forall i t P, K.ord_lt i rank -> L i t P ->
     NativeClosed Term t /\ native_reaches NativeTypeHead t) ->
  (forall i t u P, K.ord_lt i rank -> NativeClosed Term t ->
     K.Steps t u -> L i u P -> L i t P) ->
  NativeAppCongruence ->
  NativeRedTy rank L A R -> NativeGood R.
Proof.
  intros Hhead Hexp Happ HR.
  induction HR as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext].
  - split.
    + intros t [P HP]; destruct (Hhead _ _ _ Hi HP) as [Hst [u [Htu Hu]]].
      split; [exact Hst|exists u; split; [exact Htu|left; exact Hu]].
    + intros t u Hst Htu [P HP]; exists P; eauto.
  - destruct IHA as [HAhead HAexp]; split.
    + intros f [Hsf [[d [M [Hd Hf]]] Hprod]].
      split; [exact Hsf|exists (K.domain_cell Lambda d |>> M); split; [exact Hf|right; eauto]].
    + intros f g Hsf Hfg [Hsg [[d [M [Hd Hg]]] Hprod]].
      split; [exact Hsf|split].
      * exists d,M; split; eauto using native_steps_trans.
      * intros p Hp.
        destruct (HAhead _ Hp) as [Hsp _].
        destruct (Htotal _ Hp) as [B' HB'].
        destruct (IHB _ Hp _ HB') as [_ Hexpand].
        eapply Hexpand with (u := cell_apply Term p |>> g);
          eauto using native_closed_application.
  - split.
    + intros f [Hsf [[e [M [He Hf]]] Hprod]].
      split; [exact Hsf|exists (K.domain_cell Lambda e |>> M); split; [exact Hf|right; eauto]].
    + intros f g Hsf Hfg [Hsg [[e [M [He Hg]]] Hprod]].
      split; [exact Hsf|split].
      * exists e,M; split; eauto using native_steps_trans.
      * intros p Hp.
        pose proof (stage_argument_closed _ _ Hp) as Hsp.
        destruct (Htotal _ Hp) as [B' HB'].
        destruct (IHB _ Hp _ HB') as [_ Hexpand].
        eapply Hexpand with (u := cell_apply Stage p |>> g);
          eauto using native_closed_application.
  - exact IHB.
  - destruct IHR as [HheadR HexpR]; split.
    + intros t Ht; apply HheadR; now apply Hext.
    + intros t u Hst Htu Hu; apply Hext; eapply HexpR; [exact Hst|exact Htu|now apply Hext].
Qed.

Theorem native_redty_mono rank L A R : NativeRedTy rank L A R ->
  forall rank' L', (forall i, K.ord_lt i rank -> K.ord_lt i rank') ->
    (forall i, K.ord_lt i rank -> L i = L' i) ->
    NativeRedTy rank' L' A R.
Proof.
  induction 1 as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext]; intros rank' L' HL HE.
  - rewrite HE by exact Hi; apply nr_univ; auto.
  - apply nr_pi_term; eauto.
  - apply nr_pi_stage; eauto.
  - eapply nr_expand; eauto.
  - eapply nr_ext; eauto.
Qed.

Theorem native_product_lambda d M RA RB :
  NativeClosed Term (K.domain_cell Lambda d |>> M) ->
  (forall p, RA p -> NativeClosed (K.domain_axis d) p) ->
  (forall p, RA p -> NativeGood (RB p)) ->
  (forall p, RA p -> exists u, K.sub (K.domain_axis d) p 0 M = Some u /\ RB p u) ->
  native_product (K.domain_axis d) RA RB (K.domain_cell Lambda d |>> M).
Proof.
  intros Hs Harg Hgood Hbeta; split; [exact Hs|split].
  - exists d,M; split; [reflexivity|constructor].
  - intros p Hp; destruct (Hbeta _ Hp) as [u [Hu HR]].
    destruct (Hgood _ Hp) as [_ Hexpand].
    assert (Happ : NativeClosed Term (cell_apply (K.domain_axis d) p |>> (K.domain_cell Lambda d |>> M)))
      by eauto using native_closed_application.
    eapply Hexpand; [exact Happ| |exact HR].
    eapply K.steps_next; [|constructor].
    eapply headstep_sound with (x := K.depth4 0 0 0 0).
    + eapply hs_beta; [rewrite K.peel_prepend; destruct d; reflexivity|exact Hu].
    + intros []; simpl; lia.
    + exact Happ.
Qed.
Theorem native_product_apply a RA RB f p :
  native_product a RA RB f -> RA p -> RB p (cell_apply a p |>> f).
Proof. intros [_ [_ H]]; auto. Qed.

Theorem native_good_seal R mode M :
  NativeGood R -> NativeClosed Term (cell_seal mode |>> M) -> R M ->
  R (cell_seal mode |>> M).
Proof.
  intros [_ Hexp] Hs HM. eapply Hexp; [exact Hs| |exact HM].
  eapply K.steps_next; [|constructor].
  eapply headstep_sound with (x := K.depth4 0 0 0 0).
  - apply hs_seal.
  - intros []; simpl; lia.
  - exact Hs.
Qed.

Theorem native_redty_zero L A R : ~ NativeRedTy K.ord_zero L A R.
Proof.
  intro H; remember K.ord_zero as rank eqn:E in H.
  induction H; subst; auto.
  - destruct i; unfold K.ord_lt,K.ord_le,K.ord_add,K.ord_zero in H; simpl in H; lia.
  - destruct H0 as [p Hp]; destruct (H1 _ Hp) as [B' HB']; eauto.
Qed.

(** * Strict ordinal stratification of the native reducibility relation.
    No native fundamental lemma is asserted here. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeStageValuation.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition NativeLayer := tm -> NativePred -> Prop.
Definition lookup_relation (lookup : ord_w2 -> option NativeLayer) rank : NativeLayer :=
  match lookup rank with Some R => R | None => fun _ _ => False end.
Definition native_layer rank lookup : NativeLayer :=
  NativeRedTy rank (lookup_relation lookup).
Definition NativeRedTyAt rank := tower native_layer rank.
Definition native_lower rank := lookup_relation (tower_lookup native_layer rank).

Lemma native_redty_unfold rank A R :
  NativeRedTyAt rank A R <-> NativeRedTy rank (native_lower rank) A R.
Proof.
  destruct rank; reflexivity.
Qed.

Lemma native_lower_lookup rank i : ord_lt i rank ->
  native_lower rank i = NativeRedTyAt i.
Proof. intro H. unfold native_lower,lookup_relation,NativeRedTyAt. now rewrite tower_lookup_lower. Qed.

Theorem native_redty_at_mono rank rank' A R :
  (forall i, ord_lt i rank -> ord_lt i rank') ->
  NativeRedTyAt rank A R -> NativeRedTyAt rank' A R.
Proof.
  intros H HR. apply (proj1 (native_redty_unfold rank A R)) in HR; apply (proj2 (native_redty_unfold rank' A R)).
  eapply native_redty_mono; [exact HR|exact H|].
  intros i Hi; change (native_lower rank i = native_lower rank' i); rewrite (native_lower_lookup rank i Hi), (native_lower_lookup rank' i (H i Hi)); reflexivity.
Qed.

Theorem native_redty_at_good (pres : NativeStepClosed) rank A R :
  NativeRedTyAt rank A R -> NativeGood R.
Proof.
  intro HR; apply (proj1 (native_redty_unfold rank A R)) in HR.
  eapply (native_redty_good rank (native_lower rank) A R); [| |apply native_app_congruence_from_scope; exact pres|exact HR].
  - intros i t P Hi H. rewrite (native_lower_lookup rank i Hi) in H.
    apply (proj1 (native_redty_unfold i t P)) in H. eapply native_redty_type_head; exact H.
  - intros i t u P Hi Ht Hs H. rewrite (native_lower_lookup rank i Hi) in H |- *.
    apply (proj1 (native_redty_unfold i u P)) in H. apply (proj2 (native_redty_unfold i t P)).
    eapply nr_expand; eauto.
Qed.

Theorem native_redty_at_zero A R : ~ NativeRedTyAt ord_zero A R.
Proof. intro H; apply native_redty_unfold in H. eapply native_redty_zero; exact H. Qed.

Lemma native_literal_inj i j : univ (literal_stage i) = univ (literal_stage j) -> i = j.
Proof. destruct i,j; unfold literal_stage,univ; simpl; intro H; inversion H; reflexivity. Qed.

Lemma native_redty_universe_inv rank L A R :
  NativeRedTy rank L A R -> forall i, A = univ (literal_stage i) ->
  ord_lt i rank /\ forall t, R t <-> exists Q, L i t Q.
Proof.
  induction 1 as [j Hj|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|
    A B R Hs Hstep HB IHB|A R Q HR IHR Hext]; intros i E.
  - apply native_literal_inj in E; subst; split; [exact Hj|intro t; reflexivity].
  - destruct B; discriminate.
  - destruct B; discriminate.
  - subst A. apply steps_universe in Hstep. subst B. now apply IHB.
  - destruct (IHR i E) as [Hi HH]. split; [exact Hi|]. intro t. rewrite <- (Hext t), HH; reflexivity.
Qed.

Theorem native_redty_at_universe_inv rank i R :
  NativeRedTyAt rank (univ (literal_stage i)) R ->
  ord_lt i rank /\ forall t, R t <-> exists Q, NativeRedTyAt i t Q.
Proof.
  intro HR; apply native_redty_unfold in HR.
  destruct (native_redty_universe_inv _ _ _ _ HR i eq_refl) as [Hi H].
  split; [exact Hi|]. intro t; rewrite <- (native_lower_lookup rank i Hi); apply H.
Qed.

Theorem native_semantic_type0_empty rank R t :
  NativeRedTyAt rank (univ (literal_stage ord_zero)) R -> ~ R t.
Proof.
  intros HR HT. apply native_redty_at_universe_inv in HR as [_ HR].
  apply HR in HT as [Q HQ]; exact (native_redty_at_zero _ _ HQ).
Qed.

Definition NativeClosedFundamental :=
  forall sf tf M T, HasType (emp_ctx sf tf) M T ->
    exists rank R, NativeRedTyAt rank T R /\ R M.

Theorem native_canonicity_from_fundamental
  (pres : NativeStepClosed) (fund : NativeClosedFundamental) sf tf M T :
  HasType (emp_ctx sf tf) M T -> native_reaches NativeValue M.
Proof.
  intro HT; destruct (fund _ _ _ _ HT) as [rank [R [HR HM]]].
  exact (proj2 (proj1 (native_redty_at_good pres _ _ _ HR) _ HM)).
Qed.
Theorem native_type0_empty_from_fundamental
  (fund : NativeClosedFundamental) sf tf M :
  ~ HasType (emp_ctx sf tf) M (univ (literal_stage ord_zero)).
Proof.
  intro HT; destruct (fund _ _ _ _ HT) as [rank [R [HR HM]]].
  exact (native_semantic_type0_empty _ _ _ HR HM).
Qed.

Lemma native_redty_at_universe_intro rank i :
  ord_lt i rank ->
  NativeRedTyAt rank (univ (literal_stage i)) (fun t => exists Q, NativeRedTyAt i t Q).
Proof.
  intro H; apply (proj2 (native_redty_unfold rank _ _)).
  rewrite <- (native_lower_lookup rank i H). now apply nr_univ.
Qed.
