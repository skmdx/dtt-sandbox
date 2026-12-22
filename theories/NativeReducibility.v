From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityProgress.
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

