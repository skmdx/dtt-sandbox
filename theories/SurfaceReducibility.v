From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT.
Import ListNotations.
Module S := Surface.

(** The interpretations are Prop-valued predicates on source terms. The
    universe interpretation only quantifies over a strictly lower layer.
    This avoids an inductive-recursive encoding. *)
Definition Pred := S.Expr -> Prop.
Definition Lower := nat -> S.Expr -> Pred -> Prop.
Definition canonical_head (t : S.Expr) : Prop :=
  match t with S.TypeAt _ | S.Pi _ _ | S.Lam _ _ => True | _ => False end.
Definition type_head (t : S.Expr) : Prop :=
  match t with S.TypeAt _ | S.Pi _ _ => True | _ => False end.
Definition reaches (H : S.Expr -> Prop) (t : S.Expr) :=
  exists u, S.Steps 0 t u /\ H u.
Definition reaches_lambda t :=
  exists A M, S.Steps 0 t (S.Lam A M).

Definition product_candidate (RA : Pred) (RB : S.Expr -> Pred) : Pred :=
  fun f => S.Scoped 0 f /\ reaches_lambda f /\
           forall p, RA p -> RB p (S.App f p).

Inductive RedTy (n : nat) (lower : Lower) : S.Expr -> Pred -> Prop :=
| red_univ i :
    i < n ->
    RedTy n lower (S.TypeAt i) (fun t => exists R, lower i t R)
| red_pi A B RA RB :
    S.Scoped 0 (S.Pi A B) ->
    RedTy n lower A RA ->
    (forall p, RA p -> RedTy n lower (S.sub p 0 B) (RB p)) ->
    RedTy n lower (S.Pi A B) (product_candidate RA RB)
| red_expand A B R :
    S.Scoped 0 A -> S.Steps 0 A B -> RedTy n lower B R ->
    RedTy n lower A R
| red_ext A R R' :
    RedTy n lower A R -> (forall t, R t <-> R' t) ->
    RedTy n lower A R'.

Fixpoint tower (n : nat) : Lower :=
  match n with
  | 0 => fun _ _ _ => False
  | Datatypes.S m =>
      fun i => if Nat.eqb i m then RedTy m (tower m) else tower m i
  end.
Definition RedTyAt n := RedTy n (tower n).

Lemma tower_lt n i : i < n -> tower n i = RedTyAt i.
Proof.
  revert i; induction n as [|n IH]; intros i H; [lia|].
  cbn [tower]; destruct (i =? n) eqn:E.
  - apply Nat.eqb_eq in E; subst; reflexivity.
  - apply IH; apply Nat.eqb_neq in E; lia.
Qed.
Lemma tower_ge n i : n <= i -> forall A R, ~ tower n i A R.
Proof.
  revert i; induction n as [|n IH]; intros i H A R; [simpl; tauto|].
  cbn [tower]; destruct (i =? n) eqn:E.
  - apply Nat.eqb_eq in E; lia.
  - apply IH; lia.
Qed.

Lemma source_steps_trans n x y z : S.Steps n x y -> S.Steps n y z -> S.Steps n x z.
Proof. induction 1; auto; eauto using S.steps_step. Qed.
Lemma source_steps_app_fun n f f' p :
  S.Scoped n p -> S.Steps n f f' -> S.Steps n (S.App f p) (S.App f' p).
Proof.
  intros Hp H; induction H.
  - constructor.
  - eapply S.steps_step; [apply S.pr_app; eauto using S.parallel_refl|exact IHSteps].
Qed.

Theorem redty_type_head n L A R :
  RedTy n L A R -> S.Scoped 0 A /\ reaches type_head A.
Proof.
  induction 1 as [i Hi|A B RA RB Hs HA IHA HB IHB|A B R Hs Hstep HB IHB|A R R' HR IHR Hext].
  - split; [reflexivity|exists (S.TypeAt i); split; [constructor|exact I]].
  - split; [exact Hs|exists (S.Pi A B); split; [constructor|exact I]].
  - destruct IHB as [_ [w [Hsw Hhw]]].
    split; [exact Hs|exists w; eauto using source_steps_trans].
  - exact IHR.
Qed.
Lemma type_head_canonical t : type_head t -> canonical_head t.
Proof. destruct t; simpl; tauto. Qed.

(** A candidate is well scoped, has a path to a canonical outer form, and
    is closed under multi-step backward expansion. *)
Definition Good (R : Pred) :=
  (forall t, R t -> S.Scoped 0 t /\ reaches canonical_head t) /\
  (forall t u, S.Scoped 0 t -> S.Steps 0 t u -> R u -> R t).

Theorem redty_good n L A R :
  (forall i t P, i < n -> L i t P -> S.Scoped 0 t /\ reaches type_head t) ->
  (forall i t u P, i < n -> S.Scoped 0 t -> S.Steps 0 t u -> L i u P -> L i t P) ->
  RedTy n L A R -> Good R.
Proof.
  intros Hhead Hexp HR.
  induction HR as [i Hi|A B RA RB Hs HA IHA HB IHB|A B R Hs Hstep HB IHB|A R R' HR IHR Hext].
  - split.
    + intros t [P HP]; destruct (Hhead _ _ _ Hi HP) as [Hst [u [Htu Hu]]].
      split; [exact Hst|exists u; eauto using type_head_canonical].
    + intros t u Hst Htu [P HP]; exists P; eauto.
  - destruct IHA as [HAhead HAexp]. split.
    + intros f [Hsf [[D [M Hf]] Hprod]].
      split; [exact Hsf|exists (S.Lam D M); split; [exact Hf|exact I]].
    + intros f g Hsf Hfg [Hsg [[D [M Hg]] Hprod]].
      split; [exact Hsf|split].
      * exists D,M; eauto using source_steps_trans.
      * intros p Hp. destruct (HAhead _ Hp) as [Hsp _].
        destruct (IHB _ Hp) as [_ HBexp].
        eapply HBexp with (u := S.App g p).
        -- unfold S.Scoped in *; simpl; now rewrite Hsf,Hsp.
        -- now apply source_steps_app_fun.
        -- now apply Hprod.
  - exact IHB.
  - destruct IHR as [HheadR HexpR]; split.
    + intros t Ht; apply HheadR; now apply Hext.
    + intros t u Hst Htu Hu; apply Hext; eapply HexpR; [exact Hst|exact Htu|now apply Hext].
Qed.

Theorem redty_at_good n A R : RedTyAt n A R -> Good R.
Proof.
  apply redty_good.
  - intros i t P Hi H; rewrite (tower_lt n i Hi) in H; eauto using redty_type_head.
  - intros i t u P Hi Hst Htu H; rewrite (tower_lt n i Hi) in *.
    eapply red_expand; eauto.
Qed.

Lemma redty_mono n L A R : RedTy n L A R ->
  forall m L', n <= m -> (forall i, i < n -> L i = L' i) -> RedTy m L' A R.
Proof.
  induction 1 as [i Hi|A B RA RB Hs HA IHA HB IHB|A B R Hs Hstep HB IHB|A R R' HR IHR Hext];
    intros m L' Hnm HL.
  - rewrite (HL i Hi); apply red_univ; lia.
  - apply red_pi; eauto.
  - eapply red_expand; eauto.
  - eapply red_ext; eauto.
Qed.
Theorem redty_at_mono n m A R :
  n <= m -> RedTyAt n A R -> RedTyAt m A R.
Proof.
  intros Hnm H; eapply redty_mono; [exact H|exact Hnm|].
  intros i Hi; rewrite !tower_lt; try lia; reflexivity.
Qed.
Theorem redty_universe_cumul i j t :
  i <= j -> (exists R, RedTyAt i t R) -> exists R, RedTyAt j t R.
Proof. intros Hij [R HR]; exists R; eauto using redty_at_mono. Qed.
Theorem semantic_canonicity n A R t :
  RedTyAt n A R -> R t ->
  S.Scoped 0 t /\ reaches canonical_head t.
Proof. intros HR; exact (proj1 (redty_at_good _ _ _ HR) t). Qed.

(** Inversion through arbitrary expansion and extensional interpretation
    changes. At a universe, both the level and the candidate are forced. *)
Theorem redty_view n L T R : RedTy n L T R ->
  (exists i, i < n /\ S.Steps 0 T (S.TypeAt i) /\
      forall t, R t <-> exists P, L i t P) \/
  (exists A B RA RB, S.Steps 0 T (S.Pi A B) /\
      RedTy n L A RA /\
      (forall p, RA p -> RedTy n L (S.sub p 0 B) (RB p)) /\
      (forall t, R t <-> product_candidate RA RB t)).
Proof.
  induction 1 as [i Hi|A B RA RB Hs HA IHA HB IHB|A B R Hs Hstep HB IHB|A R R' HR IHR Hext].
  - left; exists i; split; [exact Hi|split; [constructor|intro; reflexivity]].
  - right; exists A,B,RA,RB; split; [constructor|split; [exact HA|split; [exact HB|intro; reflexivity]]].
  - destruct IHB as [[i [Hi [HBi Hpred]]] | [D [M [RA [RB [Hp [Hd [Hm Hpred]]]]]]]].
    + left; exists i; split; [exact Hi|split; [eauto using source_steps_trans|exact Hpred]].
    + right; exists D,M,RA,RB; split; [eauto using source_steps_trans|split; [exact Hd|split; [exact Hm|exact Hpred]]].
  - destruct IHR as [[i [Hi [HBi Hpred]]] | [D [M [RA [RB [Hp [Hd [Hm Hpred]]]]]]]].
    + left; exists i; split; [exact Hi|split; [exact HBi|intro t; rewrite <- (Hext t), Hpred; reflexivity]].
    + right; exists D,M,RA,RB; split; [exact Hp|split; [exact Hd|split; [exact Hm|intro t; rewrite <- (Hext t), Hpred; reflexivity]]].
Qed.

Lemma source_universe_steps n i u : S.Steps n (S.TypeAt i) u -> u = S.TypeAt i.
Proof.
  intro H; remember (S.TypeAt i) as T eqn:E in H; induction H; subst t.
  - reflexivity.
  - inversion H; subst; now apply IHSteps.
Qed.
Theorem redty_universe_inv n i R :
  RedTyAt n (S.TypeAt i) R ->
  i < n /\ (forall t, R t <-> exists P, RedTyAt i t P).
Proof.
  intro H; destruct (redty_view _ _ _ _ H) as [[j [Hj [Hs Hp]]] | [D [M [RA [RB [Hp _]]]]]].
  - apply source_universe_steps in Hs; injection Hs as ->.
    split; [assumption|intro t; rewrite <- (tower_lt n i Hj); apply Hp].
  - apply source_universe_steps in Hp; discriminate.
Qed.
Theorem redty_universe_coherence n m i R Q :
  RedTyAt n (S.TypeAt i) R -> RedTyAt m (S.TypeAt i) Q ->
  forall t, R t <-> Q t.
Proof.
  intros HR HQ t; destruct (redty_universe_inv _ _ _ HR) as [_ ER].
  destruct (redty_universe_inv _ _ _ HQ) as [_ EQ].
  rewrite ER,EQ; reflexivity.
Qed.
Lemma redty_universe_intro n i : i < n ->
  RedTyAt n (S.TypeAt i) (fun t => exists P, RedTyAt i t P).
Proof.
  intro H; rewrite <- (tower_lt n i H); apply red_univ; exact H.
Qed.

(** Semantic abstraction is justified by beta expansion, not by a theorem
    that typing judgments survive reduction. *)
Theorem semantic_lambda_intro n A B M RA RB :
  RedTyAt n A RA ->
  (forall p, RA p -> RedTyAt n (S.sub p 0 B) (RB p)) ->
  S.Scoped 0 (S.Lam A M) ->
  (forall p, RA p -> RB p (S.sub p 0 M)) ->
  product_candidate RA RB (S.Lam A M).
Proof.
  intros HA HB Hs HM; split; [exact Hs|split].
  - exists A,M; constructor.
  - intros p Hp.
    pose proof (proj1 (redty_at_good _ _ _ HA) _ Hp) as [Hsp _].
    pose proof (proj2 (redty_at_good _ _ _ (HB _ Hp))) as Hexpand.
    eapply Hexpand with (u := S.sub p 0 M).
    + unfold S.Scoped in *; simpl in *; now rewrite Hs,Hsp.
    + unfold S.Scoped in Hs; simpl in Hs; apply andb_true_iff in Hs as [Hsa Hsm].
      eapply S.steps_step; [eapply S.pr_beta; eauto using S.parallel_refl|constructor].
    + now apply HM.
Qed.
Theorem semantic_apply RA RB f p :
  product_candidate RA RB f -> RA p -> RB p (S.App f p).
Proof. intros [_ [_ H]]; auto. Qed.

Lemma source_lift_zero t : forall n, S.lift 0 n t = t.
Proof.
  induction t; intro cut; simpl; try solve [f_equal; auto].
  destruct (cut <=? i); [now rewrite Nat.add_0_r|reflexivity].
Qed.
Theorem universe_identity_semantic n i : i < n ->
  exists R, RedTyAt n (S.Pi (S.TypeAt i) (S.TypeAt i)) R /\
    R (S.Lam (S.TypeAt i) (S.Var 0)).
Proof.
  intro H.
  set (R := fun t => exists P, RedTyAt i t P).
  assert (HR : RedTyAt n (S.TypeAt i) R) by (apply redty_universe_intro; exact H).
  exists (product_candidate R (fun _ => R)); split.
  - apply red_pi; [reflexivity|exact HR|intros; exact HR].
  - eapply semantic_lambda_intro with (B := S.TypeAt i); [exact HR|intros; exact HR|reflexivity|].
    intros p Hp; simpl; now rewrite source_lift_zero.
Qed.

