(** * Strict ordinal stratification of the native reducibility relation.
    No native fundamental lemma is asserted here. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeOrdinalTower NativeReducibility NativeCanonicityShapes NativeStageValuation.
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
