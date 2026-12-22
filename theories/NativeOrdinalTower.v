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
