(** * Scope algebra independent of the numerical representation.
    Actions are pointwise, so their laws need no functional extensionality. *)
From Stdlib Require Import Bool Arith Lia ZArith.

Record ScopeAction (A : Type) := {
  keep : A -> bool;
  increment : A -> nat
}.
Arguments keep {A}.
Arguments increment {A}.

Definition bit (b : bool) : nat := if b then 1 else 0.
Definition run_action {A} (f : ScopeAction A) (x : A -> nat) (a : A) : nat :=
  bit (keep f a) * x a + increment f a.
Definition identity_action {A} : ScopeAction A :=
  {| keep := fun _ => true; increment := fun _ => 0 |}.
Definition compose_action {A} (f g : ScopeAction A) : ScopeAction A :=
  {| keep := fun a => keep f a && keep g a;
     increment := fun a => increment f a + bit (keep f a) * increment g a |}.

Theorem run_compose {A} (f g : ScopeAction A) x a :
  run_action (compose_action f g) x a =
  run_action f (run_action g x) a.
Proof. unfold run_action, compose_action; simpl.
  destruct (keep f a), (keep g a); simpl; lia.
Qed.
Theorem run_identity {A} (x : A -> nat) a :
  run_action identity_action x a = x a.
Proof. unfold run_action, identity_action; simpl; lia. Qed.
Theorem run_assoc {A} (f g h : ScopeAction A) x a :
  run_action (compose_action f (compose_action g h)) x a =
  run_action (compose_action (compose_action f g) h) x a.
Proof.
  repeat rewrite run_compose.
  change (bit (keep f a) * run_action (compose_action g h) x a + increment f a =
          bit (keep f a) * run_action g (run_action h x) a + increment f a).
  rewrite run_compose; reflexivity.
Qed.

(** The four scope axes are a diamond, not a four-bit word. *)
Inductive Axis := Stage | Term.
Inductive ScopeAxis := Free (a : Axis) | Local (a : Axis).
Definition axis_eqb (a b : Axis) : bool :=
  match a, b with Stage, Stage | Term, Term => true | _, _ => false end.
Definition scope_axis_eqb (a b : ScopeAxis) : bool :=
  match a,b with Free x, Free y | Local x, Local y => axis_eqb x y
  | _, _ => false end.

Definition below (a b : ScopeAxis) : bool :=
  match a,b with
  | Free Stage, _ | _, Local Term => true
  | _, _ => scope_axis_eqb a b
  end.
Definition Downset (p : ScopeAxis -> bool) : Prop :=
  forall a b, below a b = true -> p b = true -> p a = true.

(** The full downset is the identity action of active cells. Only the five
    proper downsets are seals. The optional pair is the canonical product
    of the two incomparable middle-axis choices, or the empty downset. *)
Definition SealMode := option (bool * bool).
Definition seal_mask (m : SealMode) (a : ScopeAxis) : bool :=
  match m with
  | None => false
  | Some (s,t) =>
      match a with
      | Free Stage => true | Local Stage => s | Free Term => t
      | Local Term => false
      end
  end.
Definition meet_seal (a b : SealMode) : SealMode :=
  match a,b with
  | Some (s,t), Some (s',t') => Some (s && s', t && t')
  | _, _ => None
  end.
Theorem seal_mask_meet a b x :
  seal_mask (meet_seal a b) x = seal_mask a x && seal_mask b x.
Proof. destruct a as [[s t]|], b as [[s' t']|], x as [[]|[]];
  simpl; try reflexivity; now rewrite ?andb_false_r.
Qed.
Theorem seal_mask_downset m : Downset (seal_mask m).
Proof.
  destruct m as [[s t]|]; [destruct s,t |]; intros [[]|[]] [[]|[]]; simpl; intuition congruence.
Qed.
Theorem seal_mask_proper m : seal_mask m (Local Term) = false.
Proof. destruct m as [[s t]|]; reflexivity. Qed.

Lemma seal_ext m n :
  (forall a, seal_mask m a = seal_mask n a) -> m = n.
Proof.
  intros H. destruct m as [[s t]|], n as [[s' t']|]; try reflexivity.
  - pose proof (H (Local Stage)) as E; pose proof (H (Free Term)) as F.
    simpl in E,F; subst; reflexivity.
  - specialize (H (Free Stage)); discriminate.
  - specialize (H (Free Stage)); discriminate.
Qed.

Theorem seal_ideal_exact p :
  Downset p -> p (Local Term) = false ->
  exists m : SealMode, (forall a, seal_mask m a = p a) /\
      forall n, (forall a, seal_mask n a = p a) -> n = m.
Proof.
  intros HD HT.
  destruct (p (Free Stage)) eqn:HF.
  - exists (Some (p (Local Stage), p (Free Term))).
    assert (E : forall a, seal_mask (Some (p (Local Stage), p (Free Term))) a = p a).
    { intros [[]|[]]; simpl; auto. }
    split; [exact E | intros n Hn; apply seal_ext; intro a; rewrite E; apply Hn].
  - assert (HS : p (Local Stage) = false).
    { destruct (p (Local Stage)) eqn:E; auto.
      pose proof (HD (Free Stage) (Local Stage) eq_refl E); congruence. }
    assert (HM : p (Free Term) = false).
    { destruct (p (Free Term)) eqn:E; auto.
      pose proof (HD (Free Stage) (Free Term) eq_refl E); congruence. }
    exists None.
    assert (E : forall a, seal_mask None a = p a).
    { intros [[]|[]]; simpl; auto. }
    split; [exact E | intros n Hn; apply seal_ext; intro a; rewrite E; apply Hn].
Qed.

Inductive Role := Lambda | Pi.
Inductive Binder := Stg (limit : bool) | Trm.
Inductive Shape :=
| Seal (mode : SealMode)
| Positive (b : Binder) (r : Role)
| Negative (a : Axis).

Definition binder_axis (b : Binder) : Axis :=
  match b with Stg _ => Stage | Trm => Term end.
Definition role (s : Shape) : Role :=
  match s with Positive _ r => r | _ => Lambda end.
Definition limit_flag (s : Shape) : bool :=
  match s with Positive (Stg l) _ => l | _ => false end.
Definition charge (s : Shape) (a : Axis) : Z :=
  match s with
  | Seal _ => 0%Z
  | Positive b _ => Z.of_nat (bit (axis_eqb (binder_axis b) a))
  | Negative b => (- Z.of_nat (bit (axis_eqb b a)))%Z
  end.
Definition shape_action (s : Shape) : ScopeAction ScopeAxis :=
  {| keep := match s with Seal m => seal_mask m | _ => fun _ => true end;
     increment := match s with Positive b _ =>
         fun a => bit (scope_axis_eqb a (Local (binder_axis b)))
       | _ => fun _ => 0 end |}.

Definition argument_sort (s : Shape) : Axis :=
  match s with Positive (Stg _) _ | Negative Stage => Stage | _ => Term end.
Definition is_seal (s : Shape) : bool :=
  match s with Seal _ => true | _ => false end.
Definition is_negative (s : Shape) : bool :=
  match s with Negative _ => true | _ => false end.
Definition with_role (s : Shape) (r : Role) : Shape :=
  match s with Positive b _ => Positive b r | _ => s end.
Definition dual (b : Binder) : Shape := Negative (binder_axis b).
Definition arity_ok (s : Shape) (n : nat) : bool :=
  match s with
  | Seal _ => Nat.eqb n 0
  | Positive (Stg _) _ => Nat.leb 1 n
  | _ => Nat.eqb n 1
  end.

Theorem seal_action_compose m n x a :
  run_action (shape_action (Seal (meet_seal m n))) x a =
  run_action (compose_action (shape_action (Seal m)) (shape_action (Seal n))) x a.
Proof. unfold run_action, compose_action, shape_action; simpl.
  rewrite seal_mask_meet; lia.
Qed.
Theorem negative_scope_identity a x b :
  run_action (shape_action (Negative a)) x b = x b.
Proof. simpl; unfold run_action; simpl; lia. Qed.
