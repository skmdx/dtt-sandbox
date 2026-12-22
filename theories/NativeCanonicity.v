(** * Head canonical forms for the independent algebraic kernel.
    Head normality is a syntactic condition (no pending head beta redex
    or erasable seal), not an assumption of normalization. *)
From Stdlib Require Import List Arith Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Inductive HeadNormal : tm -> Prop :=
| hn_leaf h : HeadNormal (Node [] h)
| hn_positive b r xs M :
    HeadNormal (mkCell (Positive b r) xs |>> M)
| hn_negative a P M :
    HeadNormal M -> peel a M = None ->
    HeadNormal (cell_apply a P |>> M).

Lemma prepend_inj c d M N :
  c |>> M = d |>> N -> c = d /\ M = N.
Proof. destruct M,N; simpl; intro H; inversion H; auto. Qed.

Lemma headnormal_negative_inv a P M :
  HeadNormal (cell_apply a P |>> M) -> HeadNormal M /\ peel a M = None.
Proof.
  intro H; inversion H; subst.
  - destruct M; discriminate.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E _]; discriminate E end.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E F]; inversion E; subst; auto end.
Qed.

Lemma headnormal_seal_absurd mode M : ~ HeadNormal (cell_seal mode |>> M).
Proof.
  intro H; inversion H; subst.
  - destruct M; discriminate.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E _]; discriminate E end.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E _]; discriminate E end.
Qed.

Lemma peel_domain_lambda d M :
  peel (domain_axis d) (domain_cell Lambda d |>> M) = Some M.
Proof. rewrite peel_prepend; destruct d; reflexivity. Qed.

Section HeadForms.
  Variable UniverseLike : tm -> Prop.
  Variable PiLike : Axis -> tm -> Prop.
  Hypothesis univ_like : forall s, UniverseLike (univ s).
  Hypothesis pi_like : forall d B, PiLike (domain_axis d) (domain_cell Pi d |>> B).
  Hypothesis cumul_univ : forall C A B, Cumul C A B -> UniverseLike A -> UniverseLike B.
  Hypothesis cumul_pi : forall C a A B, Cumul C A B -> PiLike a A -> PiLike a B.
  Hypothesis distinct : forall d B, UniverseLike (domain_cell Pi d |>> B) -> False.
  Hypothesis pi_axis_unique : forall a d B, PiLike a (domain_cell Pi d |>> B) -> a = domain_axis d.

  Definition CanonicalHead (M T : tm) : Prop :=
    (exists s, M = univ s /\ UniverseLike T) \/
    (exists d B, M = domain_cell Pi d |>> B /\ UniverseLike T) \/
    (exists d B, M = domain_cell Lambda d |>> B /\ PiLike (domain_axis d) T).

  Theorem closed_head_forms_aux C M T :
    HasType C M T -> (forall s t, C = emp_ctx s t -> HeadNormal M -> CanonicalHead M T).
  Proof.
    intro H. induction H using hastype_ind with
      (P := fun _ _ => True) (P0 := fun _ _ _ _ => True);
      try exact I; intros sf tf EC Hn.
    - subst C. destruct hd as [[|] st|[x|i]]; simpl in h; try contradiction; try discriminate.
      + destruct h as [u [_ ->]]. left. exists st; split; auto.
      + destruct h as [_ Hbad]; discriminate.
    - right; right. exists d,M; split; auto.
    - right; left. exists d,B; split; auto.
    - exfalso. apply headnormal_negative_inv in Hn as [HM Hpeel].
      specialize (IHHasType sf tf EC HM).
      destruct IHHasType as [[u [E HU]]|[[dom [V [E HU]]]|[dom [V [E HP]]]]].
      + eapply distinct; exact HU.
      + eapply distinct; exact HU.
      + assert (Ax : domain_axis dom = domain_axis d).
        { eapply pi_axis_unique; exact HP. }
        subst M. rewrite <- Ax, peel_domain_lambda in Hpeel; discriminate.
    - exfalso. eapply headnormal_seal_absurd; exact Hn.
    - specialize (IHHasType1 sf tf EC Hn).
      destruct IHHasType1 as [[u [E HU]]|[[d [V [E HU]]]|[d [V [E HP]]]]].
      + left. exists u; split; auto; eapply cumul_univ; eauto.
      + right; left. exists d,V; split; auto; eapply cumul_univ; eauto.
      + right; right. exists d,V; split; auto; eapply cumul_pi; eauto.
  Qed.
End HeadForms.

Definition RawConfluence := forall t u v, raw_wf t -> Steps t u -> Steps t v ->
  exists w, Steps u w /\ Steps v w.
Definition NativeCanonicalHead := CanonicalHead reduces_universe (fun a T => reduces_pi T a).

Lemma syntactic_pi_not_universe d B : ~ reduces_universe (domain_cell Pi d |>> B).
Proof.
  intros [s H]. pose proof (steps_pi_axis _ _ _ H (pi_axis_domain d B)); discriminate.
Qed.
Lemma syntactic_pi_axis a d B : reduces_pi (domain_cell Pi d |>> B) a -> a = domain_axis d.
Proof.
  intros [N [H E]]. pose proof (steps_pi_axis _ _ _ H (pi_axis_domain d B)); congruence.
Qed.
Lemma syntactic_universe_not_pi a s : ~ reduces_pi (univ s) a.
Proof. intros [N [H E]]; apply steps_universe in H; subst; discriminate. Qed.

Theorem closed_head_forms (conf : RawConfluence) sf tf M T :
  HasType (emp_ctx sf tf) M T -> HeadNormal M -> NativeCanonicalHead M T.
Proof.
  intros HT HN.
  eapply (closed_head_forms_aux reduces_universe (fun a T => reduces_pi T a));
    eauto using syntactic_universe_reduces_universe, syntactic_pi_reduces_pi,
    syntactic_pi_not_universe, syntactic_pi_axis.
  - intros C A B; apply (cumul_preserves_reduces_universe conf).
  - intros C a A B; apply (cumul_preserves_reduces_pi conf).
  - exact syntactic_pi_not_universe.
Qed.

Theorem closed_head_universe (conf : RawConfluence) sf tf M s :
  HasType (emp_ctx sf tf) M (univ s) -> HeadNormal M ->
  (exists r, M = univ r) \/ (exists d B, M = domain_cell Pi d |>> B).
Proof.
  intros HT HN.
  destruct (closed_head_forms conf sf tf M (univ s) HT HN)
    as [[r [E _]]|[[d [B [E _]]]|[d [B [_ HP]]]]]; eauto.
  exfalso. exact (syntactic_universe_not_pi _ _ HP).
Qed.

Theorem closed_head_function (conf : RawConfluence) sf tf M d B :
  HasType (emp_ctx sf tf) M (domain_cell Pi d |>> B) -> HeadNormal M ->
  exists e N, M = domain_cell Lambda e |>> N /\ domain_axis e = domain_axis d.
Proof.
  intros HT HN.
  destruct (closed_head_forms conf sf tf M (domain_cell Pi d |>> B) HT HN)
    as [[r [_ HU]]|[[e [N [_ HU]]]|[e [N [E HP]]]]].
  - exfalso. exact (syntactic_pi_not_universe _ _ HU).
  - exfalso. exact (syntactic_pi_not_universe _ _ HU).
  - exists e,N; split; auto. now apply syntactic_pi_axis in HP.
Qed.
