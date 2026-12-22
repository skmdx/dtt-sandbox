(** * Universe rank inversion for closed and open well-typed universe heads.
    This does not assume a normalization theorem. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity NativeStageValuation.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma ord_le_trans_native a b c : ord_le a b -> ord_le b c -> ord_le a c.
Proof. unfold ord_le; intros [H|[E H]] [H'|[E' H']]; [left|left|left|right]; lia. Qed.

Lemma stage_lt_le_trans C s t u : StageLt C s t -> StageLe C t u -> StageLt C s u.
Proof.
  intros [Hs [_ Hst]] [_ [Hu Htu]]. split; [exact Hs|split; [exact Hu|]].
  intros F B HV; unfold ord_lt in *; eapply ord_le_trans_native; eauto.
Qed.

Lemma stage_le_refl C s : StageWf C s -> StageLe C s s.
Proof. intro H; split; [exact H|split; [exact H|]]. intros F B _; right; auto. Qed.

Lemma universe_reduct_unique (conf : RawConfluence) A s t :
  raw_wf A -> Steps A (univ s) -> Steps A (univ t) -> s = t.
Proof.
  intros HA Hs Ht. destruct (conf _ _ _ HA Hs Ht) as [w [H1 H2]].
  apply steps_universe in H1,H2. rewrite H1 in H2; inversion H2; reflexivity.
Qed.

Lemma cumul_universe_rank (conf : RawConfluence) C A B s :
  Cumul C A B -> StageWf C s -> Steps A (univ s) ->
    exists t, StageLe C s t /\ Steps B (univ t).
Proof.
  intros HC Hs Hred. destruct HC as [HC|[i [j [HC [Hle HD]]]]].
  - destruct HC as [HA [HB [w [Hw [HP HQ]]]]].
    destruct (conf _ _ _ HA HP Hred) as [v [Hv1 Hv2]].
    apply steps_universe in Hv2; subst v.
    exists s; split; [now apply stage_le_refl|eapply steps_append; eauto].
  - destruct HC as [HA [_ [w [_ [HP HQ]]]]].
    apply steps_universe in HQ; subst w.
    assert (E: s = i) by (eapply universe_reduct_unique; eauto).
    subst i. destruct HD as [_ [_ [w [_ [HP' HQ']]]]].
    apply steps_universe in HP'; subst w. exists j; auto.
Qed.

Theorem universe_typing_rank (conf : RawConfluence) C M T :
  HasType C M T -> forall s, M = univ s ->
    exists t, StageLt C s t /\ Steps T (univ t).
Proof.
  intro HT; induction HT using hastype_ind with
    (P := fun _ _ => True) (P0 := fun _ _ _ _ => True);
    try exact I; intros target_stage EE; try (destruct M; discriminate).
  - inversion EE; subst hd. simpl in h. destruct h as [t [H ->]].
    exists t; split; [exact H|constructor].
  - destruct B; discriminate.
  - destruct E; discriminate.
  - destruct (IHHT1 target_stage EE) as [t [Hlt Hstep]].
    destruct (cumul_universe_rank conf C A B t c (proj1 (proj2 Hlt)) Hstep) as [u [Hle Hu]].
    exists u; split; auto. eapply stage_lt_le_trans; eauto.
Qed.

Lemma empty_valid_val sf tf F B : ValidStageVal (emp_ctx sf tf) F B.
Proof. split; simpl; intros; discriminate || lia. Qed.

Theorem closed_universe_strict (conf : RawConfluence) sf tf s t :
  HasType (emp_ctx sf tf) (univ s) (univ t) ->
  StageLt (emp_ctx sf tf) s t.
Proof.
  intro H. destruct (universe_typing_rank conf _ _ _ H s eq_refl) as [r [Hlt Hr]].
  apply steps_universe in Hr. inversion Hr; subst. exact Hlt.
Qed.

Theorem closed_no_type_in_type (conf : RawConfluence) sf tf s :
  ~ HasType (emp_ctx sf tf) (univ s) (univ s).
Proof.
  intro H; apply (closed_universe_strict conf) in H.
  destruct H as [_ [_ Hlt]].
  specialize (Hlt (fun _ => ord_zero) (fun _ => ord_zero) (empty_valid_val sf tf _ _)).
  unfold ord_lt,ord_le,ord_add in Hlt; simpl in Hlt; lia.
Qed.

Theorem no_type_in_type (conf : RawConfluence) C s :
  ~ HasType C (univ s) (univ s).
Proof.
  intro H. pose proof (typing_context_wf C _ _ H) as HW.
  destruct (universe_typing_rank conf _ _ _ H s eq_refl) as [r [Hlt Hr]].
  apply steps_universe in Hr. inversion Hr; subst.
  exact (stage_lt_irrefl C s HW Hlt).
Qed.
