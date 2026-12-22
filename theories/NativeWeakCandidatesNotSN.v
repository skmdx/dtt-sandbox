(** Why the weak-head logical relation must be strengthened for SN.
    This is an untyped counterexample to strengthening the candidate
    property, NOT a counterexample to SN of well-typed terms. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeStrictReduction NativeReducibility
  NativeReducibilityTower NativeOrdinalTower AlgebraicRegression NativeCanonicityFull.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition discarded_omega :=
  cell_apply Term omega_self |>> cell_term Lambda (U 0) |>> U 0.

Example discarded_omega_closed : NativeClosed Term discarded_omega.
Proof. reflexivity. Qed.
Example discarded_omega_contracts_to_universe : Contract1 discarded_omega (U 0).
Proof. unfold discarded_omega; eapply contract1_beta; reflexivity. Qed.
Example discarded_omega_has_self_contraction : Contract1 discarded_omega discarded_omega.
Proof.
  unfold discarded_omega.
  exact (contract1_arg (Negative Term) [] [] omega_self omega_self
    (cell_term Lambda (U 0) |>> U 0) omega_self_contracts).
Qed.
Theorem discarded_omega_not_sn : ~ ContractSN discarded_omega.
Proof. apply contract1_loop_not_sn, discarded_omega_has_self_contraction. Qed.

Theorem discarded_omega_reaches_value : native_reaches NativeValue discarded_omega.
Proof.
  exists (U 0); split.
  - eapply steps_next; [|constructor].
    apply (contract1_sound _ _ discarded_omega_contracts_to_universe Term (depth4 0 0 0 0)); [intros []; apply Nat.le_0_l|exact discarded_omega_closed].
  - left; left. exists ord_zero; reflexivity.
Qed.

Theorem weak_candidate_contains_non_sn :
  exists rank A R M, NativeRedTyAt rank A R /\ R M /\ ~ ContractSN M.
Proof.
  exists (Ord 0 2),(U 1),
    (fun t => exists Q, NativeRedTyAt (Ord 0 1) t Q),discarded_omega.
  split.
  - apply (native_redty_at_universe_intro (Ord 0 2) (Ord 0 1)). apply ord_lt_lex; simpl; right; lia.
  - split; [|apply discarded_omega_not_sn].
    exists (fun t => exists Q, NativeRedTyAt ord_zero t Q).
    apply (proj2 (native_redty_unfold (Ord 0 1) _ _)).
    eapply nr_expand with (B := U 0).
    + exact discarded_omega_closed.
    + eapply steps_next; [|constructor].
      apply (contract1_sound _ _ discarded_omega_contracts_to_universe Term (depth4 0 0 0 0)); [intros []; apply Nat.le_0_l|exact discarded_omega_closed].
    + apply (proj1 (native_redty_unfold (Ord 0 1) _ _)).
      apply (native_redty_at_universe_intro (Ord 0 1) ord_zero).
      apply ord_lt_lex; simpl; right; lia.
Qed.

(** By the already established consistency theorem, the example is not
    well typed at the empty universe. The example makes no assertion of
    typability at a different type. *)
Corollary discarded_omega_not_at_type0 sf tf :
  ~ HasType (emp_ctx sf tf) discarded_omega (univ (literal_stage ord_zero)).
Proof. apply native_type0_consistency. Qed.

From VTape Require Import NativePiInversion NativeCanonicity NativeCanonicityShapes Canonicity NativeTypingScopeTransfer.
Theorem application_typing_origin C M T :
  HasType C M T -> forall a p f, M = cell_apply a p |>> f ->
  exists d B B', domain_axis d = a /\ HasType C f (domain_cell Pi d |>> B) /\
    Check C d (inr p) /\ sub a p 0 B = Some B'.
Proof.
  intro HT. induction HT using hastype_ind with
    (P := fun _ _ => True) (P0 := fun _ _ _ _ => True);
    try exact I; intros a0 p0 f E0.
  - destruct f; discriminate.
  - apply prepend_inj in E0 as [Heq _]; destruct d; discriminate.
  - apply prepend_inj in E0 as [Heq _]; destruct d; discriminate.
  - apply prepend_inj in E0 as [Heq E']; inversion Heq; subst a0 p0 f.
    exists d,B,B'; auto.
  - apply prepend_inj in E0 as [Heq _]; discriminate.
  - eapply IHHT1; eauto.
Qed.

Lemma leaf_type_universe_like C M T :
  HasType C M T -> forall hd, M = Node [] hd ->
  (forall A, HeadType C hd A -> reduces_universe A) -> reduces_universe T.
Proof.
  intro HT; induction HT using hastype_ind with
    (P := fun _ _ => True) (P0 := fun _ _ _ _ => True);
    try exact I; intros h0 Eeq HH; try (destruct M; discriminate).
  - inversion Eeq; subst; now apply HH.
  - destruct B; discriminate.
  - destruct E; discriminate.
  - eapply cumul_preserves_reduces_universe; [exact raw_confluence|exact c|].
    eapply IHHT1; eauto.
Qed.

Theorem omega_fun_not_typed C T : ~ HasType C omega_fun T.
Proof.
  intro HT.
  destruct (lambda_typing_inversion raw_confluence native_step_preserves_raw
    (fun C M T H => proj2 (native_typing_raw_wf C M T H))
    C omega_fun T HT (TermDomain (U 0))
    (cell_apply Term (var (BVar 0)) |>> var (BVar 0)) eq_refl)
    as [B [sd [sb [HD [HB [HM HC]]]]]].
  destruct (application_typing_origin _ _ _ HM Term (var (BVar 0)) (var (BVar 0)) eq_refl)
    as [d [D [D' [Hd [Hvar _]]]]].
  assert (HU : reduces_universe (domain_cell Pi d |>> D)).
  { eapply leaf_type_universe_like; [exact Hvar|reflexivity|].
    intros A Hhead. simpl in Hhead. inversion Hhead; subst.
    change (reduces_universe (U 0)); apply syntactic_universe_reduces_universe. }
  exact (syntactic_pi_not_universe _ _ HU).
Qed.

Theorem omega_self_not_typed C T : ~ HasType C omega_self T.
Proof.
  intro HT.
  destruct (application_typing_origin _ _ _ HT Term omega_fun omega_fun eq_refl)
    as [d [B [B' [_ [HF _]]]]].
  exact (omega_fun_not_typed _ _ HF).
Qed.

Theorem discarded_omega_not_typed C T : ~ HasType C discarded_omega T.
Proof.
  intro HT.
  destruct (application_typing_origin _ _ _ HT Term omega_self (cell_term Lambda (U 0) |>> U 0) eq_refl)
    as [d [B [B' [Hd [_ [HP _]]]]]].
  destruct d; [discriminate|].
  inversion HP; subst.
  eapply omega_self_not_typed; eauto.
Qed.
