(** * Unconditional strong normalization for arbitrary native contexts.

    Free-stage evaluation transports typing to a context with no free
    stage declarations and reflects genuine contraction accessibility;
    the open reducibility fundamental lemma handles free term declarations.
    No axiom or external semantic parameter remains in the final theorem. *)
From Stdlib Require Import List Arith.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeTypingScopeTransfer
  NativeStrictReduction NativeStrictReductionRegression NativeContractEnumeration
  NativeStrongNormalization NativeSNSubstitution NativeSNRules NativeSNFundamental
  NativeFreeTermSNFundamental NativeFreeStageEvaluation NativeFreeStageTyping
  NativeCanonicityProgress NativeSNInterpretation Canonicity.
Import ListNotations Algebraic.

Theorem native_strong_normalization C M T :
  HasType C M T -> ContractSN M.
Proof.
  intro HT.
  destruct (eval_free_stage_typing_exists C M T HT) as [F [_ [Hno HT']]].
  apply (eval_free_stage_sn_reflect F M).
  - apply raw_wf_structural; exact (proj1 (native_typing_raw_wf C M T HT)).
  - exact (native_strong_normalization_no_free_stage _ _ _ Hno HT').
Qed.

Theorem native_strict_parallel_normalization C M T :
  HasType C M T -> Acc (fun N M => StrictParallel M N) M.
Proof.
  intro HT; apply contract_sn_strict_parallel.
  exact (native_strong_normalization C M T HT).
Qed.

Theorem native_typed_no_self_contraction C M T :
  HasType C M T -> ~ Contract1 M M.
Proof. intros HT HC; exact (contract1_loop_not_sn M HC (native_strong_normalization C M T HT)). Qed.

(** Explicit sequence formulation of strong normalization. *)
Lemma contract_sn_no_infinite M : ContractSN M ->
  forall f : nat -> tm, f 0 = M -> ~ (forall n, Contract1 (f n) (f (S n))).
Proof.
  intro H; induction H as [M H IH]; intros f E HS.
  assert (H0 : Contract1 M (f 1)) by (rewrite <- E; exact (HS 0)).
  exact (IH (f 1) H0 (fun n => f (S n)) eq_refl (fun n => HS (S n))).
Qed.
Theorem native_no_infinite_reduction C M T :
  HasType C M T -> forall f, f 0 = M -> ~ (forall n, Contract1 (f n) (f (S n))).
Proof. intros HT; apply contract_sn_no_infinite, (native_strong_normalization C M T); exact HT. Qed.

Theorem native_head_eval_terminates C M T :
  HasType C M T -> exists fuel N, head_eval fuel M = Some N.
Proof.
  intro HT; apply (proj1 (head_accessible_iff_evaluates M)).
  apply contract_sn_head_accessible, (native_strong_normalization C M T); exact HT.
Qed.

(** A deterministic full normalizer, with executable finite branching;
    fuel counts contractions, including reductions in annotations and
    below binders. Failure means the given fuel was insufficient. *)
Fixpoint contract_eval (fuel : nat) (M : tm) : option tm :=
  match contract_successors M with
  | [] => Some M
  | N :: _ => match fuel with 0 => None | S k => contract_eval k N end
  end.

Lemma contract_eval_sound fuel M N :
  contract_eval fuel M = Some N -> ContractSteps M N /\ ContractNormal N.
Proof.
  revert M N; induction fuel; intros M N H; simpl in H;
    destruct (contract_successors M) as [|U us] eqn:E.
  - inversion H; subst; split; [constructor|].
    intros u HC; apply contract_successors_complete in HC; rewrite E in HC; contradiction.
  - discriminate.
  - inversion H; subst; split; [constructor|].
    intros u HC; apply contract_successors_complete in HC; rewrite E in HC; contradiction.
  - destruct (IHfuel _ _ H) as [HS HN]; split; [|exact HN].
    eapply cs_next; [apply contract_successors_sound; rewrite E; left; reflexivity|exact HS].
Qed.

Lemma contract_sn_eval M : ContractSN M -> exists fuel N, contract_eval fuel M = Some N.
Proof.
  intro H; induction H as [M H IH].
  destruct (contract_successors M) as [|U us] eqn:E.
  - exists 0,M; simpl; now rewrite E.
  - assert (HC : Contract1 M U) by (apply contract_successors_sound; rewrite E; left; reflexivity).
    destruct (IH U HC) as [k [N HN]]. exists (S k),N; simpl; now rewrite E.
Qed.

Theorem native_full_eval_terminates C M T :
  HasType C M T -> exists fuel N, contract_eval fuel M = Some N /\ ContractNormal N.
Proof.
  intro HT.
  destruct (contract_sn_eval M (native_strong_normalization C M T HT)) as [fuel [N E]].
  exists fuel,N; split; [exact E|exact (proj2 (contract_eval_sound fuel M N E))].
Qed.

Theorem native_full_normal_form C M T :
  HasType C M T -> exists N, ContractSteps M N /\ ContractNormal N.
Proof.
  intro HT. destruct (native_full_eval_terminates C M T HT) as [fuel [N [E _]]].
  exists N; exact (contract_eval_sound fuel M N E).
Qed.

Theorem native_unique_full_normal_form C M T U V :
  HasType C M T -> ContractSteps M U -> ContractNormal U ->
  ContractSteps M V -> ContractNormal V -> U = V.
Proof.
  intros HT H1 HU H2 HV.
  pose proof (proj1 (native_typing_raw_wf C M T HT)) as Hraw.
  pose proof (contract_steps_parallel M U Hraw H1) as HS1.
  pose proof (contract_steps_parallel M V Hraw H2) as HS2.
  destruct (raw_confluence _ _ _ Hraw HS1 HS2) as [w [HUw HVw]].
  apply (contract_normal_steps_identity U w HU) in HUw.
  apply (contract_normal_steps_identity V w HV) in HVw.
  congruence.
Qed.
