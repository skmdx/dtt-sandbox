(** * Internal proof transfer for native scope, edits, and confluence. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Internal.TapeConfluence AlgebraicKernel Internal.TapeEncoding Internal.EncodingEquivalence Internal.OperationTransport.
From VTape Require Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).
Module N := AlgebraicKernel.
Module B := ReductionBridge.

Theorem native_scoped_equiv t a x :
  N.scoped a x t = true <->
  O.H_scoped (N.sort_num a) (x (Free Stage)) (x (Local Stage))
    (x (Free Term)) (x (Local Term)) (erase t) = 0.
Proof. exact (B.scoped_equiv t a x). Qed.
Theorem native_lift_erase t a amount cutoff :
  erase (N.lift a amount cutoff t) = O.lift (N.axis_num a) amount cutoff (erase t).
Proof. exact (B.lift_erase t a amount cutoff). Qed.

Lemma result_equiv sh xs ys m m' out :
  N.Result sh xs ys m m' out <-> B.Result sh xs ys m m' out.
Proof.
  unfold N.Result,B.Result.
  split; intros H; destruct H as [H|[H|[a [p [q [b [E [Ex [Ey [H1 [H2 H3]]]]]]]]]]]; auto.
  - right; right; exists a,p,q,b; repeat split; auto; rewrite <- sub_reference; exact H3.
  - right; right; exists a,p,q,b; repeat split; auto; rewrite sub_reference; exact H3.
Qed.
Lemma step_to_bridge t u : N.Step t u -> B.Step t u.
Proof.
  induction 1 as [hd|sh xs ys m m' out Ha Hs Hxy IHxy Hm IHm Hr] using N.Step_ind_full.
  - apply B.step_leaf.
  - eapply B.step_cell; eauto. now apply result_equiv.
Qed.
Lemma step_from_bridge t u : B.Step t u -> N.Step t u.
Proof.
  induction 1 as [hd|sh xs ys m m' out Ha Hs Hxy IHxy Hm IHm Hr] using B.Step_ind_full.
  - apply N.step_leaf.
  - eapply N.step_cell; eauto. now apply result_equiv.
Qed.
Theorem native_step_equiv t u : N.Step t u <-> O.pstep (erase t) (erase u).
Proof. rewrite <- B.step_equiv; split; [apply step_to_bridge|apply step_from_bridge]. Qed.
Lemma steps_to_bridge t u : N.Steps t u -> B.Steps t u.
Proof. induction 1; eauto using B.steps_refl, B.steps_next, step_to_bridge. Qed.
Lemma steps_from_bridge t u : B.Steps t u -> N.Steps t u.
Proof. induction 1; eauto using N.steps_refl, N.steps_next, step_from_bridge. Qed.
Theorem native_steps_equiv t u : N.Steps t u <-> O.msteps (erase t) (erase u).
Proof. rewrite <- B.steps_equiv; split; [apply steps_to_bridge|apply steps_from_bridge]. Qed.
Theorem native_confluence t u v :
  N.Steps t u -> N.Steps t v -> structuralb t = true ->
  exists w, N.Steps u w /\ N.Steps v w /\ structuralb w = true.
Proof.
  intros Hu Hv Ht; apply steps_to_bridge in Hu,Hv.
  destruct (B.algebraic_confluence _ _ _ Hu Hv Ht) as [w [Huw [Hvw Hwf]]].
  exists w; eauto using steps_from_bridge.
Qed.
Theorem native_conv_equiv t u : N.Conv t u <-> O.Conv (erase t) (erase u).
Proof.
  change (N.Conv t u <-> B.Conv t u). rewrite <- B.algebraic_conv_equiv. unfold N.Conv,B.AlgebraicConv; split;
    intros [Ht [Hu [w [Hw [Htw Huw]]]]]; repeat split; auto;
    exists w; eauto using steps_to_bridge, steps_from_bridge.
Qed.
