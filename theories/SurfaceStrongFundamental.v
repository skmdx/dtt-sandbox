(** Strong normalization of the ordinary surface calculus by strict
    reduction simulation in the native calculus. *)
From Stdlib Require Import List.
From VTape Require Import SurfaceDTT SurfaceElaboration SurfaceStrongNormalization AlgebraicKernel NativeStrictReduction NativeSNFull.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Lemma elaborate_beta1 M N :
  Beta1 M N -> Contract1 (elaborate M) (elaborate N).
Proof.
  induction 1 as [A M P|f M N H IH].
  - simpl elaborate. eapply contract1_beta.
    + rewrite K.peel_prepend; reflexivity.
    + apply elaborate_sub.
  - destruct f as [[] A|[] B|P|F]; simpl S.fill; simpl S.bind_expr; simpl elaborate.
    + now apply contract1_tail.
    + now apply contract1_tail.
    + exact (contract1_arg (Positive Trm Lambda) [] [] _ _ _ IH).
    + exact (contract1_arg (Positive Trm Pi) [] [] _ _ _ IH).
    + now apply contract1_tail.
    + exact (contract1_arg (Negative Term) [] [] _ _ _ IH).
Qed.

Theorem elaborate_beta_steps M N :
  BetaSteps M N -> ContractSteps (elaborate M) (elaborate N).
Proof. induction 1; eauto using cs_refl,cs_next,elaborate_beta1. Qed.

Theorem elaborate_sn_reflect M : ContractSN (elaborate M) -> SN M.
Proof.
  intro H; remember (elaborate M) as t eqn:E in H; revert M E.
  induction H as [t H IH]; intros M ->; constructor.
  intros N HN. exact (IH _ (elaborate_beta1 _ _ HN) N eq_refl).
Qed.

Theorem surface_strong_normalization G M T : S.HasType G M T -> SN M.
Proof.
  intros HT. apply elaborate_sn_reflect.
  eapply native_strong_normalization. exact (elaborate_has_type _ _ _ HT).
Qed.
