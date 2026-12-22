(** * Canonicity for the native calculus, including both binder axes and seals.

    The two explicit law records of the semantic fundamental proof are
    discharged here by checked theorems about the actual kernel operations.
    The result is weak-head reachability, not strong normalization of the
    reflexive parallel relation. *)
From Stdlib Require Import List.
From VTape Require Import AlgebraicKernel NativeReducibility NativeReducibilityTower
  NativeReducibilityTransfer NativeCanonicity NativeSemanticEnvDef
  NativeSemanticEnvironmentBase NativeSemanticEnvironmentPush NativeClosureLawsProof
  NativeFundamental NativeFundamentalConsequences.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Theorem native_env_laws_proven : NativeEnvLaws.
Proof.
  constructor.
  - exact native_env_empty.
  - exact native_env_lookup.
  - exact env_push_term_proven.
  - exact env_push_stage_proven.
  - exact native_env_project.
Qed.

Theorem native_closed_fundamental_proven : NativeClosedFundamental.
Proof.
  exact (native_closed_fundamental native_env_laws_proven native_closure_laws_proven).
Qed.

Lemma native_value_headnormal M : NativeValue M -> HeadNormal M.
Proof.
  intros [[ [i ->] | [d [B ->]] ] | [d [B ->]]].
  - constructor.
  - destruct d; constructor.
  - destruct d; constructor.
Qed.

Theorem native_canonicity sf tf M T :
  HasType (emp_ctx sf tf) M T ->
  exists N, Steps M N /\ HeadNormal N /\ NativeValue N.
Proof.
  intro H.
  destruct (native_canonicity_from_semantic_fundamental native_closed_fundamental_proven _ _ _ _ H)
    as [N [HS HV]].
  exists N; split; [exact HS|split; [now apply native_value_headnormal|exact HV]].
Qed.

Theorem native_universe_canonicity sf tf M s :
  HasType (emp_ctx sf tf) M (univ s) ->
  exists N, Steps M N /\ NativeTypeHead N.
Proof.
  exact (native_universe_value_from_fundamental native_closed_fundamental_proven sf tf M s).
Qed.

Theorem native_function_canonicity sf tf M d B :
  HasType (emp_ctx sf tf) M (domain_cell Pi d |>> B) ->
  exists e N, domain_axis e = domain_axis d /\ Steps M (domain_cell Lambda e |>> N).
Proof.
  exact (native_function_value_from_fundamental native_closed_fundamental_proven sf tf M d B).
Qed.

Theorem native_type0_consistency sf tf M :
  ~ HasType (emp_ctx sf tf) M (univ (literal_stage ord_zero)).
Proof.
  exact (native_type0_empty_from_fundamental native_closed_fundamental_proven sf tf M).
Qed.

From VTape Require Import NativeCanonicityShapes NativeCoherence Canonicity.
(** Any literal universe reached from a universe-typed closed term has a
    strictly smaller ordinal rank than the type, not just a universe head. *)
Theorem native_universe_rank_canonicity sf tf M i j :
  HasType (emp_ctx sf tf) M (univ (literal_stage i)) ->
  Steps M (univ (literal_stage j)) -> ord_lt j i.
Proof.
  intros HT HS.
  destruct (native_closed_fundamental_proven _ _ _ _ HT) as [rank [R [HR HM]]].
  destruct (native_redty_at_universe_inv _ _ _ HR) as [_ Hmem].
  destruct (proj1 (Hmem M) HM) as [P HP].
  apply (proj1 (native_redty_unfold i _ _)) in HP.
  pose proof (proj1 (NativeTypingScopeTransfer.native_typing_raw_wf _ _ _ HT)) as Hraw.
  destruct (native_redty_view _ _ _ _ HP) as [[k [Hk [HK _]]]|[d [B [RA [RB [HB _]]]]]].
  - destruct (raw_confluence _ _ _ Hraw HS HK) as [w [H1 H2]].
    apply steps_universe in H1,H2.
    rewrite H1 in H2; apply native_literal_inj in H2; subst k; exact Hk.
  - exfalso. destruct (raw_confluence _ _ _ Hraw HS HB) as [w [H1 H2]].
    apply steps_universe in H1; subst.
    pose proof (steps_pi_axis _ _ _ H2 (pi_axis_domain d B)); discriminate.
Qed.
