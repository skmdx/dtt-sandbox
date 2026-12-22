(** * Unconditional weak canonicity of the ordinary dependent source
    calculus, and of its elaborated image. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import SurfaceDTT SurfaceReducibility SurfaceCoherence
  SurfaceInstantiation SurfaceInstantiationReduction SurfaceReductionReflection
  SurfaceFundamental SurfaceElaboration AlgebraicKernel NativeCanonicity.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.

Lemma inst_conversion_proven : InstConversion.
Proof.
  intros rho n A B Hr Hlen HC. unfold inst.
  apply (instantiate_conv rho n A B HC 0); [simpl; lia|exact Hr].
Qed.

Theorem surface_closed_fundamental_proven : ClosedFundamental.
Proof.
  exact (surface_closed_fundamental surface_confluence surface_closed_substitution_steps inst_conversion_proven).
Qed.

(** Reachability of a canonical head, not normalization of every subterm
    or accessibility of the reflexive parallel relation. *)
Theorem surface_canonicity M T :
  S.HasType [] M T -> exists N, S.Steps 0 M N /\ canonical_head N.
Proof.
  exact (closed_canonicity_from_fundamental surface_closed_fundamental_proven M T).
Qed.

Theorem surface_universe_canonicity M i :
  S.HasType [] M (S.TypeAt i) ->
  exists N, S.Steps 0 M N /\ ((exists k, N = S.TypeAt k) \/ (exists A B, N = S.Pi A B)).
Proof.
  intros HT.
  destruct (surface_closed_fundamental_proven _ _ HT) as [n [R [HR HM]]].
  apply redty_universe_inv in HR as [_ HP].
  apply HP in HM as [Q HQ].
  destruct (redty_type_head _ _ _ _ HQ) as [_ [N [HS HN]]].
  exists N; split; [exact HS|].
  destruct N; simpl in HN; try contradiction; eauto.
Qed.

Theorem surface_function_canonicity M A B :
  S.HasType [] M (S.Pi A B) ->
  exists D N, S.Steps 0 M (S.Lam D N).
Proof.
  intros HT.
  destruct (surface_closed_fundamental_proven _ _ HT) as [n [R [HR HM]]].
  destruct (redty_view _ _ _ _ HR) as [[i [_ [HS _]]]|[C [D [RA [RB [HS [HA [HB E]]]]]]]].
  - destruct (source_pi_steps _ _ _ _ HS) as [U [V [E _]]]; discriminate.
  - apply E in HM as [_ [HL _]]. exact HL.
Qed.

Theorem surface_type0_consistency M : ~ S.HasType [] M (S.TypeAt 0).
Proof. exact (closed_type0_empty_from_fundamental surface_closed_fundamental_proven M). Qed.

Theorem elaborated_surface_canonicity M T :
  S.HasType [] M T ->
  exists N, K.Steps (elaborate M) N /\ HeadNormal N /\
    ((exists s, N = univ s) \/
      (exists A B, N = Algebraic.prepend (cell_term Pi A) B) \/
      (exists A B, N = Algebraic.prepend (cell_term Lambda A) B)).
Proof.
  intro HT. destruct (surface_canonicity M T HT) as [N [HS HN]].
  exists (elaborate N); split; [now apply (elaborate_steps 0)|].
  destruct N; simpl in HN; try contradiction; simpl elaborate.
  - split; [constructor|left; eexists; reflexivity].
  - split; [constructor|right; right; do 2 eexists; reflexivity].
  - split; [constructor|right; left; do 2 eexists; reflexivity].
Qed.

Theorem elaborated_surface_universe_canonicity M i :
  S.HasType [] M (S.TypeAt i) ->
  exists N, K.Steps (elaborate M) N /\
  ((exists s, N = univ s) \/ (exists A B, N = Algebraic.prepend (cell_term Pi A) B)).
Proof.
  intro HT. destruct (surface_universe_canonicity M i HT) as [N [HS [[k ->]|[A [B ->]]]]].
  - exists (elaborate (S.TypeAt k)); split; [now apply (elaborate_steps 0)|left; eexists; reflexivity].
  - exists (elaborate (S.Pi A B)); split; [now apply (elaborate_steps 0)|right; do 2 eexists; reflexivity].
Qed.

Theorem elaborated_surface_function_canonicity M A B :
  S.HasType [] M (S.Pi A B) ->
  exists D N, K.Steps (elaborate M) (Algebraic.prepend (cell_term Lambda D) N).
Proof.
  intro HT. destruct (surface_function_canonicity M A B HT) as [D [N H]].
  exists (elaborate D),(elaborate N). exact (elaborate_steps 0 _ _ H).
Qed.
