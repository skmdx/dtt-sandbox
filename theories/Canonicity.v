(** * Closed corollaries, using the already verified confluence theorem.
    The shape lemmas themselves do not import the reference calculus. *)
From Stdlib Require Import List.
From VTape Require Import AlgebraicKernel SurfaceDTT NativeCanonicity NativeCanonicityShapes NativeUniverseCanonicity NativePiInversion SurfaceCanonicity.
From VTape Require NativeKernelEquivalence NativeTypingScopeTransfer NativeCanonicityProgress AlgebraicEncoding Confluence.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).
Module S := SurfaceDTT.Surface.
Module K := AlgebraicKernel.

Lemma raw_confluence : RawConfluence.
Proof.
  intros t u v Ht Hu Hv.
  destruct (NativeKernelEquivalence.native_confluence t u v Hu Hv
    (raw_wf_structural t Ht)) as [w [Huw [Hvw _]]].
  exists w; auto.
Qed.

Theorem native_closed_head_forms sf tf M T :
  K.HasType (K.emp_ctx sf tf) M T -> HeadNormal M -> NativeCanonicalHead M T.
Proof. exact (closed_head_forms raw_confluence sf tf M T). Qed.

Theorem native_closed_universe_forms sf tf M s :
  K.HasType (K.emp_ctx sf tf) M (univ s) -> HeadNormal M ->
  (exists r, M = univ r) \/ (exists d B, M = K.domain_cell Pi d |>> B).
Proof. exact (closed_head_universe raw_confluence sf tf M s). Qed.

Theorem native_closed_function_forms sf tf M d B :
  K.HasType (K.emp_ctx sf tf) M (K.domain_cell Pi d |>> B) -> HeadNormal M ->
  exists e N, M = K.domain_cell Lambda e |>> N /\ K.domain_axis e = K.domain_axis d.
Proof. exact (closed_head_function raw_confluence sf tf M d B). Qed.

Theorem surface_closed_normal_forms M T :
  S.HasType [] M T -> Normal M -> Canonical M.
Proof. intros HT HN. exact (closed_normal_intro NativeKernelEquivalence.native_confluence [] M T HT eq_refl HN). Qed.

Theorem surface_closed_universe_forms M i :
  S.HasType [] M (S.TypeAt i) -> Normal M ->
  (exists k, M = S.TypeAt k) \/ (exists A B, M = S.Pi A B).
Proof. exact (closed_normal_universe NativeKernelEquivalence.native_confluence M i). Qed.

Theorem surface_closed_function_forms M A B :
  S.HasType [] M (S.Pi A B) -> Normal M ->
  exists D P, M = S.Lam D P.
Proof. exact (closed_normal_function NativeKernelEquivalence.native_confluence M A B). Qed.

Theorem surface_closed_head_progress M T :
  S.HasType [] M T -> Canonical M \/ exists N, HeadStep M N /\ S.Parallel 0 M N.
Proof. exact (closed_typed_head_progress NativeKernelEquivalence.native_confluence M T). Qed.

Theorem native_closed_universe_rank sf tf s t :
  K.HasType (K.emp_ctx sf tf) (univ s) (univ t) ->
  K.StageLt (K.emp_ctx sf tf) s t.
Proof. exact (closed_universe_strict raw_confluence sf tf s t). Qed.

Theorem native_closed_no_type_in_type sf tf s :
  ~ K.HasType (K.emp_ctx sf tf) (univ s) (univ s).
Proof. exact (closed_no_type_in_type raw_confluence sf tf s). Qed.

Module H := NativeCanonicityProgress.
Module TS := NativeTypingScopeTransfer.

Lemma native_step_preserves_scoped M N a x :
  K.Step M N -> K.scoped a x M = true -> K.scoped a x N = true.
Proof.
  intros HS Hsc.
  apply (proj1 (NativeKernelEquivalence.native_scoped_equiv M a x)) in Hsc.
  apply (proj2 (NativeKernelEquivalence.native_scoped_equiv N a x)).
  apply NativeKernelEquivalence.native_step_equiv in HS.
  eapply Confluence.pstep_H_scoped; eauto.
Qed.

Lemma native_step_preserves_raw M N :
  K.Step M N -> K.raw_wf M -> K.raw_wf N.
Proof.
  intros HS [m [n Hsc]]. exists m,n. eapply native_step_preserves_scoped; eauto.
Qed.

Theorem native_closed_head_progress sf tf M T :
  K.HasType (K.emp_ctx sf tf) M T ->
  (HeadNormal M /\ NativeCanonicalHead M T) \/
  exists N, H.HeadStep M N /\ K.Step M N.
Proof.
  intro HT.
  pose proof (proj1 (TS.native_typing_raw_wf _ _ _ HT)) as Hraw.
  destruct (H.raw_head_progress M Hraw) as [HN|[N HS]].
  - left; split; [exact HN|exact (native_closed_head_forms sf tf M T HT HN)].
  - right; exists N; split; [exact HS|exact (H.raw_headstep_sound M N Hraw HS)].
Qed.

Theorem native_head_eval_sound fuel M N :
  K.raw_wf M -> H.head_eval fuel M = Some N ->
  K.Steps M N /\ K.raw_wf N /\ HeadNormal N.
Proof. exact (H.head_eval_sound native_step_preserves_raw fuel M N). Qed.

(** Precisely the two outstanding metatheoretic obligations. In particular,
    the following reduction-to-canonical result is conditional, NOT a proof
    of general canonicity or normalization. *)
Definition HeadSubjectReduction :=
  forall C M T N, K.HasType C M T -> H.HeadStep M N -> K.HasType C N T.

Definition ClosedHeadTermination :=
  forall sf tf M T, K.HasType (K.emp_ctx sf tf) M T -> Acc H.HeadNext M.

Lemma typed_head_eval (pres : HeadSubjectReduction) fuel C M T N :
  K.HasType C M T -> H.head_eval fuel M = Some N -> K.HasType C N T.
Proof.
  revert C M T N; induction fuel; intros C M T N HT E; simpl in E;
    destruct (H.head_reduce M) as [u|] eqn:Hr.
  - discriminate.
  - now inversion E; subst.
  - eapply IHfuel; [eapply pres; [exact HT|eapply H.head_reduce_sound; exact Hr]|exact E].
  - now inversion E; subst.
Qed.

Theorem native_canonicity_from_head_metatheory
  (pres : HeadSubjectReduction) (term : ClosedHeadTermination) sf tf M T :
  K.HasType (K.emp_ctx sf tf) M T ->
  exists N, K.Steps M N /\ K.HasType (K.emp_ctx sf tf) N T /\
    HeadNormal N /\ NativeCanonicalHead N T.
Proof.
  intro HT. destruct (proj1 (H.head_accessible_iff_evaluates M) (term _ _ _ _ HT)) as [fuel [N E]].
  pose proof (proj1 (TS.native_typing_raw_wf _ _ _ HT)) as Hraw.
  destruct (native_head_eval_sound fuel M N Hraw E) as [HS [_ HN]].
  pose proof (typed_head_eval pres fuel _ _ _ _ HT E) as HTN.
  exists N; split; [exact HS|split; [exact HTN|split; [exact HN|exact (native_closed_head_forms sf tf N T HTN HN)]]].
Qed.

Theorem native_no_type_in_type C s :
  ~ K.HasType C (univ s) (univ s).
Proof. exact (no_type_in_type raw_confluence C s). Qed.

Theorem native_lambda_product_inversion C d N e T :
  K.HasType C (K.domain_cell Lambda d |>> N) (K.domain_cell Pi e |>> T) ->
  exists B sd sb, K.Check C d (inl sd) /\
      K.HasType (K.push_local d C) B (univ sb) /\
      K.HasType (K.push_local d C) N B /\ DomainConv d e /\ K.Conv B T.
Proof.
  apply (lambda_product_inversion raw_confluence native_step_preserves_raw).
  intros C0 M0 T0 HT. exact (proj2 (TS.native_typing_raw_wf _ _ _ HT)).
Qed.
