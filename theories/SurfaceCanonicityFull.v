(** Native canonicity and consistency restricted to the ordinary
    surface fragment, with reduction reflection back into the source. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import SurfaceDTT SurfaceElaboration SurfaceCanonicity SurfaceReductionReflection SurfaceInstantiationReduction AlgebraicKernel NativeCanonicity NativeCanonicityFull NativeReducibility.
Import ListNotations Algebraic.
Module S := Surface.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

(** The substitution/conversion fact is independent of the deleted
    source logical-relations model. *)
Definition inst rho t := instantiate rho 0 t.
Definition InstConversion := forall rho n A B,
  ClosedEnv rho -> length rho = n -> S.Conv n A B ->
  S.Conv 0 (inst rho A) (inst rho B).
Lemma inst_conversion_proven : InstConversion.
Proof.
  intros rho n A B Hr Hlen HC. unfold inst.
  apply (instantiate_conv rho n A B HC 0); [simpl; lia|exact Hr].
Qed.

Definition canonical_head (t : S.Expr) : Prop :=
  match t with S.TypeAt _ | S.Pi _ _ | S.Lam _ _ => True | _ => False end.

Lemma elaborate_native_type_head t :
  NativeTypeHead (elaborate t) ->
  (exists k, t = S.TypeAt k) \/ (exists A B, t = S.Pi A B).
Proof.
  intros [[i E]|[d [B E]]]; apply (f_equal quote) in E;
    rewrite quote_elaborate in E.
  - destruct i as [tier fin]. cbn [literal_stage univ quote quote_head ord_tier ord_fin] in E.
    destruct tier; inversion E; eauto.
  - rewrite quote_prepend in E. destruct d as [d|A]; cbn [domain_cell args shape cell_stage cell_term quote_cell K.bind_opt] in E.
    + destruct d as [lim up ls]; destruct ls; cbn [upper lowers map K.bind_opt quote quote_head stage] in E; discriminate.
    + destruct (quote A), (quote B); simpl in E; inversion E; eauto.
Qed.

Lemma elaborate_native_lambda_head t d B :
  elaborate t = (domain_cell Lambda d |>> B) -> exists A M, t = S.Lam A M.
Proof.
  intro E. apply (f_equal quote) in E. rewrite quote_elaborate,quote_prepend in E.
  destruct d as [d|A]; cbn [domain_cell args shape cell_stage cell_term quote_cell K.bind_opt] in E.
  - destruct d as [lim up ls]; destruct ls; cbn [upper lowers map K.bind_opt quote quote_head stage] in E; discriminate.
  - destruct (quote A), (quote B); simpl in E; inversion E; eauto.
Qed.

Theorem surface_canonicity M T :
  S.HasType [] M T -> exists N, S.Steps 0 M N /\ canonical_head N.
Proof.
  intro HT.
  pose proof (elaborate_has_type _ _ _ HT) as H.
  change (HasType (emp_ctx d0 d0) (elaborate M) (elaborate T)) in H.
  destruct (native_canonicity _ _ _ _ H) as [N [HS [_ HV]]].
  destruct (elaborate_steps_reflect 0 M N (typed_scoped _ _ _ HT) HS) as [u [Hu ->]].
  exists u; split; [exact Hu|].
  destruct HV as [HTy|[d [B E]]].
  - destruct (elaborate_native_type_head _ HTy) as [[i ->]|[A [B ->]]]; exact I.
  - destruct (elaborate_native_lambda_head _ _ _ E) as [A [Q ->]]; exact I.
Qed.

Theorem surface_universe_canonicity M i :
  S.HasType [] M (S.TypeAt i) ->
  exists N, S.Steps 0 M N /\ ((exists k, N = S.TypeAt k) \/ (exists A B, N = S.Pi A B)).
Proof.
  intro HT. pose proof (elaborate_has_type _ _ _ HT) as H.
  change (HasType (emp_ctx d0 d0) (elaborate M) (univ (level i))) in H.
  destruct (native_universe_canonicity _ _ _ _ H) as [N [HS HV]].
  destruct (elaborate_steps_reflect 0 M N (typed_scoped _ _ _ HT) HS) as [u [Hu ->]].
  exists u; split; [exact Hu|exact (elaborate_native_type_head _ HV)].
Qed.

Theorem surface_function_canonicity M A B :
  S.HasType [] M (S.Pi A B) ->
  exists D N, S.Steps 0 M (S.Lam D N).
Proof.
  intro HT. pose proof (elaborate_has_type _ _ _ HT) as H.
  change (HasType (emp_ctx d0 d0) (elaborate M)
    (domain_cell Pi (TermDomain (elaborate A)) |>> elaborate B)) in H.
  destruct (native_function_canonicity _ _ _ _ _ H) as [d [N [_ HS]]].
  destruct (elaborate_steps_reflect 0 M _ (typed_scoped _ _ _ HT) HS) as [u [Hu E]].
  symmetry in E. destruct (elaborate_native_lambda_head _ _ _ E) as [D [P ->]].
  exists D,P; exact Hu.
Qed.

Theorem surface_type0_consistency M : ~ S.HasType [] M (S.TypeAt 0).
Proof.
  intro HT. pose proof (elaborate_has_type _ _ _ HT) as H.
  exact (native_type0_consistency d0 d0 (elaborate M) H).
Qed.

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
