(** * Canonicity for the native calculus, including both binder axes and seals.

    The two explicit law records of the semantic fundamental proof are
    discharged here by checked theorems about the actual kernel operations.
    The result is weak-head reachability, not strong normalization of the
    reflexive parallel relation. *)
From Stdlib Require Import List.
From VTape Require Import AlgebraicKernel NativeReducibility NativeCoherence NativeCanonicity NativeSemanticEnvDef NativeFundamental NativeSNFull NativeDirectSubjectReduction NativeCanonicityShapes NativeTypingScope NativeUniverseCanonicity Canonicity.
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

(** One reachability proof from strong normalization and checked subject reduction,
    with the exact final typing and head classification retained. *)
Theorem native_typed_canonical_reduct sf tf M T :
  HasType (emp_ctx sf tf) M T ->
  exists N, Steps M N /\ HasType (emp_ctx sf tf) N T /\
    HeadNormal N /\ NativeCanonicalHead N T.
Proof.
  intro HT.
  destruct (native_head_eval_terminates _ _ _ HT) as [fuel [N HN]].
  destruct (native_head_eval_sound fuel M N (proj1 (native_typing_raw_wf _ _ _ HT)) HN)
    as [HS [_ Hhead]].
  assert (HTN : HasType (emp_ctx sf tf) N T).
  { eapply native_steps_sr_from_substitution; [exact native_typed_substitution_proven|exact HT|exact HS]. }
  exists N; split; [exact HS|split; [exact HTN|split; [exact Hhead|]]].
  exact (native_closed_head_forms _ _ _ _ HTN Hhead).
Qed.

Lemma closed_universe_literal_native s :
  NativeClosed Term (univ s) -> exists i, s = literal_stage i.
Proof.
  destruct s as [[n|[x|i]] k]; intro H; try discriminate.
  exists (Ord n k); reflexivity.
Qed.

Theorem native_canonicity sf tf M T :
  HasType (emp_ctx sf tf) M T ->
  exists N, Steps M N /\ HeadNormal N /\ NativeValue N.
Proof.
  intro HT.
  destruct (native_typed_canonical_reduct _ _ _ _ HT) as [N [HS [HTN [HN HC]]]].
  exists N; split; [exact HS|split; [exact HN|]].
  destruct HC as [[s [-> _]]|[[d [B [-> _]]]|[d [B [-> _]]]]].
  - left; left.
    destruct (closed_universe_literal_native s (proj1 (native_empty_typing_scope _ _ _ _ HTN))) as [i ->].
    exists i; reflexivity.
  - left; right; eauto.
  - right; eauto.
Qed.

Theorem native_universe_canonicity sf tf M s :
  HasType (emp_ctx sf tf) M (univ s) ->
  exists N, Steps M N /\ NativeTypeHead N.
Proof.
  intro HT.
  destruct (native_typed_canonical_reduct _ _ _ _ HT) as [N [HS [HTN [HN _]]]].
  exists N; split; [exact HS|].
  destruct (native_closed_universe_forms _ _ _ _ HTN HN) as [[r ->]|[d [B ->]]].
  - left. destruct (closed_universe_literal_native r (proj1 (native_empty_typing_scope _ _ _ _ HTN))) as [i ->].
    exists i; reflexivity.
  - right; eauto.
Qed.

Theorem native_function_canonicity sf tf M d B :
  HasType (emp_ctx sf tf) M (domain_cell Pi d |>> B) ->
  exists e N, domain_axis e = domain_axis d /\ Steps M (domain_cell Lambda e |>> N).
Proof.
  intro HT.
  destruct (native_typed_canonical_reduct _ _ _ _ HT) as [N [HS [HTN [HN _]]]].
  destruct (native_closed_function_forms _ _ _ _ _ HTN HN) as [e [P [-> E]]].
  exists e,P; auto.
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
  assert (HTN : HasType (emp_ctx sf tf) (univ (literal_stage j)) (univ (literal_stage i))).
  { eapply native_steps_sr_from_substitution; [exact native_typed_substitution_proven|exact HT|exact HS]. }
  pose proof (native_closed_universe_rank _ _ _ _ HTN) as [_ [_ Hlt]].
  specialize (Hlt (fun _ => ord_zero) (fun _ => ord_zero)
    (empty_valid_val sf tf _ _)).
  destruct i,j; exact Hlt.
Qed.

(** The previous conditional corollaries remain true as special cases of
    the unconditional normalization/subject-reduction argument. *)
Theorem native_universe_value_from_fundamental
  (fund : NativeClosedFundamental) sf tf M s :
  HasType (emp_ctx sf tf) M (univ s) ->
  exists N, Steps M N /\ NativeTypeHead N.
Proof. exact (native_universe_canonicity sf tf M s). Qed.

Theorem native_function_value_from_fundamental
  (fund : NativeClosedFundamental) sf tf M d B :
  HasType (emp_ctx sf tf) M (domain_cell Pi d |>> B) ->
  exists e N, domain_axis e = domain_axis d /\ Steps M (domain_cell Lambda e |>> N).
Proof. exact (native_function_canonicity sf tf M d B). Qed.

(** * Constructive consistency of the native calculus.
    The empty type is expressible using just its existing Π and universe
    constructors; no primitive False or eliminator is added. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeFundamental NativeReducibility NativeLocalInstantiation NativeSemanticEnvDef NativeStageValuation NativePiInversion NativeCoherence.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition universe_type (i : ord_w2) := univ (literal_stage i).
Definition bottom_at (i : ord_w2) :=
  domain_cell Pi (TermDomain (universe_type i)) |>> var (BVar 0).

Lemma literal_stage_wf C i : StageWf C (literal_stage i).
Proof. split; [reflexivity|exact I]. Qed.

Lemma literal_stage_lt C i j : ord_lt i j -> StageLt C (literal_stage i) (literal_stage j).
Proof.
  intro H; split; [apply literal_stage_wf|split; [apply literal_stage_wf|]].
  intros F B _. destruct i,j; exact H.
Qed.
Lemma literal_stage_le C i j : ord_le i j -> StageLe C (literal_stage i) (literal_stage j).
Proof.
  intro H; split; [apply literal_stage_wf|split; [apply literal_stage_wf|]].
  intros F B _. destruct i,j; exact H.
Qed.

Lemma universe_type_typed C i j :
  WfCtx C -> ord_lt i j -> HasType C (universe_type i) (universe_type j).
Proof.
  intros HW Hlt; apply h_head; [exact HW|].
  exists (literal_stage j); split; [now apply literal_stage_lt|reflexivity].
Qed.

Lemma ord_le_refl_native i : ord_le i i.
Proof. unfold ord_le; right; auto. Qed.

Lemma literal_universe_raw i : raw_wf (universe_type i).
Proof. exists 0,0; reflexivity. Qed.

Lemma universe_cumul C i j : ord_le i j -> Cumul C (universe_type i) (universe_type j).
Proof.
  intro H. right. exists (literal_stage i),(literal_stage j).
  split; [apply (conv_refl_native _ (literal_universe_raw i))|].
  split; [now apply literal_stage_le|apply (conv_refl_native _ (literal_universe_raw j))].
Qed.

Lemma context_variable0 C A s :
  HasType C A (univ s) ->
  HasType (push_local (TermDomain A) C) (var (BVar 0)) (lift Term 1 0 A).
Proof.
  intro H. apply h_head.
  - eapply ctx_local; [eapply typing_context_wf; exact H|exact (check_tm C A (inl s) H)].
  - reflexivity.
Qed.

Theorem bottom_at_wellformed C i : WfCtx C ->
  HasType C (bottom_at i) (universe_type (ord_add i 1)).
Proof.
  intro HW. set (j := ord_add i 1).
  assert (HI : HasType C (universe_type i) (universe_type j)).
  { apply universe_type_typed; [exact HW|apply ord_lt_succ_native]. }
  assert (HD : Check C (TermDomain (universe_type i)) (inl (literal_stage j))) by exact (check_tm C (universe_type i) (inl (literal_stage j)) HI).
  assert (HW' : WfCtx (push_local (TermDomain (universe_type i)) C)) by (eapply ctx_local; eauto).
  assert (HV : HasType (push_local (TermDomain (universe_type i)) C) (var (BVar 0)) (universe_type i)).
  { change (HasType (push_local (TermDomain (universe_type i)) C) (var (BVar 0)) (lift Term 1 0 (universe_type i))).
    eapply context_variable0; exact HI. }
  unfold bottom_at. apply (h_pi C (TermDomain (universe_type i)) (var (BVar 0)) (literal_stage j) (literal_stage j)).
  - exact HD.
  - apply literal_stage_le, ord_le_refl_native.
  - change (HasType (push_local (TermDomain (universe_type i)) C) (var (BVar 0)) (universe_type j)).
    eapply ty_cumul; [exact HV|apply universe_cumul, ord_lt_implies_le_native, ord_lt_succ_native|].
    apply (universe_type_typed _ j (ord_add j 1)); [exact HW'|apply ord_lt_succ_native].
Qed.

(** Stage-valuations and reducibility candidates witness soundness for every
    semantic environment, not merely syntactically empty contexts. *)
Theorem semantic_context_type0_empty C sv tv M :
  SemEnv C sv tv -> ~ HasType C M (universe_type ord_zero).
Proof.
  intros HE HT.
  destruct (native_fundamental native_env_laws_proven native_closure_laws_proven _ _ _ HT sv tv HE)
    as [m [t [rank [R [Hm [Ht [HR Hmem]]]]]]].
  pose proof (native_law_univ sv tv (literal_stage ord_zero)
    (sem_env_closed _ _ _ HE) eq_refl) as E.
  change (close_locals sv tv (universe_type ord_zero) = Some (universe_type ord_zero)) in E.
  rewrite E in Ht; inversion Ht; subst t.
  exact (native_semantic_type0_empty _ _ _ HR Hmem).
Qed.

Theorem semantic_context_bottom_empty C sv tv M i :
  WfCtx C -> SemEnv C sv tv -> ord_lt ord_zero i -> ~ HasType C M (bottom_at i).
Proof.
  intros HW HE Hlt HT.
  assert (H0 : HasType C (universe_type ord_zero) (universe_type i))
    by (now apply universe_type_typed).
  assert (Hbad : HasType C
      (cell_apply Term (universe_type ord_zero) |>> M) (universe_type ord_zero)).
  { apply (h_elim C (TermDomain (universe_type i)) (universe_type ord_zero) M (var (BVar 0)) (universe_type ord_zero)).
    - exact HT.
    - exact (check_tm C (universe_type i) (inr (universe_type ord_zero)) H0).
    - reflexivity. }
  exact (semantic_context_type0_empty C sv tv _ HE Hbad).
Qed.

Theorem native_bottom_consistency sf tf M i :
  ord_lt ord_zero i -> ~ HasType (emp_ctx sf tf) M (bottom_at i).
Proof.
  intro H. eapply semantic_context_bottom_empty; [constructor|apply native_env_empty|exact H].
Qed.

Definition native_false := bottom_at (Ord 0 1).
Theorem native_false_is_type sf tf :
  HasType (emp_ctx sf tf) native_false (universe_type (Ord 0 2)).
Proof. exact (bottom_at_wellformed _ (Ord 0 1) (ctx_emp sf tf)). Qed.
Theorem native_false_uninhabited sf tf M :
  ~ HasType (emp_ctx sf tf) M native_false.
Proof. apply native_bottom_consistency; apply ord_lt_lex; simpl; right; lia. Qed.

Theorem native_consistent sf tf :
  exists A s, HasType (emp_ctx sf tf) A (univ s) /\
    forall M, ~ HasType (emp_ctx sf tf) M A.
Proof.
  exists native_false,(literal_stage (Ord 0 2)).
  split; [apply native_false_is_type|apply native_false_uninhabited].
Qed.

(** Even without endpoint typing inversion for eta, every derivable typed
    equality has an inhabitant of its comparison type. *)
Theorem defeq_inhabited C M N A : DefEq C M N A ->
  exists P, HasType C P A.
Proof.
  induction 1; eauto.
  - destruct IHDefEq as [P' HP']; exists P'; eapply ty_cumul; eauto.
Qed.

Theorem native_no_false_equality sf tf M N :
  ~ DefEq (emp_ctx sf tf) M N native_false.
Proof. intro H; destruct (defeq_inhabited _ _ _ _ H) as [P HP]; exact (native_false_uninhabited sf tf P HP). Qed.

(** Every well-formed context of local stage declarations alone has an
    actual semantic environment, even with arbitrary interval constraints. *)
Theorem native_stage_only_environment C :
  WfCtx C -> NoFree C -> depth_term C = 0 -> exists sv, SemEnv C sv [].
Proof.
  intro H. induction H using wfctx_ind with
    (P0 := fun _ _ _ _ => True) (P1 := fun _ _ _ _ => True);
    try exact I; intros HF Hdepth.
  - exists []; apply native_env_empty.
  - destruct d; destruct HF as [HF1 HF2];
      cbn [pad_ctx push_free pad_layer append_free stages terms free_decls] in *; discriminate.
  - destruct d as [d|A].
    + assert (HF' : NoFree C) by exact HF.
      assert (Hd' : depth_term C = 0).
      { change (length (map (lift Stage 1 0) (local_decls (terms C))) = 0) in Hdepth.
        rewrite length_map in Hdepth; exact Hdepth. }
      destruct (IHWfCtx HF' Hd') as [sv HE].
      destruct (stage_close_inhabited C sv d (sem_env_val _ _ _ HE) (checked_stage_inhabited C d s c))
        as [v Hv].
      exists (v::sv). eapply env_push_stage_proven; [exact HE|exact c|].
      exists v; split; [reflexivity|exact Hv].
    + change (S (depth_term C) = 0) in Hdepth; discriminate.
Qed.

Theorem native_stage_only_type0_empty C M :
  WfCtx C -> NoFree C -> depth_term C = 0 ->
  ~ HasType C M (universe_type ord_zero).
Proof.
  intros HW HF Hdepth.
  destruct (native_stage_only_environment C HW HF Hdepth) as [sv HE].
  exact (semantic_context_type0_empty C sv [] M HE).
Qed.
Theorem native_stage_only_false_empty C M :
  WfCtx C -> NoFree C -> depth_term C = 0 -> ~ HasType C M native_false.
Proof.
  intros HW HF Hdepth.
  destruct (native_stage_only_environment C HW HF Hdepth) as [sv HE].
  apply (semantic_context_bottom_empty C sv [] M (Ord 0 1) HW HE).
  apply ord_lt_lex; simpl; right; lia.
Qed.
