(** * Verification bridge and a stage-polymorphic semantic regression. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeOrdinalTower NativeReducibility
  NativeReducibilityTower Canonicity CanonicityRegression AlgebraicRegression
  NativeUniverseCanonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Theorem native_step_closed_proven : NativeStepClosed.
Proof.
  intros f g Hf Hfg. unfold NativeClosed in *.
  eapply native_step_preserves_scoped; eauto.
Qed.
Theorem native_redty_at_good_proven rank A R :
  NativeRedTyAt rank A R -> NativeGood R.
Proof. exact (native_redty_at_good native_step_closed_proven rank A R). Qed.
Theorem native_semantic_canonicity rank A R M :
  NativeRedTyAt rank A R -> R M -> native_reaches NativeValue M.
Proof.
  intros H HM. exact (proj2 (proj1 (native_redty_at_good_proven _ _ _ H) M HM)).
Qed.
Theorem native_canonicity_from_semantic_fundamental
  (fund : NativeClosedFundamental) sf tf M T :
  HasType (emp_ctx sf tf) M T -> native_reaches NativeValue M.
Proof. exact (native_canonicity_from_fundamental native_step_closed_proven fund sf tf M T). Qed.

Lemma native_closed_stage_argument_exists sf tf d :
  Inhabited (emp_ctx sf tf) d -> exists p, stage_argument d p.
Proof.
  intros [_ H].
  destruct (H (fun _ => ord_zero) (fun _ => ord_zero) (empty_valid_val sf tf _ _)) as [v Hv].
  exists (stage (literal_stage v)),v; auto.
Qed.

Definition rank2 := Ord 0 2.
Definition rank3 := Ord 0 3.
Definition stage_result_candidate : NativePred := fun t => exists R, NativeRedTyAt rank2 t R.
Definition stage_function_candidate :=
  native_product Stage (stage_argument stage_dom) (fun _ => stage_result_candidate).

Lemma stage_result_interpreted :
  NativeRedTyAt rank3 (U 2) stage_result_candidate.
Proof. apply (native_redty_at_universe_intro rank3 rank2). apply ord_lt_lex; simpl; right; lia. Qed.

Lemma stage_beta_literal p i :
  p = stage (literal_stage i) ->
  sub Stage p 0 (univ stage_bvar0) = Some (univ (literal_stage i)).
Proof. intros ->; destruct i; unfold literal_stage, stage_bvar0; unfold sub,sub_at,sub_at_raw,checked,bind_opt; cbn [edit Algebraic.tape_para sub_leaf local_index selected_depth splice splice_coord lift_image lift_stage]; simpl; try rewrite Nat.add_0_r; reflexivity. Qed.

Theorem native_stage_function_interpreted :
  NativeRedTyAt rank3 (domain_cell Pi stage_domain |>> U 2) stage_function_candidate.
Proof.
  unfold stage_function_candidate, stage_domain.
  apply (proj2 (native_redty_unfold rank3 _ _)).
  apply nr_pi_stage.
  - reflexivity.
  - eapply native_closed_stage_argument_exists; exact stage_domain_inhabited.
  - intros p Hp. destruct Hp as [i [-> _]]. exists (U 2). reflexivity.
  - intros p Hp T E. destruct Hp as [i [-> _]].
    change (Some (U 2) = Some T) in E; inversion E; subst.
    apply (proj1 (native_redty_unfold rank3 _ _)); exact stage_result_interpreted.
Qed.

Theorem native_stage_function_member : stage_function_candidate stage_abstract.
Proof.
  unfold stage_abstract, stage_function_candidate.
  apply (native_product_lambda stage_domain (univ stage_bvar0)).
  - reflexivity.
  - intros p Hp; exact (stage_argument_closed _ _ Hp).
  - intros p Hp. apply (native_redty_at_good_proven _ _ _ stage_result_interpreted).
  - intros p [i [E [_ [Hlt _]]]].
    exists (univ (literal_stage i)); split; [now apply stage_beta_literal|].
    unfold stage_result_candidate.
    exists (fun t => exists Q, NativeRedTyAt i t Q).
    apply native_redty_at_universe_intro. exact Hlt.
Qed.

Theorem native_stage_application_member : stage_result_candidate stage_applied.
Proof.
  unfold stage_applied, stage_result_candidate.
  apply (native_product_apply Stage (stage_argument stage_dom) (fun _ => stage_result_candidate)).
  - exact native_stage_function_member.
  - exists ord_zero; split; [reflexivity|].
    unfold sat_decl, stage_dom, limiting, upper, lowers.
    split; [discriminate|split; [|constructor]].
    unfold ord_lt,ord_le,ord_add,eval_stage,ord_zero,level,ord_lim; simpl; right; lia.
Qed.

Lemma empty_stage_literal sf tf s :
  StageWf (emp_ctx sf tf) s -> exists i, s = literal_stage i.
Proof.
  destruct s as [[n|[x|i]] off]; intros [H E].
  - exists (Ord n off); reflexivity.
  - destruct E as [d [_ E]]; discriminate.
  - discriminate.
Qed.

(** The universe-head case of the native fundamental lemma, including
    cumulative conversion of the subject's type. *)
Theorem native_universe_fundamental sf tf s T :
  HasType (emp_ctx sf tf) (univ s) T ->
  exists rank R, NativeRedTyAt rank T R /\ R (univ s).
Proof.
  intro HT.
  destruct (universe_typing_rank raw_confluence _ _ _ HT s eq_refl) as [t [Hlt Hsteps]].
  destruct Hlt as [Hs [Ht HO]].
  destruct (empty_stage_literal _ _ _ Hs) as [i ->].
  destruct (empty_stage_literal _ _ _ Ht) as [j ->].
  specialize (HO (fun _ => ord_zero) (fun _ => ord_zero) (empty_valid_val sf tf _ _)).
  change (ord_lt i j) in HO.
  exists (ord_add j 1), (fun M => exists Q, NativeRedTyAt j M Q).
  split.
  - apply (proj2 (native_redty_unfold _ _ _)).
    eapply nr_expand with (B := univ (literal_stage j)).
    + exact (proj2 (NativeTypingScopeTransfer.native_empty_typing_scope _ _ _ _ HT)).
    + exact Hsteps.
    + apply (proj1 (native_redty_unfold _ _ _)).
      apply native_redty_at_universe_intro. unfold ord_lt,ord_le; right; auto.
  - exists (fun M => exists Q, NativeRedTyAt i M Q).
    exact (native_redty_at_universe_intro j i HO).
Qed.
