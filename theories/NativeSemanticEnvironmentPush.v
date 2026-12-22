(** Semantic environments extend along both local declaration axes. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeSemanticEnvDef NativeInstantiationAlgebra NativeLocalInstantiation
  NativeTypingScope NativeTypingScopeTransfer NativeCanonicityShapes
  NativeStageValuation NativeReducibility NativeReducibilityTower NativeReducibilityTransfer.
Import ListNotations Algebraic.

Lemma wfctx_context_scope_native C : WfCtx C -> ContextScope C.
Proof.
  exact (proj1 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped
    native_sub_stage_scoped native_sub_term_scoped) C).
Qed.
Lemma lookup_local_structural_native C i A : WfCtx C ->
  lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
  structuralb A = true.
Proof.
  intros HC HL. apply wfctx_context_scope_native in HC as [_ Hloc].
  pose proof (lookup_local_scoped native_lift_term_scoped _ _ _ _ _ _ Hloc HL) as Hsc.
  eapply scoped_structural; exact Hsc.
Qed.
Lemma checked_term_domain_type C A s : Check C (TermDomain A) (inl s) ->
  HasType C A (univ s).
Proof. intro H; inversion H; subst; assumption. Qed.
Lemma checked_stage_context C d s : Check C (StageDomain d) (inl s) -> WfCtx C.
Proof. intro H; inversion H; subst; assumption. Qed.

Theorem env_push_term_proven C sv tv A a p rank R s :
  SemEnv C sv tv -> Check C (TermDomain A) (inl s) ->
  close_locals sv tv A = Some a -> NativeRedTyAt rank a R -> R p ->
  SemEnv (push_local (TermDomain A) C) sv (p::tv).
Proof.
  intros [[Hfs Hft] [Hsv [Htv [Hclosed [Hval Hrel]]]]] HC HA HR Hp.
  pose proof (checked_term_domain_type _ _ _ HC) as HT.
  pose proof (typing_context_wf _ _ _ HT) as HW.
  pose proof (proj1 (native_typing_raw_wf _ _ _ HT)) as HAs.
  unfold SemEnv. split.
  { split; exact Hfs || exact Hft. }
  split; [exact Hsv|]. split.
  { change (S (length tv) = S (depth_term C)); congruence. }
  split.
  { constructor; [|exact Hclosed].
    exact (proj1 (proj1 (native_redty_at_good_proven _ _ _ HR) p Hp)). }
  split; [exact Hval|].
  intros [|i] q B Eq EB.
  - simpl in Eq; inversion Eq; subst q.
    change (Some (lift Term 1 0 A) = Some B) in EB. inversion EB; subst B.
    exists a,rank,R. rewrite close_lift_term_cons by (now apply raw_wf_structural). exact (conj HA (conj HR Hp)).
  - change (nth_error tv i = Some q) in Eq.
    change (option_map (lift Term 1 0) (lookup_local (lift Term 1 0) (local_decls (terms C)) i) = Some B) in EB.
    destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [T|] eqn:E; try discriminate.
    inversion EB; subst B.
    destruct (Hrel i q T Eq E) as [t [r [Q [HT' [HQ Hq]]]]].
    exists t,r,Q. rewrite close_lift_term_cons by (eapply lookup_local_structural_native; eauto). auto.
Qed.

Lemma eval_literal_native F B v : eval_stage F B (literal_stage v) = v.
Proof. destruct v; reflexivity. Qed.

Lemma sat_sem_decl sv d v :
  sat_decl (fun _ => ord_zero) (fun _ => ord_zero) v (sem_decl sv d) <->
  sat_decl (fun _ => ord_zero) (local_values sv) v d.
Proof.
  unfold sat_decl,sem_decl; cbn [limiting upper lowers].
  rewrite eval_literal_native,Forall_map.
  assert (E : forall s, eval_stage (fun _=>ord_zero) (fun _=>ord_zero) (literal_stage (sem_stage sv s)) =
    eval_stage (fun _=>ord_zero) (local_values sv) s) by (intro s; rewrite eval_literal_native; reflexivity).
  rewrite !Forall_forall. split; intros [H1 [H2 H3]]; split; [exact H1| |exact H1|];
  split; [exact H2| |exact H2|].
  - intros x Hx. specialize (H3 x Hx). rewrite E in H3. exact H3.
  - intros x Hx. rewrite E. exact (H3 x Hx).
Qed.

Lemma stage_argument_sem_sat sv d v :
  stage_argument (sem_decl sv d) (stage (literal_stage v)) ->
  sat_decl (fun _=>ord_zero) (local_values sv) v d.
Proof.
  intros [w [E H]]. destruct v,w; inversion E; subst.
  apply sat_sem_decl; exact H.
Qed.

From VTape Require Import Internal.ReductionTransport Internal.TapeEncoding Internal.EncodingEquivalence.
From VTape Require Internal.TapeScope.
Import Encoding.

Lemma native_lift_term_stage_commute M :
  lift Term 1 0 (lift Stage 1 0 M) = lift Stage 1 0 (lift Term 1 0 M).
Proof.
  assert (E : erase (lift Term 1 0 (lift Stage 1 0 M)) = erase (lift Stage 1 0 (lift Term 1 0 M))).
  { rewrite !native_lift_erase. apply TapeScope.lift_comm_axes. discriminate. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.

Lemma lookup_local_stage_lift L i :
  lookup_local (lift Term 1 0) (map (lift Stage 1 0) L) i =
  option_map (lift Stage 1 0) (lookup_local (lift Term 1 0) L i).
Proof.
  revert i; induction L as [|A L IH]; intros [|i]; simpl; auto.
  - now rewrite native_lift_term_stage_commute.
  - rewrite IH. destruct (lookup_local (lift Term 1 0) L i); simpl; auto.
    now rewrite native_lift_term_stage_commute.
Qed.

Theorem env_push_stage_proven C sv tv d s v :
  SemEnv C sv tv -> Check C (StageDomain d) (inl s) ->
  stage_argument (sem_decl sv d) (stage (literal_stage v)) ->
  SemEnv (push_local (StageDomain d) C) (v::sv) tv.
Proof.
  intros [[Hfs Hft] [Hsv [Htv [Hclosed [Hval Hrel]]]]] HC Harg.
  pose proof (checked_stage_context _ _ _ HC) as HW.
  unfold SemEnv. split.
  { split; exact Hfs || exact Hft. }
  split.
  { change (S (length sv) = S (depth_stage C)); congruence. }
  split.
  { change (length tv = length (map (lift Stage 1 0) (local_decls (terms C)))).
    rewrite length_map; exact Htv. }
  split; [exact Hclosed|]. split.
  { change (ValidStageVal (push_local (StageDomain d) C) (fun _=>ord_zero)
      (extend_local_val v (local_values sv))).
    apply valid_stage_local_extend; [exact Hval|exact (stage_argument_sem_sat _ _ _ Harg)]. }
  intros i p A Ep EA.
  change (lookup_local (lift Term 1 0) (map (lift Stage 1 0) (local_decls (terms C))) i = Some A) in EA.
  rewrite lookup_local_stage_lift in EA.
  destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [B|] eqn:E; try discriminate.
  inversion EA; subst A.
  destruct (Hrel _ _ _ Ep E) as [b [r [Q [Hb [HQ Hp]]]]].
  exists b,r,Q. rewrite close_lift_stage_cons by (exact (lookup_local_structural_native C i B HW E)).
  exact (conj Hb (conj HQ Hp)).
Qed.
