(** Closed constructor and binder laws for the semantic environment. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSemanticEnvDef NativeSemanticEnvironmentBase
  NativeStageInstantiation NativeInstantiationAlgebra NativeClosureCongruence
  NativeTypingScope NativeTypingScopeTransfer NativeCanonicityShapes NativeCanonicityProgress
  NativePiInversion NativeLocalInstantiation NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma native_check_scope C d q : Check C d q -> CheckScope C d q.
Proof.
  exact (proj1 (proj2 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped
    native_sub_stage_scoped native_sub_term_scoped)) C d q).
Qed.

Lemma sem_env_stage_scope C sv tv s :
  SemEnv C sv tv -> stage_scoped (cdepth C) s = true ->
  stage_scoped (depth4 0 (length sv) 0 0) s = true.
Proof.
  intros HE; destruct s as [[n|[x|i]] off]; cbn [stage_scoped ref_scoped base]; auto.
  - change (Nat.leb 1 (cdepth C (Free Stage)) = true -> false = true).
    rewrite (sem_env_depth C sv tv HE (Free Stage)); discriminate.
  - change (Nat.ltb i (cdepth C (Local Stage)) = true -> Nat.ltb i (length sv) = true).
    rewrite (sem_env_depth C sv tv HE (Local Stage)); auto.
Qed.

Lemma close_stage_args C sv tv ss :
  SemEnv C sv tv ->
  forallb (scoped Stage (cdepth C)) (map stage ss) = true ->
  map_opt (close_locals sv tv) (map stage ss) =
    Some (map (fun s => stage (literal_stage (sem_stage sv s))) ss).
Proof.
  intros HE; induction ss as [|s ss IH]; intro H; [reflexivity|].
  cbn [map forallb] in H. apply andb_true_iff in H as [Hs Hss].
  cbn [map map_opt bind_opt].
  change (stage_scoped (cdepth C) s = true) in Hs.
  pose proof (sem_env_stage_scope _ _ _ _ HE Hs) as Hs'.
  change (close_locals sv tv (stage s)) with (close_locals sv tv (stage_leaf Atom s)).
  rewrite (close_locals_stage_leaf sv tv Atom s Hs'), (IH Hss). reflexivity.
Qed.

Lemma close_domain_args C sv tv d r :
  SemEnv C sv tv -> DomainScope C d ->
  map_opt (close_locals sv tv) (args (domain_cell r d)) =
  option_map (fun e => args (domain_cell r e)) (close_domain sv tv d).
Proof.
  intros HE HD. destruct d as [[l u ls]|A].
  - unfold DomainScope in HD. cbn [domain_cell cell_stage args shape argument_sort] in HD.
    cbn [domain_cell cell_stage args close_domain sem_decl limiting upper lowers option_map].
    change (map_opt (close_locals sv tv) (map stage (u::ls)) =
      Some (map stage (map (fun s => literal_stage (sem_stage sv s)) (u::ls)))).
    rewrite map_map.
    eapply close_stage_args; eauto.
  - cbn [domain_cell cell_term args close_domain map_opt bind_opt].
    destruct (close_locals sv tv A); reflexivity.
Qed.

Lemma close_under_cell sv tv d r M :
  close_cell_body sv tv (domain_cell r d) M = close_under d sv tv M.
Proof. destruct d as [[l u ls]|A], r; reflexivity. Qed.

Lemma close_domain_shape sv tv d e r :
  close_domain sv tv d = Some e ->
  with_args (args (domain_cell r e)) (domain_cell r d) = domain_cell r e.
Proof.
  destruct d as [[l u ls]|A],e as [e|B]; simpl; intro H; try discriminate.
  - inversion H; reflexivity.
  - destruct (close_locals sv tv A); discriminate.
  - destruct (close_locals sv tv A); [|discriminate]; inversion H; reflexivity.
Qed.

Lemma native_law_binder_close C sv tv d e M m r :
  SemEnv C sv tv -> DomainScope C d ->
  close_domain sv tv d = Some e -> close_under d sv tv M = Some m ->
  close_locals sv tv (domain_cell r d |>> M) = Some (domain_cell r e |>> m).
Proof.
  intros HE HD Hdom HM. pose proof HE as [_ [_ [_ [HT _]]]].
  assert (HA : map_opt (close_locals sv tv) (args (domain_cell r d)) = Some (args (domain_cell r e))).
  { rewrite (close_domain_args _ _ _ _ _ HE HD), Hdom; reflexivity. }
  assert (HS : keep (shape_action (shape (domain_cell r d))) (Local Stage) = true)
    by (destruct d; reflexivity).
  assert (HK : keep (shape_action (shape (domain_cell r d))) (Local Term) = true)
    by (destruct d; reflexivity).
  pose proof (close_prepend_active sv tv (domain_cell r d) M (args (domain_cell r e)) m HT HS HK
    (domain_arity d r) HA) as H.
  rewrite close_under_cell in H. specialize (H HM).
  now rewrite (close_domain_shape _ _ _ _ _ Hdom) in H.
Qed.

Lemma native_law_binder_open C sv tv d M r t :
  SemEnv C sv tv -> DomainScope C d ->
  close_locals sv tv (domain_cell r d |>> M) = Some t ->
  exists e m, close_domain sv tv d = Some e /\ close_under d sv tv M = Some m /\
    t = domain_cell r e |>> m.
Proof.
  intros HE HD Hcl. pose proof HE as [_ [_ [_ [HT _]]]].
  assert (HS : keep (shape_action (shape (domain_cell r d))) (Local Stage) = true)
    by (destruct d; reflexivity).
  assert (HK : keep (shape_action (shape (domain_cell r d))) (Local Term) = true)
    by (destruct d; reflexivity).
  destruct (close_prepend_active_inv sv tv (domain_cell r d) M t HT HS HK Hcl) as [ys [m [HA [HM ->]]]].
  rewrite close_under_cell in HM. rewrite (close_domain_args _ _ _ _ _ HE HD) in HA.
  destruct (close_domain sv tv d) as [e|] eqn:E; [|discriminate].
  inversion HA; subst ys. exists e,m; split; [reflexivity|split; [exact HM|]].
  now rewrite (close_domain_shape _ _ _ _ _ E).
Qed.

Lemma semantic_images_stage sv : Forall (Image Stage) (stage_images sv).
Proof. apply Forall_impl with (P:=NativeClosed Stage); [intros; now apply closed_image|apply stage_images_closed]. Qed.
Lemma semantic_images_term tv : closed_terms tv -> Forall (Image Term) tv.
Proof. intros H; eapply Forall_impl; [|exact H]; intros x Hx; exact (closed_image Term x Hx). Qed.

Lemma close_under_at d sv tv M :
  close_under d sv tv M = close_at sv tv (bump Stage (domain_axis d)) (bump Term (domain_axis d)) M.
Proof. destruct d; reflexivity. Qed.
Lemma close_at_zero sv tv M : close_at sv tv 0 0 M = close_locals sv tv M.
Proof. reflexivity. Qed.

Lemma native_law_under_total C sv tv d M T :
  SemEnv C sv tv -> HasType (push_local d C) M T -> exists m, close_under d sv tv M = Some m.
Proof.
  intros HE HT. pose proof HE as [_ [_ [_ [Htv _]]]].
  pose proof (proj1 (native_typing_raw_wf _ _ _ HT)) as Hraw.
  rewrite close_under_at; unfold close_at.
  destruct (instantiate_local_total Stage (stage_images sv) (bump Stage (domain_axis d)) M
    (stage_images_closed sv) (raw_wf_structural _ Hraw)) as [v [E Hv]].
  rewrite E; cbn [bind_opt].
  destruct (instantiate_local_total Term tv (bump Term (domain_axis d)) v
    Htv Hv) as [m [F _]]. eauto.
Qed.

Lemma native_law_extend_term_close C sv tv A p M T m :
  SemEnv C sv tv -> NativeClosed Term p -> HasType (push_local (TermDomain A) C) M T ->
  close_under (TermDomain A) sv tv M = Some m ->
  close_locals sv (p::tv) M = sub Term p 0 m.
Proof.
  intros HE Hp HT Hm. pose proof HE as [_ [_ [_ [Htv _]]]].
  rewrite close_extend_term by (auto; apply raw_wf_structural; exact (proj1 (native_typing_raw_wf _ _ _ HT))).
  change (close_at sv tv 0 1 M = Some m) in Hm. now rewrite Hm.
Qed.
Lemma native_law_extend_stage_close C sv tv d v M T m :
  SemEnv C sv tv -> HasType (push_local (StageDomain d) C) M T ->
  close_under (StageDomain d) sv tv M = Some m ->
  close_locals (v::sv) tv M = sub Stage (stage (literal_stage v)) 0 m.
Proof.
  intros HE HT Hm. pose proof HE as [_ [_ [_ [Htv _]]]].
  rewrite close_extend_stage by (auto; apply raw_wf_structural; exact (proj1 (native_typing_raw_wf _ _ _ HT))).
  change (close_at sv tv 1 0 M = Some m) in Hm. now rewrite Hm.
Qed.

Lemma native_law_apply_close C sv tv a P F p f :
  SemEnv C sv tv -> close_locals sv tv P = Some p -> close_locals sv tv F = Some f ->
  close_locals sv tv (cell_apply a P |>> F) = Some (cell_apply a p |>> f).
Proof. intros [_ [_ [_ [Htv _]]]] HP HF; now apply close_apply_congruence. Qed.

Lemma native_law_sub_close C sv tv d P F B B' p b :
  SemEnv C sv tv -> Check C d (inr P) -> HasType C F (domain_cell Pi d |>> B) ->
  sub (domain_axis d) P 0 B = Some B' ->
  close_locals sv tv P = Some p -> close_under d sv tv B = Some b ->
  close_locals sv tv B' = sub (domain_axis d) p 0 b.
Proof.
  intros HE HC HT HS HP HB. pose proof HE as [_ [_ [_ [Htv _]]]].
  pose proof (proj2 (native_typing_raw_wf _ _ _ HT)) as Hraw.
  apply raw_pi_parts in Hraw as [HBraw _].
  assert (HPimg : Image (domain_axis d) P).
  { pose proof (native_check_scope _ _ _ HC) as [_ [_ Hsc]].
    destruct d.
    - destruct P as [cs hd]; destruct cs; [|discriminate]; destruct hd as [[] s|x]; try discriminate; exists s; reflexivity.
    - apply (scoped_structural _ Term (cdepth C)); exact Hsc. }
  pose proof (close_at_beta_comm sv tv (domain_axis d) P B Htv HPimg (raw_wf_structural _ HBraw)) as E.
  rewrite HS, close_at_zero, HP in E.
  rewrite close_under_at in HB. now rewrite HB in E.
Qed.

Lemma native_law_seal_close C sv tv mode E e T :
  SemEnv C sv tv -> HasType (project_ctx (Seal mode) C) E T ->
  close_locals (project_sv mode sv) (project_tv mode tv) E = Some e ->
  close_locals sv tv (cell_seal mode |>> E) = Some (cell_seal mode |>> e).
Proof.
  intros HE HT Hclose. pose proof HE as [_ [_ [_ [Htv _]]]].
  pose proof (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HT))) as HrawE.
  pose proof (seal_mask_proper mode) as Hterm.
  change (keep (shape_action (Seal mode)) (Local Term) = false) in Hterm.
  rewrite project_tv_nil in Hclose. unfold project_sv in Hclose.
  destruct (keep (shape_action (Seal mode)) (Local Stage)) eqn:Hstage.
  - unfold close_locals in Hclose.
    destruct (instantiate_local Stage 0 (stage_images sv) E) as [E'|] eqn:F; [|discriminate].
    inversion Hclose; subst E'.
    assert (He : structuralb e = true).
    { destruct (instantiate_local_total Stage (stage_images sv) 0 E (stage_images_closed sv) HrawE) as [N [G HN]].
      rewrite F in G; inversion G; subst; exact HN. }
    unfold close_locals. rewrite (instantiate_seal_keep Stage (stage_images sv) 0 mode E e (stage_images_closed sv) Hstage F).
    cbn [bind_opt]. now apply instantiate_seal_drop.
  - change (Some E = Some e) in Hclose; inversion Hclose; subst e.
    unfold close_locals. rewrite (instantiate_seal_drop Stage (stage_images sv) 0 mode E (stage_images_closed sv) Hstage HrawE).
    cbn [bind_opt]. now apply instantiate_seal_drop.
Qed.

Theorem native_closure_laws_proven : NativeClosureLaws.
Proof.
  constructor.
  - exact native_law_univ.
  - exact native_law_atom.
  - exact native_law_under_total.
  - exact native_law_binder_close.
  - exact native_law_binder_open.
  - exact native_law_extend_term_close.
  - exact native_law_extend_stage_close.
  - exact native_law_apply_close.
  - exact native_law_sub_close.
  - exact native_law_seal_close.
  - exact native_law_seal_type_close.
  - exact native_law_typed_closed.
  - exact native_law_type_closed.
Qed.
