(** * Open semantic environments for genuine strong normalization. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeStrongNormalization NativeOpenClosure NativeSNSubstitution NativeSemanticEnvDef NativeLocalInstantiation NativeTypingScope NativeCanonicityShapes NativeCanonicity NativePiInversion NativeStageValuation NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition SNInterp := ord_w2 -> tm -> SNPred -> Prop.

Definition FreeTermEnv (I:SNInterp) C sv tv :=
  free_decls (stages C)=[] /\ length sv = depth_stage C /\ length tv = depth_term C /\ Forall OpenTerm tv /\
  ValidStageVal C (fun _=>ord_zero) (local_values sv) /\
  (forall i p A, nth_error tv i=Some p ->
    lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
    exists A' rank R, close_locals sv tv A=Some A' /\ I rank A' R /\ R p) /\
  (forall x A, lookup_free (free_decls (terms C)) x = Some A ->
    exists rank R, I rank A R).

Section FreeEnvironment.
Variable I : SNInterp.
Lemma free_env_empty sf tf : FreeTermEnv I (emp_ctx sf tf) [] [].
Proof.
 split; [reflexivity|].
 split; [reflexivity|]. split; [reflexivity|].
 split; [constructor|]. split.
 - split; intros i d H E; discriminate.
 - split; [intros i p A H E; destruct i; discriminate|intros x A E; discriminate].
Qed.

Lemma free_env_project C sv tv mode :
 WfCtx C -> FreeTermEnv I C sv tv ->
 FreeTermEnv I (project_ctx (Seal mode) C) (project_sv mode sv) (project_tv mode tv).
Proof.
 intros Hwf [Hfs [Hls [Hlt [Hclosed [HV [Hsem Hfree]]]]]].
 rewrite project_tv_nil, project_sv_eq.
 split.
 - destruct mode as [[s t]|]; try destruct s,t;
   cbn [project_ctx project_layer free_decls stages terms]; auto.
 - split.
   + destruct mode as [[s t]|]; [destruct s,t|]; try exact Hls; reflexivity.
   + split.
     * destruct mode as [[s t]|]; [destruct s,t|]; reflexivity.
     * split; [constructor|]. split.
       -- apply stage_close_project; exact HV.
       -- split.
          ++ intros i p A H E; destruct i; discriminate.
          ++ intros x A E. destruct mode as [[s t]|]; try destruct s,t;
             cbn [project_ctx project_layer free_decls terms seal_mask] in E; try discriminate; eauto.
Qed.

Lemma free_env_lookup C sv tv i A :
 WfCtx C -> FreeTermEnv I C sv tv ->
 lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
 exists p A' rank R, close_locals sv tv (var (BVar i)) = Some p /\
 close_locals sv tv A = Some A' /\ I rank A' R /\ R p.
Proof.
 intros Hwf [Hfs [Hls [Hlt [Hclosed [Hv [Hsem Hfree]]]]]] Hlookup.
 pose proof (lookup_local_bound _ _ _ _ Hlookup) as Hi.
 change (i < depth_term C) in Hi. rewrite <- Hlt in Hi.
 destruct (nth_error tv i) as [p|] eqn:Enth.
 - destruct (Hsem i p A Enth Hlookup) as [A' [rank [R [HA' [Hred Hp]]]]].
   exists p,A',rank,R; repeat split; auto. apply close_locals_var_local; auto using open_terms_local_images.
 - apply nth_error_None in Enth; lia.
Qed.

Lemma free_env_depth C sv tv : FreeTermEnv I C sv tv ->
 forall a, cdepth C a = depth4 0 (length sv) (ft C) (length tv) a.
Proof.
 intros [Hfs [Hls [Hlt _]]] [[]|[]]; unfold cdepth,depth4,fs,ft;
 rewrite ?Hfs,?Hls,?Hlt; reflexivity.
Qed.

Lemma free_env_close_scoped C sv tv M m :
  FreeTermEnv I C sv tv -> scoped Term (cdepth C) M=true ->
  close_locals sv tv M=Some m -> OpenTerm m.
Proof.
  intros HE HM E. pose proof HE as [_ [_ [_ [HT _]]]].
  assert (H : scoped Term (depth4 0 (length sv) 1 (length tv)) M=true).
  { eapply scoped_mono_native; [|exact HM]; intro a; rewrite (free_env_depth C sv tv HE a); destruct a as [[]|[]]; simpl; try lia; apply flag_bound. }
  destruct (open_close_at_scoped sv tv 0 0 M HT H) as [m' [Em Hm]].
  change (close_locals sv tv M=Some m') in Em. rewrite E in Em; inversion Em; subst; exact Hm.
Qed.

Lemma free_law_typed C sv tv M T m :
 FreeTermEnv I C sv tv -> HasType C M T -> close_locals sv tv M = Some m -> OpenTerm m.
Proof. intros HE HT Hclose. apply native_typing_scope in HT as [_ [Hscope _]]. eapply free_env_close_scoped; eauto. Qed.
Lemma free_law_type C sv tv M T t :
 FreeTermEnv I C sv tv -> HasType C M T -> close_locals sv tv T = Some t -> OpenTerm t.
Proof. intros HE HT Hclose. apply native_typing_scope in HT as [_ [_ Hscope]]. eapply free_env_close_scoped; eauto. Qed.

Lemma free_law_univ sv tv s :
 Forall OpenTerm tv ->
 stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
 close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s))).
Proof.
 intros _ Hscope.
 change (close_locals sv tv (stage_leaf Universe s) = Some (stage_leaf Universe (close_stage sv s))).
 apply close_locals_stage_leaf.
 rewrite <- (stage_scope_term_depth_irrel _ _ _ _ (length tv) 0). exact Hscope.
Qed.
Lemma free_law_atom sv tv s :
 Forall OpenTerm tv ->
 stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
 close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s))).
Proof.
 intros _ Hscope.
 change (close_locals sv tv (stage_leaf Atom s) = Some (stage_leaf Atom (close_stage sv s))).
 apply close_locals_stage_leaf.
 rewrite <- (stage_scope_term_depth_irrel _ _ _ _ (length tv) 0). exact Hscope.
Qed.

Lemma free_env_project_depth C sv tv mode :
  FreeTermEnv I C sv tv ->
  forall a, cdepth (project_ctx (Seal mode) C) a <=
  depth4 0 (length (project_sv mode sv)) 1 0 a.
Proof.
  intros [Hfs [Hls [Hlt _]]] a.
  destruct mode as [[s t]|]; try destruct s,t; destruct a as [[]|[]];
  unfold cdepth,fs,ft,depth_stage,depth_term,project_sv;
  cbn [project_ctx project_layer stages terms free_decls local_decls keep shape_action seal_mask depth4 flag];
  rewrite ?Hfs,?Hls; try lia; try apply flag_bound.
  all: cbn [flag length depth_stage]; reflexivity.
Qed.

Lemma free_close_no_local_term sv tv M :
  scoped Term (depth4 0 (length sv) 1 0) M = true ->
  close_locals sv tv M=close_locals sv [] M.
Proof.
  intro H.
  destruct (instantiate_stage_scoped_at sv 0 M 0 1 0 H) as [m [E HM]].
  unfold close_locals; rewrite E. cbn [bind_opt].
  rewrite (instantiate_absent_scope Term Term tv 0 m 0 0 1 0 HM (Nat.le_refl 0)).
  reflexivity.
Qed.
Lemma free_close_already_local_closed sv tv M :
  scoped Term (depth4 0 0 1 0) M=true -> close_locals sv tv M=Some M.
Proof.
  intro H. unfold close_locals.
  rewrite (instantiate_absent_scope Stage Term _ 0 M 0 0 1 0 H (Nat.le_refl 0)).
  exact (instantiate_absent_scope Term Term _ 0 M 0 0 1 0 H (Nat.le_refl 0)).
Qed.

Lemma free_law_seal_type_close C sv tv mode T t s :
 FreeTermEnv I C sv tv -> HasType (project_ctx (Seal mode) C) T (univ s) ->
 close_locals (project_sv mode sv) (project_tv mode tv) T = Some t ->
 close_locals sv tv T = Some t.
Proof.
 intros HE HT Hclose.
 apply native_typing_scope in HT as [_ [Hscope _]].
 assert (Hs : scoped Term (depth4 0 (length (project_sv mode sv)) 1 0) T = true).
 { eapply scoped_mono_native; [|exact Hscope]. intro a.
   exact (free_env_project_depth C sv tv mode HE a). }
 rewrite project_tv_nil in Hclose.
 destruct mode as [[u v]|]; [destruct u,v|].
 all: cbn [project_sv keep shape_action seal_mask] in Hs,Hclose.
 all: try (rewrite free_close_no_local_term by exact Hs; exact Hclose).
 all: rewrite free_close_already_local_closed by exact Hs; exact Hclose.
Qed.


Theorem free_env_push_term C sv tv A a p rank R s :
  FreeTermEnv I C sv tv -> Check C (TermDomain A) (inl s) ->
  close_locals sv tv A = Some a -> I rank a R -> R p -> OpenTerm p ->
  FreeTermEnv I (push_local (TermDomain A) C) sv (p::tv).
Proof.
  intros [Hfs [Hsv [Htv [Hclosed [Hval [Hrel Hfree]]]]]] HC HA HR Hp Hopen.
  pose proof (checked_term_domain_type _ _ _ HC) as HT.
  pose proof (typing_context_wf _ _ _ HT) as HW.
  pose proof (proj1 (native_typing_raw_wf _ _ _ HT)) as HAs.
  unfold FreeTermEnv. split.
  { exact Hfs. }
  split; [exact Hsv|]. split.
  { change (S (length tv) = S (depth_term C)); congruence. }
  split.
  { constructor; [|exact Hclosed].
    exact Hopen. }
  split; [exact Hval|]. split; [|exact Hfree].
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

Theorem free_env_push_stage C sv tv d s v :
  FreeTermEnv I C sv tv -> Check C (StageDomain d) (inl s) ->
  stage_argument (sem_decl sv d) (stage (literal_stage v)) ->
  FreeTermEnv I (push_local (StageDomain d) C) (v::sv) tv.
Proof.
  intros [Hfs [Hsv [Htv [Hclosed [Hval [Hrel Hfree]]]]]] HC Harg.
  pose proof (checked_stage_context _ _ _ HC) as HW.
  unfold FreeTermEnv. split.
  { exact Hfs. }
  split.
  { change (S (length sv) = S (depth_stage C)); congruence. }
  split.
  { change (length tv = length (map (lift Stage 1 0) (local_decls (terms C)))).
    rewrite length_map; exact Htv. }
  split; [exact Hclosed|]. split.
  { change (ValidStageVal (push_local (StageDomain d) C) (fun _=>ord_zero)
      (extend_local_val v (local_values sv))).
    apply valid_stage_local_extend; [exact Hval|exact (stage_argument_sem_sat _ _ _ Harg)]. }
  split; [|exact Hfree].
  intros i p A Ep EA.
  change (lookup_local (lift Term 1 0) (map (lift Stage 1 0) (local_decls (terms C))) i = Some A) in EA.
  rewrite lookup_local_stage_lift in EA.
  destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [B|] eqn:E; try discriminate.
  inversion EA; subst A.
  destruct (Hrel _ _ _ Ep E) as [b [r [Q [Hb [HQ Hp]]]]].
  exists b,r,Q. rewrite close_lift_stage_cons by (exact (lookup_local_structural_native C i B HW E)).
  exact (conj Hb (conj HQ Hp)).
Qed.

Lemma free_env_stage_scope C sv tv s :
  FreeTermEnv I C sv tv -> stage_scoped (cdepth C) s = true ->
  stage_scoped (depth4 0 (length sv) 0 0) s = true.
Proof.
  intros HE; destruct s as [[n|[x|i]] off]; cbn [stage_scoped ref_scoped base]; auto.
  - change (Nat.leb 1 (cdepth C (Free Stage)) = true -> false = true).
    rewrite (free_env_depth C sv tv HE (Free Stage)); discriminate.
  - change (Nat.ltb i (cdepth C (Local Stage)) = true -> Nat.ltb i (length sv) = true).
    rewrite (free_env_depth C sv tv HE (Local Stage)); auto.
Qed.

Lemma free_close_stage_args C sv tv ss :
  FreeTermEnv I C sv tv ->
  forallb (scoped Stage (cdepth C)) (map stage ss) = true ->
  map_opt (close_locals sv tv) (map stage ss) =
    Some (map (fun s => stage (literal_stage (sem_stage sv s))) ss).
Proof.
  intros HE; induction ss as [|s ss IH]; intro H; [reflexivity|].
  cbn [map forallb] in H. apply andb_true_iff in H as [Hs Hss].
  cbn [map map_opt bind_opt].
  change (stage_scoped (cdepth C) s = true) in Hs.
  pose proof (free_env_stage_scope _ _ _ _ HE Hs) as Hs'.
  change (close_locals sv tv (stage s)) with (close_locals sv tv (stage_leaf Atom s)).
  rewrite (close_locals_stage_leaf sv tv Atom s Hs'), (IH Hss). reflexivity.
Qed.

Lemma free_close_domain_args C sv tv d r :
  FreeTermEnv I C sv tv -> DomainScope C d ->
  map_opt (close_locals sv tv) (args (domain_cell r d)) =
  option_map (fun e => args (domain_cell r e)) (close_domain sv tv d).
Proof.
  intros HE HD. destruct d as [[l u ls]|A].
  - unfold DomainScope in HD. cbn [domain_cell cell_stage args shape argument_sort] in HD.
    cbn [domain_cell cell_stage args close_domain sem_decl limiting upper lowers option_map].
    change (map_opt (close_locals sv tv) (map stage (u::ls)) =
      Some (map stage (map (fun s => literal_stage (sem_stage sv s)) (u::ls)))).
    rewrite map_map.
    eapply free_close_stage_args; eauto.
  - cbn [domain_cell cell_term args close_domain map_opt bind_opt].
    destruct (close_locals sv tv A); reflexivity.
Qed.

Lemma free_law_binder_close C sv tv d e M m r :
  FreeTermEnv I C sv tv -> DomainScope C d ->
  close_domain sv tv d = Some e -> close_under d sv tv M = Some m ->
  close_locals sv tv (domain_cell r d |>> M) = Some (domain_cell r e |>> m).
Proof.
  intros HE HD Hdom HM. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as HT.
  assert (HA : map_opt (close_locals sv tv) (args (domain_cell r d)) = Some (args (domain_cell r e))).
  { rewrite (free_close_domain_args _ _ _ _ _ HE HD), Hdom; reflexivity. }
  assert (HS : keep (shape_action (shape (domain_cell r d))) (Local Stage) = true)
    by (destruct d; reflexivity).
  assert (HK : keep (shape_action (shape (domain_cell r d))) (Local Term) = true)
    by (destruct d; reflexivity).
  pose proof (close_prepend_local sv tv (domain_cell r d) M (args (domain_cell r e)) m HT HS HK
    (domain_arity d r) HA) as H.
  rewrite close_under_cell in H. specialize (H HM).
  now rewrite (close_domain_shape _ _ _ _ _ Hdom) in H.
Qed.

Lemma free_law_binder_open C sv tv d M r t :
  FreeTermEnv I C sv tv -> DomainScope C d ->
  close_locals sv tv (domain_cell r d |>> M) = Some t ->
  exists e m, close_domain sv tv d = Some e /\ close_under d sv tv M = Some m /\
    t = domain_cell r e |>> m.
Proof.
  intros HE HD Hcl. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as HT.
  assert (HS : keep (shape_action (shape (domain_cell r d))) (Local Stage) = true)
    by (destruct d; reflexivity).
  assert (HK : keep (shape_action (shape (domain_cell r d))) (Local Term) = true)
    by (destruct d; reflexivity).
  destruct (close_prepend_local_inv sv tv (domain_cell r d) M t HT HS HK Hcl) as [ys [m [HA [HM ->]]]].
  rewrite close_under_cell in HM. rewrite (free_close_domain_args _ _ _ _ _ HE HD) in HA.
  destruct (close_domain sv tv d) as [e|] eqn:E; [|discriminate].
  inversion HA; subst ys. exists e,m; split; [reflexivity|split; [exact HM|]].
  now rewrite (close_domain_shape _ _ _ _ _ E).
Qed.

Lemma free_law_under_total C sv tv d M T :
  FreeTermEnv I C sv tv -> HasType (push_local d C) M T -> exists m, close_under d sv tv M = Some m.
Proof.
  intros HE HT. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as Htv.
  pose proof (proj1 (native_typing_raw_wf _ _ _ HT)) as Hraw.
  rewrite close_under_at; unfold close_at.
  destruct (instantiate_local_total_local Stage (stage_images sv) (bump Stage (domain_axis d)) M
    (stage_images_local_images sv) (raw_wf_structural _ Hraw)) as [v [E Hv]].
  rewrite E; cbn [bind_opt].
  destruct (instantiate_local_total_local Term tv (bump Term (domain_axis d)) v
    Htv Hv) as [m [F _]]. eauto.
Qed.

Lemma free_law_extend_term_close C sv tv A p M T m :
  FreeTermEnv I C sv tv -> OpenTerm p -> HasType (push_local (TermDomain A) C) M T ->
  close_under (TermDomain A) sv tv M = Some m ->
  close_locals sv (p::tv) M = sub Term p 0 m.
Proof.
  intros HE Hp HT Hm. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as Htv.
  rewrite close_extend_term_local by (auto using openarg_local_image; apply raw_wf_structural; exact (proj1 (native_typing_raw_wf _ _ _ HT))).
  change (close_at sv tv 0 1 M = Some m) in Hm. now rewrite Hm.
Qed.
Lemma free_law_extend_stage_close C sv tv d v M T m :
  FreeTermEnv I C sv tv -> HasType (push_local (StageDomain d) C) M T ->
  close_under (StageDomain d) sv tv M = Some m ->
  close_locals (v::sv) tv M = sub Stage (stage (literal_stage v)) 0 m.
Proof.
  intros HE HT Hm. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as Htv.
  rewrite close_extend_stage_local by (auto; apply raw_wf_structural; exact (proj1 (native_typing_raw_wf _ _ _ HT))).
  change (close_at sv tv 1 0 M = Some m) in Hm. now rewrite Hm.
Qed.

Lemma free_law_apply_close C sv tv a P F p f :
  FreeTermEnv I C sv tv -> close_locals sv tv P = Some p -> close_locals sv tv F = Some f ->
  close_locals sv tv (cell_apply a P |>> F) = Some (cell_apply a p |>> f).
Proof. intros [_ [_ [_ [Htv _]]]] HP HF; apply close_apply_local_congruence; auto using open_terms_local_images. Qed.

Lemma free_law_sub_close C sv tv d P F B B' p b :
  FreeTermEnv I C sv tv -> Check C d (inr P) -> HasType C F (domain_cell Pi d |>> B) ->
  sub (domain_axis d) P 0 B = Some B' ->
  close_locals sv tv P = Some p -> close_under d sv tv B = Some b ->
  close_locals sv tv B' = sub (domain_axis d) p 0 b.
Proof.
  intros HE HC HT HS HP HB. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as Htv.
  pose proof (proj2 (native_typing_raw_wf _ _ _ HT)) as Hraw.
  apply raw_pi_parts in Hraw as [HBraw _].
  assert (HPimg : Image (domain_axis d) P).
  { pose proof (native_check_scope _ _ _ HC) as [_ [_ Hsc]].
    destruct d.
    - destruct P as [cs hd]; destruct cs; [|discriminate]; destruct hd as [[] s|x]; try discriminate; exists s; reflexivity.
    - apply (scoped_structural _ Term (cdepth C)); exact Hsc. }
  pose proof (close_at_beta_comm_local sv tv (domain_axis d) P B Htv HPimg (raw_wf_structural _ HBraw)) as E.
  rewrite HS, close_at_zero, HP in E.
  rewrite close_under_at in HB. now rewrite HB in E.
Qed.

Lemma free_law_seal_close C sv tv mode E e T :
  FreeTermEnv I C sv tv -> HasType (project_ctx (Seal mode) C) E T ->
  close_locals (project_sv mode sv) (project_tv mode tv) E = Some e ->
  close_locals sv tv (cell_seal mode |>> E) = Some (cell_seal mode |>> e).
Proof.
  intros HE HT Hclose. pose proof (open_terms_local_images tv (proj1 (proj2 (proj2 (proj2 HE))))) as Htv.
  pose proof (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HT))) as HrawE.
  pose proof (seal_mask_proper mode) as Hterm.
  change (keep (shape_action (Seal mode)) (Local Term) = false) in Hterm.
  rewrite project_tv_nil in Hclose. unfold project_sv in Hclose.
  destruct (keep (shape_action (Seal mode)) (Local Stage)) eqn:Hstage.
  - unfold close_locals in Hclose.
    destruct (instantiate_local Stage 0 (stage_images sv) E) as [E'|] eqn:F; [|discriminate].
    inversion Hclose; subst E'.
    assert (He : structuralb e = true).
    { destruct (instantiate_local_total_local Stage (stage_images sv) 0 E (stage_images_local_images sv) HrawE) as [N [G HN]].
      rewrite F in G; inversion G; subst; exact HN. }
    unfold close_locals. rewrite (instantiate_seal_keep_local Stage (stage_images sv) 0 mode E e (stage_images_local_images sv) Hstage F).
    cbn [bind_opt]. now apply instantiate_seal_drop_local.
  - change (Some E = Some e) in Hclose; inversion Hclose; subst e.
    unfold close_locals. rewrite (instantiate_seal_drop_local Stage (stage_images sv) 0 mode E (stage_images_local_images sv) Hstage HrawE).
    cbn [bind_opt]. now apply instantiate_seal_drop_local.
Qed.


Lemma free_env_lookup_free C sv tv x A :
  WfCtx C -> FreeTermEnv I C sv tv ->
  lookup_free (free_decls (terms C)) x=Some A ->
  exists rank R, close_locals sv tv (var (FVar x))=Some (var (FVar x)) /\
    close_locals sv tv A=Some A /\ I rank A R.
Proof.
  intros HW HE HL.
  pose proof HE as [Hfs [_ [_ [_ [_ [_ Hfree]]]]]].
  destruct (Hfree x A HL) as [rank [R HR]].
  apply wfctx_context_scope_native in HW as [HF _].
  pose proof (lookup_free_Forall (fun z => scoped Term (depth4 (fs C) 0 (ft C) 0) z=true) _ _ _ HF HL) as HA.
  assert (HAs : scoped Term (depth4 0 0 1 0) A=true).
  { unfold fs in HA; rewrite Hfs in HA; simpl in HA.
    eapply scoped_mono_native; [|exact HA]. intros [[]|[]]; simpl; try lia; apply flag_bound. }
  exists rank,R. split; [apply free_close_already_local_closed; reflexivity|split; [apply free_close_already_local_closed; exact HAs|exact HR]].
Qed.

Theorem free_env_push_free_term C sv tv A rank R rs rt :
  FreeTermEnv I C sv tv -> depth_stage C=0 -> depth_term C=0 ->
  I rank A R ->
  FreeTermEnv I (pad_ctx rs rt (push_free (TermDomain A) C)) [] [].
Proof.
  intros [Hfs [Hsv [Htv [Hopen [Hval [Hlocal Hfree]]]]]] Hm Hn HR.
  unfold FreeTermEnv.
  split; [exact Hfs|].
  split; [exact (eq_sym Hm)|].
  split; [exact (eq_sym Hn)|].
  split; [constructor|].
  split.
  - split.
    + intros x d Hlt Hlookup.
      change (lookup_free (free_decls (stages C)) x=Some d) in Hlookup.
      rewrite Hfs in Hlookup; discriminate.
    + intros j d Hj Hlookup. change (j < depth_stage C) in Hj. lia.
  - split.
    + intros i p B E _. destruct i; discriminate.
    + intros x B E.
      change ((if d_eqb x (next_free (terms C)) then Some A
        else lookup_free (free_decls (terms C)) x)=Some B) in E.
      destruct (d_eqb x (next_free (terms C))); [inversion E; subst; eauto|eauto].
Qed.

End FreeEnvironment.

(** Convenience laws for open semantic strong normalization environments. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeOpenClosure NativeStrongNormalization NativeSemanticEnvDef NativeLocalInstantiation NativeTypingScope NativeCanonicityShapes NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma free_env_val I C sv tv : FreeTermEnv I C sv tv ->
  ValidStageVal C (fun _=>ord_zero) (local_values sv).
Proof. unfold FreeTermEnv; tauto. Qed.
Lemma free_env_terms I C sv tv : FreeTermEnv I C sv tv -> Forall OpenTerm tv.
Proof. unfold FreeTermEnv; tauto. Qed.
Lemma free_env_depth_eq I C sv tv : FreeTermEnv I C sv tv ->
  cdepth C = depth4 0 (length sv) (ft C) (length tv).
Proof. intros [Hs [Es [Et _]]]. unfold cdepth,fs; now rewrite Hs,Es,Et. Qed.

Lemma free_sem_close_stage_wf_univ I C sv tv s :
  FreeTermEnv I C sv tv -> StageWf C s ->
  close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s))).
Proof.
  intros [Hs [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Universe s Hs Es Hw).
Qed.
Lemma free_sem_close_stage_wf_atom I C sv tv s :
  FreeTermEnv I C sv tv -> StageWf C s ->
  close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s))).
Proof.
  intros [Hs [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Atom s Hs Es Hw).
Qed.

Lemma free_close_scope_total I C sv tv M :
  FreeTermEnv I C sv tv -> scoped Term (cdepth C) M=true ->
  exists m, close_locals sv tv M=Some m /\ OpenTerm m.
Proof.
  intros HE HM.
  assert (H : scoped Term (depth4 0 (length sv) 1 (length tv)) M=true).
  { eapply scoped_mono_native; [|exact HM]. intro a; rewrite (free_env_depth I C sv tv HE a); destruct a as [[]|[]]; simpl; try lia; apply flag_bound. }
  exact (open_close_at_scoped sv tv 0 0 M (free_env_terms I C sv tv HE) H).
Qed.
Lemma free_close_typed_total I C sv tv M T :
  FreeTermEnv I C sv tv -> HasType C M T ->
  exists m, close_locals sv tv M=Some m /\ OpenTerm m.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [HM _]].
  exact (free_close_scope_total I C sv tv M HE HM).
Qed.
Lemma free_close_type_total I C sv tv M T :
  FreeTermEnv I C sv tv -> HasType C M T ->
  exists t, close_locals sv tv T=Some t /\ OpenTerm t.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [_ HT]].
  exact (free_close_scope_total I C sv tv T HE HT).
Qed.

Lemma free_under_scope_total I C sv tv d M :
  FreeTermEnv I C sv tv -> scoped Term (cdepth (push_local d C)) M=true ->
  exists m, close_under d sv tv M=Some m /\
    scoped Term (depth4 0 (bump Stage (domain_axis d)) 1 (bump Term (domain_axis d))) m=true.
Proof.
  intros Henv HM.
  assert (H : scoped Term (depth4 0 ((bump Stage (domain_axis d)) + length sv) 1
                ((bump Term (domain_axis d)) + length tv)) M = true).
  { eapply scoped_mono_native; [|exact HM].
    intro a; rewrite <- depth_push_local.
    unfold run_action. rewrite (free_env_depth I C sv tv Henv a).
    destruct d as [[lim up ls]|A]; destruct a as [[]|[]]; simpl; try lia; pose proof (flag_bound (free_decls (terms C))); unfold ft in *; lia. }
  rewrite close_under_at.
  exact (open_close_at_scoped sv tv _ _ M (free_env_terms I C sv tv Henv) H).
Qed.
Lemma free_under_typed_scope I C sv tv d M T :
  FreeTermEnv I C sv tv -> HasType (push_local d C) M T ->
  exists m, close_under d sv tv M=Some m /\
    scoped Term (depth4 0 (bump Stage (domain_axis d)) 1 (bump Term (domain_axis d))) m=true.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [HM _]].
  exact (free_under_scope_total I C sv tv d M HE HM).
Qed.

Lemma free_env_stage_scope_full I C sv tv s :
  FreeTermEnv I C sv tv -> stage_scoped (cdepth C) s=true ->
  stage_scoped (depth4 0 (length sv) 0 (length tv)) s=true.
Proof.
  intros HE HM.
  rewrite (stage_scope_term_depth_irrel _ _ _ _ (length tv) 0).
  now apply (free_env_stage_scope I C sv tv s).
Qed.
