From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeReducibility NativeCoherence NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition NoFree C := free_decls (stages C) = [] /\ free_decls (terms C) = [].
Definition SemEnv C (sv : list ord_w2) (tv : list tm) :=
  NoFree C /\ length sv = depth_stage C /\ length tv = depth_term C /\ closed_terms tv /\
  ValidStageVal C (fun _ => ord_zero) (local_values sv) /\
  (forall i p A, nth_error tv i = Some p ->
    lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
    exists A' rank R, close_locals sv tv A = Some A' /\ NativeRedTyAt rank A' R /\ R p).

Definition sem_stage sv s := eval_stage (fun _ => ord_zero) (local_values sv) s.
Definition sem_decl sv d :=
  mkDecl (limiting d) (literal_stage (sem_stage sv (upper d)))
    (map (fun s => literal_stage (sem_stage sv s)) (lowers d)).
Definition close_domain sv tv d :=
  match d with
  | StageDomain d => Some (StageDomain (sem_decl sv d))
  | TermDomain A => option_map TermDomain (close_locals sv tv A)
  end.
Definition close_under d sv tv M :=
  bind_opt (instantiate_local Stage (domain_delta d) (stage_images sv) M)
    (instantiate_local Term (match d with StageDomain _ => 0 | TermDomain _ => 1 end) tv).
Definition project_sv mode (sv : list ord_w2) :=
  if keep (shape_action (Seal mode)) (Local Stage) then sv else nil.
Definition project_tv mode (tv : list tm) :=
  if keep (shape_action (Seal mode)) (Local Term) then tv else nil.

Record NativeEnvLaws : Prop := {
  env_empty : forall sf tf, SemEnv (emp_ctx sf tf) [] [];
  env_lookup : forall C sv tv i A,
    WfCtx C -> SemEnv C sv tv ->
    lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
    exists p A' rank R, close_locals sv tv (var (BVar i)) = Some p /\
      close_locals sv tv A = Some A' /\ NativeRedTyAt rank A' R /\ R p;
  env_push_term : forall C sv tv A a p rank R s,
    SemEnv C sv tv -> Check C (TermDomain A) (inl s) ->
    close_locals sv tv A = Some a -> NativeRedTyAt rank a R -> R p ->
    SemEnv (push_local (TermDomain A) C) sv (p::tv);
  env_push_stage : forall C sv tv d s v,
    SemEnv C sv tv -> Check C (StageDomain d) (inl s) ->
    stage_argument (sem_decl sv d) (stage (literal_stage v)) ->
    SemEnv (push_local (StageDomain d) C) (v::sv) tv;
  env_project : forall C sv tv mode,
    WfCtx C -> SemEnv C sv tv ->
    SemEnv (project_ctx (Seal mode) C) (project_sv mode sv) (project_tv mode tv)
}.
Record NativeClosureLaws : Prop := {
  law_univ : forall sv tv s, closed_terms tv ->
    stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
    close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s)));
  law_atom : forall sv tv s, closed_terms tv ->
    stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
    close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s)));
  law_under_total : forall C sv tv d M T, SemEnv C sv tv ->
    HasType (push_local d C) M T -> exists m, close_under d sv tv M = Some m;
  law_binder_close : forall C sv tv d e M m r,
    SemEnv C sv tv -> DomainScope C d -> close_domain sv tv d = Some e -> close_under d sv tv M = Some m ->
    close_locals sv tv (domain_cell r d |>> M) = Some (domain_cell r e |>> m);
  law_binder_open : forall C sv tv d M r t,
    SemEnv C sv tv -> DomainScope C d -> close_locals sv tv (domain_cell r d |>> M) = Some t ->
    exists e m, close_domain sv tv d = Some e /\ close_under d sv tv M = Some m /\
      t = domain_cell r e |>> m;
  law_extend_term_close : forall C sv tv A p M T m,
    SemEnv C sv tv -> NativeClosed Term p -> HasType (push_local (TermDomain A) C) M T ->
    close_under (TermDomain A) sv tv M = Some m ->
    close_locals sv (p::tv) M = sub Term p 0 m;
  law_extend_stage_close : forall C sv tv d v M T m,
    SemEnv C sv tv -> HasType (push_local (StageDomain d) C) M T ->
    close_under (StageDomain d) sv tv M = Some m ->
    close_locals (v::sv) tv M = sub Stage (stage (literal_stage v)) 0 m;
  law_apply_close : forall C sv tv a P F p f,
    SemEnv C sv tv -> close_locals sv tv P = Some p -> close_locals sv tv F = Some f ->
    close_locals sv tv (cell_apply a P |>> F) = Some (cell_apply a p |>> f);
  law_sub_close : forall C sv tv d P F B B' p b,
    SemEnv C sv tv -> Check C d (inr P) -> HasType C F (domain_cell Pi d |>> B) ->
    sub (domain_axis d) P 0 B = Some B' ->
    close_locals sv tv P = Some p -> close_under d sv tv B = Some b ->
    close_locals sv tv B' = sub (domain_axis d) p 0 b;
  law_seal_close : forall C sv tv mode E e T,
    SemEnv C sv tv -> HasType (project_ctx (Seal mode) C) E T ->
    close_locals (project_sv mode sv) (project_tv mode tv) E = Some e ->
    close_locals sv tv (cell_seal mode |>> E) = Some (cell_seal mode |>> e);
  law_seal_type_close : forall C sv tv mode T t s,
    SemEnv C sv tv -> HasType (project_ctx (Seal mode) C) T (univ s) ->
    close_locals (project_sv mode sv) (project_tv mode tv) T = Some t ->
    close_locals sv tv T = Some t;
  law_typed_closed : forall C sv tv M T m, SemEnv C sv tv -> HasType C M T ->
    close_locals sv tv M = Some m -> NativeClosed Term m;
  law_type_closed : forall C sv tv M T t, SemEnv C sv tv -> HasType C M T ->
    close_locals sv tv T = Some t -> NativeClosed Term t
}.

From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeTypingScope NativeReducibility NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma native_env_empty sf tf : SemEnv (emp_ctx sf tf) [] [].
Proof.
 split; [split; reflexivity|].
 split; [reflexivity|]. split; [reflexivity|].
 split; [constructor|]. split.
 - split; intros i d H E; discriminate.
 - intros i p A H E; destruct i; discriminate.
Qed.

Lemma project_tv_nil mode tv : project_tv mode tv = [].
Proof. destruct mode as [[s t]|]; reflexivity. Qed.
Lemma project_sv_eq mode sv : project_sv mode sv = project_stage_values mode sv.
Proof. reflexivity. Qed.

Lemma native_env_project C sv tv mode :
 WfCtx C -> SemEnv C sv tv ->
 SemEnv (project_ctx (Seal mode) C) (project_sv mode sv) (project_tv mode tv).
Proof.
 intros Hwf [[Hfs Hft] [Hls [Hlt [Hclosed [HV Hsem]]]]].
 rewrite project_tv_nil, project_sv_eq.
 split.
 - destruct mode as [[s t]|]; try destruct s,t; split;
   cbn [project_ctx project_layer free_decls stages terms]; auto.
 - split.
   + destruct mode as [[s t]|]; [destruct s,t|]; try exact Hls; reflexivity.
   + split.
     * destruct mode as [[s t]|]; [destruct s,t|]; reflexivity.
     * split; [constructor|]. split.
       -- apply stage_close_project; exact HV.
       -- intros i p A H E; destruct i; discriminate.
Qed.

Lemma instantiate_stage_term_var sv i :
 instantiate_local Stage 0 (stage_images sv) (var (BVar i)) = Some (var (BVar i)).
Proof. induction sv; simpl; auto. Qed.

Lemma close_locals_var sv tv i p :
 closed_terms tv -> nth_error tv i = Some p ->
 close_locals sv tv (var (BVar i)) = Some p.
Proof.
 intros Hclosed Hnth; unfold close_locals.
 rewrite instantiate_stage_term_var. apply instantiate_term_var; auto.
Qed.

Lemma native_env_lookup C sv tv i A :
 WfCtx C -> SemEnv C sv tv ->
 lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
 exists p A' rank R, close_locals sv tv (var (BVar i)) = Some p /\
 close_locals sv tv A = Some A' /\ NativeRedTyAt rank A' R /\ R p.
Proof.
 intros Hwf [Hnf [Hls [Hlt [Hclosed [Hv Hsem]]]]] Hlookup.
 pose proof (lookup_local_bound _ _ _ _ Hlookup) as Hi.
 change (i < depth_term C) in Hi. rewrite <- Hlt in Hi.
 destruct (nth_error tv i) as [p|] eqn:Enth.
 - destruct (Hsem i p A Enth Hlookup) as [A' [rank [R [HA' [Hred Hp]]]]].
   exists p,A',rank,R; repeat split; auto. apply close_locals_var; auto.
 - apply nth_error_None in Enth; lia.
Qed.

Lemma sem_env_depth C sv tv : SemEnv C sv tv ->
 forall a, cdepth C a = depth4 0 (length sv) 0 (length tv) a.
Proof.
 intros [[Hfs Hft] [Hls [Hlt _]]] [[]|[]]; unfold cdepth,depth4,fs,ft;
 rewrite ?Hfs,?Hft,?Hls,?Hlt; reflexivity.
Qed.

Lemma sem_env_close_scoped C sv tv M m :
 SemEnv C sv tv -> scoped Term (cdepth C) M = true ->
 close_locals sv tv M = Some m -> NativeClosed Term m.
Proof.
 intros HE Hscope Hclose.
 pose proof HE as [Hnf [Hls [Hlt [Hct Hrest]]]].
 assert (Hscope' : scoped Term (depth4 0 (length sv) 0 (length tv)) M = true).
 { eapply scoped_mono_native; [|exact Hscope].
   intro a. rewrite (sem_env_depth C sv tv HE a); lia. }
 destruct (close_locals_scoped sv tv M Hct Hscope') as [m' [Hm' Hs]].
 rewrite Hclose in Hm'; inversion Hm'; subst. exact Hs.
Qed.

Lemma native_law_typed_closed C sv tv M T m :
 SemEnv C sv tv -> HasType C M T -> close_locals sv tv M = Some m -> NativeClosed Term m.
Proof. intros HE HT Hclose. apply native_typing_scope in HT as [_ [Hscope _]]. eapply sem_env_close_scoped; eauto. Qed.
Lemma native_law_type_closed C sv tv M T t :
 SemEnv C sv tv -> HasType C M T -> close_locals sv tv T = Some t -> NativeClosed Term t.
Proof. intros HE HT Hclose. apply native_typing_scope in HT as [_ [_ Hscope]]. eapply sem_env_close_scoped; eauto. Qed.

Lemma stage_scope_term_depth_irrel s fs ls ft n n' :
 stage_scoped (depth4 fs ls ft n) s = stage_scoped (depth4 fs ls ft n') s.
Proof. destruct s as [[k|[x|i]] off]; reflexivity. Qed.

Lemma native_law_univ sv tv s :
 closed_terms tv ->
 stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
 close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s))).
Proof.
 intros _ Hscope.
 change (close_locals sv tv (stage_leaf Universe s) = Some (stage_leaf Universe (close_stage sv s))).
 apply close_locals_stage_leaf.
 rewrite <- (stage_scope_term_depth_irrel _ _ _ _ (length tv) 0). exact Hscope.
Qed.
Lemma native_law_atom sv tv s :
 closed_terms tv ->
 stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
 close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s))).
Proof.
 intros _ Hscope.
 change (close_locals sv tv (stage_leaf Atom s) = Some (stage_leaf Atom (close_stage sv s))).
 apply close_locals_stage_leaf.
 rewrite <- (stage_scope_term_depth_irrel _ _ _ _ (length tv) 0). exact Hscope.
Qed.

Lemma sem_env_project_depth C sv tv mode :
 SemEnv C sv tv ->
 forall a, cdepth (project_ctx (Seal mode) C) a =
 depth4 0 (length (project_sv mode sv)) 0 0 a.
Proof.
 intros [[Hfs Hft] [Hls [Hlt _]]] a.
 destruct mode as [[s t]|]; [destruct s,t|]; destruct a as [[]|[]];
 unfold cdepth,fs,ft,depth_stage,depth_term,project_sv;
 cbn [project_ctx project_layer stages terms free_decls local_decls keep shape_action seal_mask depth4 flag];
 rewrite ?Hfs,?Hft,?Hls; try reflexivity.
Qed.

Lemma close_locals_no_term sv tv M :
 scoped Term (depth4 0 (length sv) 0 0) M = true ->
 close_locals sv tv M = close_locals sv [] M.
Proof.
 intros Hscope. destruct (instantiate_stage_closed sv M 0 0 0 Hscope) as [m [E Hm]].
 unfold close_locals; rewrite E. cbn [bind_opt].
 rewrite instantiate_closed_identity by exact Hm. reflexivity.
Qed.

Lemma close_locals_already_closed sv tv M :
 scoped Term (depth4 0 0 0 0) M = true ->
 close_locals sv tv M = Some M.
Proof.
 intros H. unfold close_locals.
 rewrite instantiate_closed_identity by exact H.
 cbn [bind_opt]. apply instantiate_closed_identity; exact H.
Qed.

Lemma native_law_seal_type_close C sv tv mode T t s :
 SemEnv C sv tv -> HasType (project_ctx (Seal mode) C) T (univ s) ->
 close_locals (project_sv mode sv) (project_tv mode tv) T = Some t ->
 close_locals sv tv T = Some t.
Proof.
 intros HE HT Hclose.
 apply native_typing_scope in HT as [_ [Hscope _]].
 assert (Hs : scoped Term (depth4 0 (length (project_sv mode sv)) 0 0) T = true).
 { eapply scoped_mono_native; [|exact Hscope]. intro a.
   rewrite (sem_env_project_depth C sv tv mode HE a); lia. }
 rewrite project_tv_nil in Hclose.
 destruct mode as [[u v]|]; [destruct u,v|].
 all: cbn [project_sv keep shape_action seal_mask] in Hs,Hclose.
 all: try (rewrite close_locals_no_term by exact Hs; exact Hclose).
 all: rewrite close_locals_already_closed by exact Hs; exact Hclose.
Qed.

(** Semantic environments extend along both local declaration axes. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeTypingScope NativeCanonicityShapes NativeStageValuation NativeReducibility NativeCoherence.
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

From VTape Require Import NativeLiftAlgebra.

Lemma native_lift_term_stage_commute M :
  lift Term 1 0 (lift Stage 1 0 M) = lift Stage 1 0 (lift Term 1 0 M).
Proof.
  apply native_lift_comm_distinct. discriminate.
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

(** Closed constructor and binder laws for the semantic environment. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeTypingScope NativeCanonicityShapes NativeCanonicity NativePiInversion NativeReducibility.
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
