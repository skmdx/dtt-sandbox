From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeTypingScope NativeTypingScopeTransfer NativeSemanticEnvDef NativeStageInstantiation NativeReducibility NativeReducibilityTower NativeCanonicityScope.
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

