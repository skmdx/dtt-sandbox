From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeCanonicityScope NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition FreeValid C (F : D -> ord_w2) : Prop :=
  forall x d, d_lt x (next_free (stages C)) ->
    lookup_free (free_decls (stages C)) x = Some d ->
    sat_decl F (fun _=>ord_zero) (F x) d.
Lemma free_valid_intro C F B : ValidStageVal C F B -> FreeValid C F.
Proof. exact (fun H => proj1 H). Qed.
Lemma free_valid_local C d F :
  FreeValid (push_local d C) F <-> FreeValid C F.
Proof. destruct d,C as [[sf sc sl] [tf tc tl]]; reflexivity. Qed.
Lemma free_valid_project C mode F :
  FreeValid C F -> FreeValid (project_ctx (Seal mode) C) F.
Proof.
  intro H; unfold FreeValid,project_ctx,project_layer; cbn [stages].
  destruct (seal_mask mode (Free Stage)); [exact H|].
  intros x d Hx E; discriminate.
Qed.
Lemma free_valid_pad C F rs rt :
  FreeValid (pad_ctx rs rt C) F -> FreeValid C F.
Proof.
  intros H x d Hx E; eapply H; [|exact E].
  simpl; now apply d_lt_shift_native.
Qed.
Lemma free_valid_push_free C d F :
  FreeValid (push_free d C) F -> FreeValid C F.
Proof.
  destruct d as [D0|A].
  - intros H x d Hx E; eapply H.
    + simpl. change (d_lt x (d_shift (next_free (stages C)) 1)).
      replace 1%Z with (Z.of_nat 1) by reflexivity; now apply d_lt_shift_native.
    + simpl. rewrite (d_eqb_false_lt_native _ _ Hx); exact E.
  - exact (fun H => H).
Qed.
Lemma free_valid_prefix C d F rs rt :
  FreeValid (pad_ctx rs rt (push_free d C)) F -> FreeValid C F.
Proof. intro H; apply (free_valid_push_free C d F); eauto using free_valid_pad. Qed.

Lemma pad_layer_assoc_native {A} rs rt (l : Layer A) :
  pad_layer rt (pad_layer rs l) = pad_layer (rs+rt) l.
Proof.
  destruct l as [G [k] L]; unfold pad_layer,d_shift; simpl.
  f_equal; f_equal; lia.
Qed.
Lemma pad_ctx_assoc_native C rs rt rs' rt' :
  pad_ctx rs' rt' (pad_ctx rs rt C) = pad_ctx (rs+rs') (rt+rt') C.
Proof. destruct C; unfold pad_ctx; simpl; now rewrite !pad_layer_assoc_native. Qed.
Theorem pure_pad_wf C : WfCtx C ->
  depth_stage C = 0%nat -> depth_term C = 0%nat -> forall rs rt, WfCtx (pad_ctx rs rt C).
Proof.
  intros H; induction H using wfctx_ind with (P0 := fun _ _ _ _ => True)
    (P1 := fun _ _ _ _ => True); try exact I; intros Hs Ht rs' rt'.
  - apply ctx_emp.
  - rewrite pad_ctx_assoc_native; eapply ctx_free_pad; eauto.
  - destruct d,C as [[sf sc sl] [tf tc tl]]; simpl in Hs,Ht; discriminate.
Qed.

Definition v_stage (F : D -> ord_w2) (s : StageExpr) :=
  match base s with
  | StageVar (FVar x) => mkStage (Ordinal (ord_tier (F x))) (ord_fin (F x) + offset s)
  | _ => s
  end.
Definition v_decl F d :=
  mkDecl (limiting d) (v_stage F (upper d)) (map (v_stage F) (lowers d)).
Definition v_coord F h :=
  match h with StageCoord u s => StageCoord u (v_stage F s) | TermCoord v => TermCoord v end.
Definition v_domain F (E : tm -> tm) d :=
  match d with StageDomain d => StageDomain (v_decl F d) | TermDomain A => TermDomain (E A) end.
Definition v_query F (E : tm -> tm) (q : Query) : Query :=
  match q with inl s => inl (v_stage F s) | inr p => inr (E p) end.
Definition v_ctx F (E : tm -> tm) C :=
  mkContext (mkLayer [] (next_free (stages C)) (map (v_decl F) (local_decls (stages C))))
    (mkLayer (map (fun kv => (fst kv,E (snd kv))) (free_decls (terms C)))
      (next_free (terms C)) (map E (local_decls (terms C)))).

Record FreeStageOpLaws (F : D -> ord_w2) (E : tm -> tm) : Prop := {
  fs_leaf : forall h, E (Node [] h) = Node [] (v_coord F h);
  fs_prepend : forall c M, E (c|>>M) = with_args (map E (args c)) c |>> E M;
  fs_lift : forall M a k c, E (lift a k c M) = lift a k c (E M);
  fs_sub : forall a p M k, option_map E (sub a p k M) = sub a (E p) k (E M);
  fs_raw : forall M, raw_wf M -> raw_wf (E M);
  fs_step : forall M N, Step M N -> Step (E M) (E N)
}.

Lemma v_stage_lift F s amount cutoff :
  v_stage F (lift_stage amount cutoff s) = lift_stage amount cutoff (v_stage F s).
Proof. destruct s as [[n|[x|i]] k]; reflexivity. Qed.
Lemma v_decl_lift F d amount cutoff :
  v_decl F (lift_decl amount cutoff d) = lift_decl amount cutoff (v_decl F d).
Proof.
  destruct d as [l u ls]; unfold v_decl,lift_decl; simpl.
  rewrite v_stage_lift,!map_map. f_equal; apply map_ext; intro s; apply v_stage_lift.
Qed.
Lemma v_eval F G B s : eval_stage G B (v_stage F s) = eval_stage F B s.
Proof. destruct s as [[n|[x|i]] k]; reflexivity. Qed.
Lemma v_sat F G B v d : sat_decl G B v (v_decl F d) <-> sat_decl F B v d.
Proof.
  destruct d as [l u ls]; unfold sat_decl,v_decl; simpl; rewrite v_eval, Forall_map.
  assert (E : Forall (fun x => ord_lt (eval_stage G B (v_stage F x)) v) ls <-> Forall (fun x => ord_lt (eval_stage F B x) v) ls).
  { rewrite !Forall_forall. split; intros H x Hx; specialize (H x Hx); [now rewrite v_eval in H|now rewrite v_eval]. }
  rewrite E; reflexivity.
Qed.
Lemma lookup_local_map_v {A B} (f : A -> B) l1 l2 L i :
  (forall v, f (l1 v) = l2 (f v)) ->
  lookup_local l2 (map f L) i = option_map f (lookup_local l1 L i).
Proof.
  revert i; induction L as [|x L IH]; intros [|i] H; simpl; try reflexivity.
  - now rewrite H.
  - rewrite (IH i H); destruct (lookup_local l1 L i); simpl; [now rewrite H|reflexivity].
Qed.
Lemma lookup_free_map_v {A B} (f : A -> B) L x :
  lookup_free (map (fun kv : D*A => (fst kv,f (snd kv))) L) x =
    option_map f (lookup_free L x).
Proof.
  induction L as [|[y a] L IH]; simpl; auto.
  destruct (d_eqb x y); auto.
Qed.
Lemma v_ctx_depth_stage F E C : depth_stage (v_ctx F E C) = depth_stage C.
Proof. unfold depth_stage,v_ctx; simpl; apply length_map. Qed.
Lemma v_ctx_depth_term F E C : depth_term (v_ctx F E C) = depth_term C.
Proof. unfold depth_term,v_ctx; simpl; apply length_map. Qed.
Lemma v_stage_wf F E C s :
  StageWf C s -> StageWf (v_ctx F E C) (v_stage F s).
Proof.
  unfold StageWf; intros [H _]; rewrite v_ctx_depth_stage.
  destruct s as [[n|[x|i]] k]; simpl in *; split; auto.
Qed.
Lemma v_decl_wf F E C d :
  StageDeclWf C d -> StageDeclWf (v_ctx F E C) (v_decl F d).
Proof.
  destruct d as [l u ls]; intros [Hu Hl]; split.
  - now apply v_stage_wf.
  - simpl; rewrite Forall_map; eapply Forall_impl; [|exact Hl]; intros s Hs; now apply v_stage_wf.
Qed.
Lemma v_valid_back F E C G B :
  FreeValid C F -> ValidStageVal (v_ctx F E C) G B -> ValidStageVal C F B.
Proof.
  intros Hf [_ Hl]; split; [exact Hf|].
  intros i d Hi Hd.
  specialize (Hl i (v_decl F d)).
  rewrite v_ctx_depth_stage in Hl.
  assert (Hlookup : lookup_local (lift_decl 1 0) (local_decls (stages (v_ctx F E C))) i = Some (v_decl F d)).
  { simpl local_decls. rewrite (lookup_local_map_v (v_decl F) (lift_decl 1 0) (lift_decl 1 0)).
    - now rewrite Hd.
    - intros v; apply v_decl_lift. }
  exact (proj1 (v_sat F G B (B i) d) (Hl Hi Hlookup)).
Qed.
Lemma v_inhabited F E C d :
  FreeValid C F -> Inhabited C d -> Inhabited (v_ctx F E C) (v_decl F d).
Proof.
  intros Hf [Hw Hinh]; split; [now apply v_decl_wf|].
  intros G B Hval.
  destruct (Hinh F B (v_valid_back _ _ _ _ _ Hf Hval)) as [v Hv].
  exists v; apply (proj2 (v_sat F G B v d)); exact Hv.
Qed.
Lemma v_stage_in F E C s d :
  FreeValid C F -> StageIn C s d -> StageIn (v_ctx F E C) (v_stage F s) (v_decl F d).
Proof.
  intros Hf [Hs [Hd Hsin]]; split; [now apply v_stage_wf|split; [now apply v_decl_wf|]].
  intros G B Hval; rewrite v_eval; apply (proj2 (v_sat F G B _ d)).
  apply Hsin; eauto using v_valid_back.
Qed.
Lemma v_stage_le F E C s t :
  FreeValid C F -> StageLe C s t -> StageLe (v_ctx F E C) (v_stage F s) (v_stage F t).
Proof.
  intros Hf [Hs [Ht Hle]]; split; [now apply v_stage_wf|split; [now apply v_stage_wf|]].
  intros G B Hval; rewrite !v_eval; apply Hle; eauto using v_valid_back.
Qed.
Lemma v_stage_lt F E C s t :
  FreeValid C F -> StageLt C s t -> StageLt (v_ctx F E C) (v_stage F s) (v_stage F t).
Proof.
  intros Hf [Hs [Ht Hlt]]; split; [now apply v_stage_wf|split; [now apply v_stage_wf|]].
  intros G B Hval; rewrite !v_eval; apply Hlt; eauto using v_valid_back.
Qed.

Lemma v_ctx_pad F E C rs rt :
  v_ctx F E (pad_ctx rs rt C) = pad_ctx rs rt (v_ctx F E C).
Proof. destruct C as [[sf sc sl] [tf tc tl]]; reflexivity. Qed.
Lemma v_ctx_emp F E sf tf : v_ctx F E (emp_ctx sf tf) = emp_ctx sf tf.
Proof. reflexivity. Qed.
Lemma v_ctx_push_stage F E C d :
  v_ctx F E (push_free (StageDomain d) C) = pad_ctx 1 0 (v_ctx F E C).
Proof.
  destruct C as [[sf sc sl] [tf [tc] tl]]; unfold v_ctx,push_free,pad_ctx,append_free,pad_layer,d_shift; simpl.
  now rewrite Z.add_0_r.
Qed.
Lemma v_ctx_push_term F E C A :
  v_ctx F E (push_free (TermDomain A) C) = push_free (TermDomain (E A)) (v_ctx F E C).
Proof. destruct C as [[sf sc sl] [tf tc tl]]; reflexivity. Qed.
Lemma v_ctx_proj F E C mode :
  v_ctx F E (project_ctx (Seal mode) C) = project_ctx (Seal mode) (v_ctx F E C).
Proof. destruct C as [[sf sc sl] [tf tc tl]],mode as [[s t]|]; try destruct s,t; reflexivity. Qed.

Section Mapping.
Variable F : D -> ord_w2.
Variable E : tm -> tm.
Variable laws : FreeStageOpLaws F E.

Lemma v_ctx_local C d :
  v_ctx F E (push_local d C) = push_local (v_domain F E d) (v_ctx F E C).
Proof.
  destruct C as [[sf sc sl] [tf tc tl]],d as [d|A]; [|reflexivity].
  unfold v_ctx,push_local,v_domain,append_local,map_local; simpl; rewrite !map_map.
  assert (H : map (fun x => E (lift Stage 1 0 x)) tl = map (fun x => lift Stage 1 0 (E x)) tl).
  { apply map_ext; intro x; exact (fs_lift F E laws x Stage 1 0). }
  now rewrite H.
Qed.
Lemma v_univ s : E (univ s) = univ (v_stage F s).
Proof. exact (fs_leaf F E laws (StageCoord Universe s)). Qed.
Lemma v_atom s : E (stage s) = stage (v_stage F s).
Proof. exact (fs_leaf F E laws (StageCoord Atom s)). Qed.
Lemma v_var v : E (var v) = var v.
Proof. exact (fs_leaf F E laws (TermCoord v)). Qed.
Lemma v_binder r d M :
  E (domain_cell r d |>> M) = domain_cell r (v_domain F E d) |>> E M.
Proof.
  rewrite (fs_prepend F E laws); destruct d as [[l u ls]|A]; [|reflexivity].
  unfold domain_cell,v_domain,v_decl,cell_stage; simpl.
  assert (H : map E (map stage ls) = map stage (map (v_stage F) ls)).
  { rewrite !map_map. apply map_ext; intro s; apply v_atom. }
  now rewrite v_atom,H.
Qed.
Lemma v_app a P M :
  E (cell_apply a P |>> M) = cell_apply a (E P) |>> E M.
Proof. rewrite (fs_prepend F E laws); reflexivity. Qed.
Lemma v_seal mode M : E (cell_seal mode |>> M) = cell_seal mode |>> E M.
Proof. rewrite (fs_prepend F E laws); reflexivity. Qed.
Lemma v_domain_axis d : domain_axis (v_domain F E d) = domain_axis d.
Proof. destruct d; reflexivity. Qed.
Lemma v_domain_delta d : domain_delta (v_domain F E d) = domain_delta d.
Proof. destruct d; reflexivity. Qed.

Lemma v_steps M N : Steps M N -> Steps (E M) (E N).
Proof. induction 1; eauto using steps_refl,steps_next,fs_step. Qed.
Lemma v_conv M N : Conv M N -> Conv (E M) (E N).
Proof.
  intros [HM [HN [w [Hw [Hmw Hnw]]]]]; split; [apply (fs_raw F E laws); exact HM|split; [apply (fs_raw F E laws); exact HN|]].
  exists (E w); split; [apply (fs_raw F E laws); exact Hw|split; now apply v_steps].
Qed.
Lemma v_cumul C A B : FreeValid C F -> Cumul C A B -> Cumul (v_ctx F E C) (E A) (E B).
Proof.
  intros Hf [H|[s [t [HC [HL HD]]]]].
  - left; now apply v_conv.
  - right; exists (v_stage F s),(v_stage F t); split; [rewrite <- v_univ; now apply v_conv|split; [now apply v_stage_le|rewrite <- v_univ; now apply v_conv]].
Qed.
Lemma v_lookup_local_term C i A :
  lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
  lookup_local (lift Term 1 0) (local_decls (terms (v_ctx F E C))) i = Some (E A).
Proof.
  intro H; simpl local_decls; rewrite (lookup_local_map_v E (lift Term 1 0) (lift Term 1 0)).
  - now rewrite H.
  - intros v; exact (fs_lift F E laws v Term 1 0).
Qed.
Lemma v_head C hd T : FreeValid C F -> HeadType C hd T -> HeadType (v_ctx F E C) (v_coord F hd) (E T).
Proof.
  intros Hf H; destruct hd as [[|] s|[x|i]]; simpl in *; try contradiction.
  - destruct H as [t [Ht ->]]; exists (v_stage F t); split; [now apply v_stage_lt|apply v_univ].
  - destruct H as [Hx Hlookup]; split; [exact Hx|].
    rewrite lookup_free_map_v,Hlookup; reflexivity.
  - now apply v_lookup_local_term.
Qed.
Lemma v_stage_check C d q :
  FreeValid C F -> StageCheck C d q -> StageCheck (v_ctx F E C) (v_decl F d) (v_query F E q).
Proof.
  intros Hf H; destruct q as [s|P]; simpl in *.
  - destruct H as [-> Hinh]; split; [reflexivity|now apply v_inhabited].
  - destruct H as [s [-> Hsin]]; exists (v_stage F s); split; [apply v_atom|now apply v_stage_in].
Qed.
Lemma v_query_subject A q : E (query_subject A q) = query_subject (E A) (v_query F E q).
Proof. destruct q; reflexivity. Qed.
Lemma v_query_type A q : E (query_type A q) = query_type (E A) (v_query F E q).
Proof. destruct q; simpl; [apply v_univ|reflexivity]. Qed.

Theorem free_stage_transport_mutual :
  (forall C, WfCtx C -> FreeValid C F -> WfCtx (v_ctx F E C)) /\
  (forall C d q, Check C d q -> FreeValid C F -> Check (v_ctx F E C) (v_domain F E d) (v_query F E q)) /\
  (forall C M T, HasType C M T -> FreeValid C F -> HasType (v_ctx F E C) (E M) (E T)).
Proof.
  apply typing_ind.
  - intros sf tf HF; apply ctx_emp.
  - intros C d s rs rt Hw IH HwS HwT Hd IHd HF.
    assert (HF0 : FreeValid C F) by (eapply free_valid_prefix; exact HF).
    destruct d as [d|A].
    + rewrite v_ctx_pad,v_ctx_push_stage,pad_ctx_assoc_native.
      apply pure_pad_wf; [now apply IH|now rewrite v_ctx_depth_stage|now rewrite v_ctx_depth_term].
    + rewrite v_ctx_pad,v_ctx_push_term.
      eapply ctx_free_pad with (s := v_stage F s); [now apply IH|now rewrite v_ctx_depth_stage|now rewrite v_ctx_depth_term|exact (IHd HF0)].
  - intros C d s Hw IH Hd IHd HF.
    assert (HF0 : FreeValid C F) by (now apply (proj1 (free_valid_local C d F))).
    rewrite v_ctx_local; eapply ctx_local with (s := v_stage F s); eauto.
  - intros C d q Hw IH Hd HF; apply check_stg; eauto using v_stage_check.
  - intros C A q HT IH HF; simpl v_domain; apply check_tm.
    rewrite <- v_query_subject,<- v_query_type; eauto.
  - intros C hd T Hw IH HT HF; rewrite (fs_leaf F E laws).
    apply h_head; eauto using v_head.
  - intros C d M B sd sc Hd IHd HB IHB HM IHM HF.
    rewrite !v_binder. eapply h_lam with (s_dom := v_stage F sd) (s_cod := v_stage F sc).
    + exact (IHd HF).
    + rewrite <- v_ctx_local,<- v_univ; apply IHB; now apply (proj2 (free_valid_local C d F)).
    + rewrite <- v_ctx_local; apply IHM; now apply (proj2 (free_valid_local C d F)).
  - intros C d B sd s Hd IHd Hle HB IHB HF.
    rewrite v_binder,v_univ; eapply h_pi with (s_dom := v_stage F sd).
    + exact (IHd HF).
    + now apply v_stage_le.
    + rewrite <- v_ctx_local,v_domain_delta,<- v_univ,<- (fs_lift F E laws).
      apply IHB; now apply (proj2 (free_valid_local C d F)).
  - intros C d P M B B' HM IHM Hd IHd HS HF.
    rewrite v_app,<- (v_domain_axis d).
    eapply h_elim with (B := E B).
    + rewrite <- v_binder; now apply IHM.
    + exact (IHd HF).
    + rewrite v_domain_axis,<- (fs_sub F E laws),HS; reflexivity.
  - intros C mode X T s Hw IH HT IHT HX IHX HF.
    rewrite v_seal; eapply h_seal with (s := v_stage F s).
    + now apply IH.
    + rewrite <- v_ctx_proj,<- v_univ; apply IHT; now apply free_valid_project.
    + rewrite <- v_ctx_proj; apply IHX; now apply free_valid_project.
  - intros C M A B s HM IHM Hc HB IHB HF.
    eapply ty_cumul with (A := E A) (s := v_stage F s).
    + now apply IHM.
    + now apply v_cumul.
    + rewrite <- v_univ; now apply IHB.
Qed.
Theorem free_stage_transport C M T :
  HasType C M T -> FreeValid C F -> HasType (v_ctx F E C) (E M) (E T).
Proof. exact (proj2 (proj2 free_stage_transport_mutual) C M T). Qed.
End Mapping.

From VTape Require Import NativeFreeStageEvaluation.

Theorem eval_free_stage_laws F : FreeStageOpLaws F (eval_free_stage F).
Proof.
  constructor.
  - intro h; reflexivity.
  - exact (eval_free_stage_prepend F).
  - exact (eval_free_stage_lift F).
  - intros a p M k; exact (eval_free_stage_sub F a p k M).
  - exact (eval_free_stage_raw_wf F).
  - exact (eval_free_stage_step F).
Qed.
Definition close_stage_context F := v_ctx F (eval_free_stage F).
Lemma close_stage_context_no_free F C :
  free_decls (stages (close_stage_context F C)) = [].
Proof. reflexivity. Qed.
Theorem eval_free_stage_typing_mutual F :
  (forall C, WfCtx C -> FreeValid C F -> WfCtx (close_stage_context F C)) /\
  (forall C d q, Check C d q -> FreeValid C F ->
    Check (close_stage_context F C) (eval_free_stage_domain F d) (v_query F (eval_free_stage F) q)) /\
  (forall C M T, HasType C M T -> FreeValid C F ->
    HasType (close_stage_context F C) (eval_free_stage F M) (eval_free_stage F T)).
Proof. exact (free_stage_transport_mutual F (eval_free_stage F) (eval_free_stage_laws F)). Qed.
Theorem eval_free_stage_typing F C M T :
  HasType C M T -> FreeValid C F ->
  HasType (close_stage_context F C) (eval_free_stage F M) (eval_free_stage F T).
Proof. exact (proj2 (proj2 (eval_free_stage_typing_mutual F)) C M T). Qed.
Theorem eval_free_stage_typing_exists C M T :
  HasType C M T ->
  exists F, FreeValid C F /\ free_decls (stages (close_stage_context F C)) = [] /\
    HasType (close_stage_context F C) (eval_free_stage F M) (eval_free_stage F T).
Proof.
  intro HT.
  destruct (wfctx_stage_val_inhabited _ (typing_context_wf _ _ _ HT)) as [F [B HV]].
  exists F; split; [exact (free_valid_intro _ _ _ HV)|split; [reflexivity|]].
  apply eval_free_stage_typing; [exact HT|exact (free_valid_intro _ _ _ HV)].
Qed.

