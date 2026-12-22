(** Insertion into the local stage layer. Its semantic side condition is
    transported by restricting valuations along the inserted index. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityShapes
  NativeCanonicityProgress NativeTypingScope NativeTypingScopeTransfer NativeStageValuation
  Internal.ReductionTransport Internal.OperationTransport Internal.TapeEncoding Internal.EncodingEquivalence
  NativeTermWeakening.
From VTape Require Internal.TapeScope Internal.TapeConfluence Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := prepend (at level 60, right associativity).

Inductive StageInsert : nat -> list StageDecl -> list StageDecl -> Prop :=
| si_here D L : StageInsert 0 L (D::L)
| si_under k D L L' : StageInsert k L L' ->
    StageInsert (S k) (D::L) (lift_decl 1 k D::L').

Record StageWeak (k : nat) (C C' : Context) : Prop := {
  sw_stage_free : free_decls (stages C)=free_decls (stages C');
  sw_stage_cursor : next_free (stages C)=next_free (stages C');
  sw_stage_local : StageInsert k (local_decls (stages C)) (local_decls (stages C'));
  sw_term_free : free_decls (terms C)=free_decls (terms C');
  sw_term_cursor : next_free (terms C)=next_free (terms C');
  sw_term_local : local_decls (terms C')=map (lift Stage 1 k) (local_decls (terms C))
}.
Definition lift_stage_domain k d :=
  match d with StageDomain D => StageDomain (lift_decl 1 k D)
  | TermDomain A => TermDomain (lift Stage 1 k A) end.
Definition lift_stage_query k (q : Query) :=
  match q with inl s => inl (lift_stage 1 k s) | inr P => inr (lift Stage 1 k P) end.

Lemma native_stage_lift_comm t k :
  lift Stage 1 0 (lift Stage 1 k t)=lift Stage 1 (S k) (lift Stage 1 0 t).
Proof.
  assert (E : erase (lift Stage 1 0 (lift Stage 1 k t)) =
      erase (lift Stage 1 (S k) (lift Stage 1 0 t))).
  { rewrite !native_lift_erase; cbn [axis_num]. replace (S k) with (k+1) by lia.
    apply TapeScope.lift_lift_comm; lia. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.
Lemma stage_lift_comm s k :
  lift_stage 1 0 (lift_stage 1 k s)=lift_stage 1 (S k) (lift_stage 1 0 s).
Proof.
  assert (E : univ (lift_stage 1 0 (lift_stage 1 k s)) = univ (lift_stage 1 (S k) (lift_stage 1 0 s))).
  { exact (native_stage_lift_comm (univ s) k). }
  unfold univ in E. congruence.
Qed.
Lemma decl_lift_comm D k :
  lift_decl 1 0 (lift_decl 1 k D)=lift_decl 1 (S k) (lift_decl 1 0 D).
Proof.
  destruct D as [lim u ls]. unfold lift_decl; cbn [limiting upper lowers].
  rewrite stage_lift_comm, !map_map. f_equal. apply map_ext; intro s; apply stage_lift_comm.
Qed.
Lemma lift_stage_scope_id t a fs m ft n k :
  scoped a (depth4 fs m ft n) t=true -> m<=k -> lift Stage 1 k t=t.
Proof.
  intros H Hk.
  assert (E : erase (lift Stage 1 k t)=erase t).
  { rewrite native_lift_erase; cbn [axis_num].
    apply (TapeScope.lift_2_scoped_id (erase t) (sort_num a) fs m ft n 1 k).
    - exact (proj1 (native_scoped_equiv t a (depth4 fs m ft n)) H).
    - exact Hk. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.

Lemma stage_insert_length k L L' : StageInsert k L L' -> length L'=S (length L).
Proof. induction 1; simpl; congruence. Qed.
Lemma stageweak_depth k C C' : StageWeak k C C' -> depth_stage C'=S (depth_stage C).
Proof. intro H. exact (stage_insert_length _ _ _ (sw_stage_local _ _ _ H)). Qed.
Lemma stage_insert_lookup k L L' :
  StageInsert k L L' -> forall i D, lookup_local (lift_decl 1 0) L i=Some D ->
  lookup_local (lift_decl 1 0) L' (weak_index k i)=Some (lift_decl 1 k D).
Proof.
  induction 1 as [A L|k B L L' H IH]; intros i T E.
  - unfold weak_index; simpl; replace (i+1) with (S i) by lia; simpl; now rewrite E.
  - destruct i as [|i].
    + simpl in E; inversion E; subst T.
      cbn [weak_index Nat.leb lookup_local option_map]. now rewrite decl_lift_comm.
    + cbn [lookup_local] in E. rewrite weak_index_succ; cbn [lookup_local].
      destruct (lookup_local (lift_decl 1 0) L i) as [A|] eqn:EA; try discriminate.
      inversion E; subst T.
      rewrite (IH i A EA); cbn [option_map]. now rewrite decl_lift_comm.
Qed.
Lemma lift_term0_stage_comm k t :
  lift Term 1 0 (lift Stage 1 k t)=lift Stage 1 k (lift Term 1 0 t).
Proof.
  assert (E : erase (lift Term 1 0 (lift Stage 1 k t)) =
      erase (lift Stage 1 k (lift Term 1 0 t))).
  { rewrite !native_lift_erase; apply TapeScope.lift_comm_axes; discriminate. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.
Lemma lookup_map_stage k L i :
  lookup_local (lift Term 1 0) (map (lift Stage 1 k) L) i =
  option_map (lift Stage 1 k) (lookup_local (lift Term 1 0) L i).
Proof.
  revert i; induction L as [|A L IH]; intros [|i]; simpl; auto.
  - now rewrite lift_term0_stage_comm.
  - rewrite IH. destruct (lookup_local (lift Term 1 0) L i); simpl; auto.
    now rewrite lift_term0_stage_comm.
Qed.

Lemma stageweak_here C D : StageWeak 0 C (push_local (StageDomain D) C).
Proof. constructor; simpl; auto; constructor. Qed.
Lemma stageweak_push k C C' d : StageWeak k C C' ->
  StageWeak (k+domain_delta d) (push_local d C) (push_local (lift_stage_domain k d) C').
Proof.
  intros [Hsf Hsc Hsl Htf Htc Htl]. destruct d; simpl.
  - replace (k+1) with (S k) by lia.
    constructor; simpl; auto; try now constructor.
    rewrite Htl, !map_map. apply map_ext; intro M; apply native_stage_lift_comm.
  - rewrite Nat.add_0_r. constructor; simpl; auto. now rewrite Htl.
Qed.
Lemma stageweak_project_keep k C C' mode : StageWeak k C C' ->
  seal_mask mode (Local Stage)=true ->
  StageWeak k (project_ctx (Seal mode) C) (project_ctx (Seal mode) C').
Proof.
  intros [Hsf Hsc Hsl Htf Htc Htl] H.
  destruct mode as [[s t]|]; try discriminate; destruct s,t; try discriminate;
  constructor; simpl in *; try congruence; try reflexivity.
Qed.
Lemma stageweak_project_drop k C C' mode : StageWeak k C C' ->
  seal_mask mode (Local Stage)=false ->
  project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Proof.
  destruct C as [[sf sc sl] [tf tc tl]],C' as [[sf' sc' sl'] [tf' tc' tl']].
  intros [Hsf Hsc Hsl Htf Htc Htl]; cbn in *; subst sf' sc' tf' tc'.
  destruct mode as [[s t]|]; try destruct s,t; intro E; try discriminate; reflexivity.
Qed.

Lemma eval_stage_weak k F B s :
  eval_stage F B (lift_stage 1 k s) =
  eval_stage F (fun i=>B (weak_index k i)) s.
Proof. destruct s as [[n|[x|i]] off]; reflexivity. Qed.
Lemma sat_decl_weak k F B v D :
  sat_decl F B v (lift_decl 1 k D) <->
  sat_decl F (fun i=>B (weak_index k i)) v D.
Proof.
  destruct D as [lim u ls]. unfold lift_decl,sat_decl; cbn [limiting upper lowers].
  rewrite eval_stage_weak, Forall_map.
  assert (E : Forall (fun x=>ord_lt (eval_stage F B (lift_stage 1 k x)) v) ls <->
    Forall (fun x=>ord_lt (eval_stage F (fun i=>B (weak_index k i)) x) v) ls).
  { rewrite !Forall_forall; split; intros H s Hs; specialize (H s Hs); rewrite eval_stage_weak in *; exact H. }
  rewrite E; tauto.
Qed.
Lemma valid_stage_weak_pullback k C C' F B :
  StageWeak k C C' -> ValidStageVal C' F B ->
  ValidStageVal C F (fun i=>B (weak_index k i)).
Proof.
  intros HW [Hfree Hlocal]. split.
  - intros x D Hx E. eapply Hfree.
    + now rewrite <- (sw_stage_cursor _ _ _ HW).
    + now rewrite <- (sw_stage_free _ _ _ HW).
  - intros i D Hi E.
    apply (proj1 (sat_decl_weak k F B (B (weak_index k i)) D)).
    eapply Hlocal.
    + rewrite (stageweak_depth _ _ _ HW). unfold weak_index; destruct (k <=? i); lia.
    + exact (stage_insert_lookup _ _ _ (sw_stage_local _ _ _ HW) _ _ E).
Qed.

Lemma stage_wf_stageweak k C C' s : StageWeak k C C' ->
  StageWf C s -> StageWf C' (lift_stage 1 k s).
Proof.
  intros HW [Hs Hfree]; destruct s as [[n|[x|i]] off]; simpl in *; try (split; auto).
  - destruct Hfree as [D [Hlt E]]. exists D; split.
    + now rewrite <- (sw_stage_cursor _ _ _ HW).
    + now rewrite <- (sw_stage_free _ _ _ HW).
  - change ((i <? depth_stage C)=true) in Hs.
    change (((if k <=? i then i+1 else i) <? depth_stage C')=true).
    rewrite (stageweak_depth _ _ _ HW). apply Nat.ltb_lt in Hs. apply Nat.ltb_lt. destruct (k <=? i); lia.
Qed.
Lemma stage_decl_wf_stageweak k C C' D : StageWeak k C C' ->
  StageDeclWf C D -> StageDeclWf C' (lift_decl 1 k D).
Proof.
  intros HW [Hu Hl]; destruct D as [lim u ls]; unfold StageDeclWf; cbn [lift_decl upper lowers] in *; split.
  - eapply stage_wf_stageweak; eauto.
  - rewrite Forall_map. eapply Forall_impl; [|exact Hl]; intros; eapply stage_wf_stageweak; eauto.
Qed.
Lemma inhabited_stageweak k C C' D : StageWeak k C C' ->
  Inhabited C D -> Inhabited C' (lift_decl 1 k D).
Proof.
  intros HW [HD Hinh]; split; [eauto using stage_decl_wf_stageweak|].
  intros F B HV. destruct (Hinh F (fun i=>B (weak_index k i)) (valid_stage_weak_pullback _ _ _ _ _ HW HV)) as [v Hv].
  exists v; now apply sat_decl_weak.
Qed.
Lemma stage_in_stageweak k C C' s D : StageWeak k C C' ->
  StageIn C s D -> StageIn C' (lift_stage 1 k s) (lift_decl 1 k D).
Proof.
  intros HW [Hs [HD Hsat]]; split; [eauto using stage_wf_stageweak|split; [eauto using stage_decl_wf_stageweak|]].
  intros F B HV. rewrite eval_stage_weak,sat_decl_weak.
  exact (Hsat F (fun i=>B (weak_index k i)) (valid_stage_weak_pullback _ _ _ _ _ HW HV)).
Qed.
Lemma stage_le_stageweak k C C' s t : StageWeak k C C' ->
  StageLe C s t -> StageLe C' (lift_stage 1 k s) (lift_stage 1 k t).
Proof.
  intros HW [Hs [Ht Hle]]; split; [eauto using stage_wf_stageweak|split; [eauto using stage_wf_stageweak|]].
  intros F B HV; rewrite !eval_stage_weak.
  exact (Hle F (fun i=>B (weak_index k i)) (valid_stage_weak_pullback _ _ _ _ _ HW HV)).
Qed.
Lemma stage_lt_stageweak k C C' s t : StageWeak k C C' ->
  StageLt C s t -> StageLt C' (lift_stage 1 k s) (lift_stage 1 k t).
Proof.
  intros HW [Hs [Ht Hlt]]; split; [eauto using stage_wf_stageweak|split; [eauto using stage_wf_stageweak|]].
  intros F B HV; rewrite !eval_stage_weak.
  exact (Hlt F (fun i=>B (weak_index k i)) (valid_stage_weak_pullback _ _ _ _ _ HW HV)).
Qed.
Lemma stage_check_stageweak k C C' D q : StageWeak k C C' ->
  StageCheck C D q -> StageCheck C' (lift_decl 1 k D) (lift_stage_query k q).
Proof.
  intros HW. destruct q as [s|P]; simpl.
  - intros [-> H]. split; [reflexivity|exact (inhabited_stageweak k C C' D HW H)].
  - intros [s [-> H]]. exists (lift_stage 1 k s); split; [reflexivity|exact (stage_in_stageweak k C C' s D HW H)].
Qed.

From VTape Require Import NativeContextProjection.
Lemma lift_stage_domain_cell k d r M :
  lift Stage 1 k (domain_cell r d |>> M)=
  domain_cell r (lift_stage_domain k d) |>> lift Stage 1 (k+domain_delta d) M.
Proof.
  rewrite lift_prepend_native. destruct d as [[lim up lows]|A]; simpl.
  - unfold cell_stage,with_args; simpl. rewrite !map_map. reflexivity.
  - reflexivity.
Qed.
Lemma lift_stage_apply k a p M :
  lift Stage 1 k (cell_apply a p |>> M)=cell_apply a (lift Stage 1 k p) |>> lift Stage 1 k M.
Proof. rewrite lift_prepend_native; destruct a; simpl; rewrite Nat.add_0_r; reflexivity. Qed.
Lemma lift_stage_seal k mode M :
  lift Stage 1 k (cell_seal mode |>> M)=cell_seal mode |>>
  (if seal_mask mode (Local Stage) then lift Stage 1 k M else M).
Proof. rewrite lift_prepend_native; simpl; rewrite Nat.add_0_r; reflexivity. Qed.
Lemma lift_stage_delta_univ k d s :
  lift Stage 1 (k+domain_delta d) (lift Stage (domain_delta d) 0 (univ s)) =
  lift Stage (domain_delta d) 0 (univ (lift_stage 1 k s)).
Proof.
  destruct d; cbn [domain_delta].
  - replace (k+1) with (S k) by lia. symmetry. exact (native_stage_lift_comm (univ s) k).
  - rewrite Nat.add_0_r.
    assert (E : forall t, lift Stage 0 0 t=t).
    { intro t. assert (He : erase (lift Stage 0 0 t)=erase t) by (rewrite native_lift_erase; apply TapeScope.lift_zero).
      apply (f_equal read) in He; now rewrite !read_erase in He. }
    rewrite !E; reflexivity.
Qed.
Lemma lift_stage_sub_legacy a p B U k :
  structuralb B=true -> sub a p 0 B=Some U ->
  sub a (lift Stage 1 k p) 0 (lift Stage 1 (k + bit (axis_eqb a Stage)) B)=Some(lift Stage 1 k U).
Proof.
  intros HB HU.
  rewrite sub_reference in HU |- *.
  apply ReductionBridge.sub_erase in HU as [HUw EU].
  apply ReductionBridge.sub_erase; split; [now apply lift_structural_native|].
  rewrite !native_lift_erase, EU; apply structural_equiv in HB.
  destruct a; cbn [ReductionBridge.axis_num axis_num axis_eqb bit].
  - rewrite !TapeScope.sub_2_eq. replace (k+1) with (S k) by lia.
    pose proof (TapeScope.lift_sub_at_2_ge (erase p) (erase B) HB 1 k 0 0 (Nat.le_0_l _)) as H.
    now rewrite Nat.sub_0_r in H.
  - rewrite !TapeScope.sub_4_eq. rewrite Nat.add_0_r.
    pose proof (TapeScope.lift_2_sub_at_4_ge (erase p) (erase B) HB 1 k 0 0 (Nat.le_0_l _)) as H.
    now rewrite Nat.sub_0_r in H.
Qed.

From VTape Require Import NativeScopeOperations.
Lemma native_raw_lift_stage k M : raw_wf M -> raw_wf (lift Stage 1 k M).
Proof.
 intros [m [n HM]]. exists (m+1),n. now apply native_lift_stage_scope_direct.
Qed.
Lemma native_step_lift_stage k M N : Step M N -> Step (lift Stage 1 k M) (lift Stage 1 k N).
Proof.
  intro H; apply native_step_equiv in H; apply native_step_equiv.
  rewrite !native_lift_erase; apply TapeConfluence.pstep_lift; auto.
Qed.
Lemma native_steps_lift_stage k M N : Steps M N -> Steps (lift Stage 1 k M) (lift Stage 1 k N).
Proof. induction 1; eauto using steps_refl,steps_next,native_step_lift_stage. Qed.
Lemma native_conv_lift_stage k M N : Conv M N -> Conv (lift Stage 1 k M) (lift Stage 1 k N).
Proof.
  intros [HM [HN [W [HW [HMW HNW]]]]].
  repeat split; auto using native_raw_lift_stage. exists (lift Stage 1 k W).
  repeat split; auto using native_raw_lift_stage,native_steps_lift_stage.
Qed.
Lemma native_cumul_lift_stage k C C' M N :
  StageWeak k C C' -> Cumul C M N ->
  Cumul C' (lift Stage 1 k M) (lift Stage 1 k N).
Proof.
  intros E [H|[s [t [Hs [Hle Ht]]]]]; [left; now apply native_conv_lift_stage|].
  right; exists (lift_stage 1 k s),(lift_stage 1 k t).
  split; [exact (native_conv_lift_stage k _ _ Hs)|].
  split; [exact (stage_le_stageweak _ _ _ _ _ E Hle)|exact (native_conv_lift_stage k _ _ Ht)].
Qed.

Lemma stage_weak_free_type C x T k :
  WfCtx C -> lookup_free (free_decls (terms C)) x=Some T ->
  lift Stage 1 k T=T.
Proof.
  intros HW E.
  pose proof (proj1 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped
    native_sub_stage_scoped native_sub_term_scoped) C HW) as [HF _].
  pose proof (lookup_free_Forall (fun z => scoped Term (depth4 (fs C) 0 (ft C) 0) z=true) _ _ _ HF E) as HS.
  eapply lift_stage_scope_id; [exact HS|lia].
Qed.
Lemma stage_weak_head k C C' hd T :
  StageWeak k C C' -> WfCtx C -> WfCtx C' -> HeadType C hd T ->
  HasType C' (lift Stage 1 k (Node [] hd)) (lift Stage 1 k T).
Proof.
  intros E HC HC' HT. destruct hd as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [Hlt ->]].
    change (HasType C' (univ (lift_stage 1 k s)) (univ (lift_stage 1 k t))).
    apply h_head; [exact HC'|]. simpl; exists (lift_stage 1 k t); split; [|reflexivity].
    exact (stage_lt_stageweak _ _ _ _ _ E Hlt).
  - destruct HT as [Hlt HL]. rewrite (stage_weak_free_type _ _ _ k HC HL).
    change (HasType C' (var (FVar x)) T). apply h_head; [exact HC'|].
    simpl; rewrite <- (sw_term_cursor _ _ _ E), <- (sw_term_free _ _ _ E); auto.
  - change (HasType C' (var (BVar i)) (lift Stage 1 k T)).
    apply h_head; [exact HC'|]. simpl.
    rewrite (sw_term_local _ _ _ E), lookup_map_stage, HT; reflexivity.
Qed.
Lemma projected_type_lift_stage C mode T s k :
  seal_mask mode (Local Stage)=false ->
  HasType (project_ctx (Seal mode) C) T (univ s) -> lift Stage 1 k T=T.
Proof.
  intros Hmask HT. apply native_typing_scope in HT as [_ [HS _]].
  assert (E : depth_stage (project_ctx (Seal mode) C)=0).
  { destruct mode as [[u v]|]; try destruct u,v; try discriminate; reflexivity. }
  unfold cdepth in HS. rewrite E in HS. eapply lift_stage_scope_id; [exact HS|lia].
Qed.
Lemma stageweak_domain_axis k d : domain_axis (lift_stage_domain k d)=domain_axis d.
Proof. destruct d; reflexivity. Qed.
Lemma stageweak_domain_delta k d : domain_delta (lift_stage_domain k d)=domain_delta d.
Proof. destruct d; reflexivity. Qed.
Lemma stage_delta_axis d : domain_delta d = bit (axis_eqb (domain_axis d) Stage).
Proof. destruct d; reflexivity. Qed.

Theorem stage_weakening_mutual :
  (forall C, WfCtx C -> True) /\
  (forall C d q, Check C d q -> forall C' k, StageWeak k C C' -> WfCtx C' ->
    Check C' (lift_stage_domain k d) (lift_stage_query k q)) /\
  (forall C M T, HasType C M T -> forall C' k, StageWeak k C C' -> WfCtx C' ->
    HasType C' (lift Stage 1 k M) (lift Stage 1 k T)).
Proof.
  apply typing_ind; try (intros; exact I).
  - intros C d q HC IH HQ C' k Hweak HC'.
    apply check_stg; [exact HC'|exact (stage_check_stageweak _ _ _ _ _ Hweak HQ)].
  - intros C A q H IH C' k Hweak HC'. destruct q; simpl in *.
    + apply check_tm; exact (IH C' k Hweak HC').
    + apply check_tm; exact (IH C' k Hweak HC').
  - intros C hd T HC IH HT C' k Hweak HC'. eapply stage_weak_head; eauto.
  - intros C d M B sd sc Hd IHd HB IHB HM IHM C' k Hweak HC'.
    rewrite !lift_stage_domain_cell.
    assert (Hd' : Check C' (lift_stage_domain k d) (inl (lift_stage 1 k sd))) by exact (IHd C' k Hweak HC').
    assert (HC'' : WfCtx (push_local (lift_stage_domain k d) C')) by (eapply ctx_local; eauto).
    pose proof (stageweak_push k C C' d Hweak) as Hpush.
    eapply h_lam; [exact Hd'|exact (IHB _ _ Hpush HC'')|exact (IHM _ _ Hpush HC'')].
  - intros C d B sd s Hd IHd Hle HB IHB C' k Hweak HC'.
    rewrite lift_stage_domain_cell.
    assert (Hd' : Check C' (lift_stage_domain k d) (inl (lift_stage 1 k sd))) by exact (IHd C' k Hweak HC').
    assert (HC'' : WfCtx (push_local (lift_stage_domain k d) C')) by (eapply ctx_local; eauto).
    pose proof (stageweak_push k C C' d Hweak) as Hpush.
    change (HasType C' (domain_cell Pi (lift_stage_domain k d) |>> lift Stage 1 (k+domain_delta d) B) (univ (lift_stage 1 k s))).
    eapply h_pi; [exact Hd'|exact (stage_le_stageweak _ _ _ _ _ Hweak Hle)|].
    rewrite stageweak_domain_delta, <- lift_stage_delta_univ. exact (IHB _ _ Hpush HC'').
  - intros C d P M B B' HM IHM Hd IHd Es C' k Hweak HC'.
    rewrite lift_stage_apply.
    pose proof (IHM C' k Hweak HC') as HM'. rewrite lift_stage_domain_cell in HM'.
    pose proof (IHd C' k Hweak HC') as Hd'.
    assert (HBstr : structuralb B=true).
    { pose proof (proj2 (native_typing_raw_wf _ _ _ HM)) as H.
      apply raw_wf_structural in H; rewrite structuralb_prepend in H; now apply andb_true_iff in H as [_ H]. }
    pose proof (lift_stage_sub_legacy (domain_axis d) P B B' k HBstr Es) as E.
    rewrite <- stage_delta_axis in E. rewrite <- (stageweak_domain_axis k d) in E.
    rewrite <- (stageweak_domain_axis k d).
    eapply h_elim; [exact HM'|exact Hd'|exact E].
  - intros C mode E T s HC IH HT IHT HE IHE C' k Hweak HC'.
    rewrite lift_stage_seal. destruct (seal_mask mode (Local Stage)) eqn:Hkeep.
    + pose proof (stageweak_project_keep _ _ _ _ Hweak Hkeep) as HP.
      pose proof (native_project_wf _ HC' mode) as HWp.
      eapply h_seal; [exact HC'|exact (IHT _ _ HP HWp)|exact (IHE _ _ HP HWp)].
    + rewrite (projected_type_lift_stage C mode T s k Hkeep HT).
      pose proof (stageweak_project_drop _ _ _ _ Hweak Hkeep) as Hproj.
      eapply h_seal; [exact HC'|rewrite <- Hproj; exact HT|rewrite <- Hproj; exact HE].
  - intros C M A B s HM IHM HC HB IHB C' k Hweak HC'.
    eapply ty_cumul; [exact (IHM C' k Hweak HC')|eapply native_cumul_lift_stage; eauto|exact (IHB C' k Hweak HC')].
Qed.

Theorem native_stage_weakening C M T k C' :
  HasType C M T -> StageWeak k C C' -> WfCtx C' ->
  HasType C' (lift Stage 1 k M) (lift Stage 1 k T).
Proof. exact (fun H => proj2 (proj2 stage_weakening_mutual) C M T H C' k). Qed.
Theorem native_stage_weakening_here C M T D s :
  HasType C M T -> Check C (StageDomain D) (inl s) ->
  HasType (push_local (StageDomain D) C) (lift Stage 1 0 M) (lift Stage 1 0 T).
Proof.
  intros HT HC. eapply native_stage_weakening; [exact HT|apply stageweak_here|].
  eapply ctx_local; [eapply typing_context_wf; eauto|exact HC].
Qed.
