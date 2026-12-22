(** Weakening by insertion into the local term layer, at arbitrary depth. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityShapes
  NativeCanonicityProgress NativeTypingScope NativeTypingScopeTransfer NativeStageValuation
  Internal.ReductionTransport Internal.OperationTransport Internal.TapeEncoding Internal.EncodingEquivalence.
From VTape Require Internal.TapeScope Internal.TapeConfluence Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := prepend (at level 60, right associativity).

Inductive TermInsert : nat -> list tm -> list tm -> Prop :=
| ti_here A L : TermInsert 0 L (A::L)
| ti_under k B L L' : TermInsert k L L' ->
    TermInsert (S k) (B::L) (lift Term 1 k B::L').

Record TermWeak (k : nat) (C C' : Context) : Prop := {
  tw_stages : stages C = stages C';
  tw_free : free_decls (terms C) = free_decls (terms C');
  tw_cursor : next_free (terms C) = next_free (terms C');
  tw_local : TermInsert k (local_decls (terms C)) (local_decls (terms C'))
}.
Definition term_delta d := match d with StageDomain _ => 0 | TermDomain _ => 1 end.
Definition lift_term_domain k d :=
  match d with StageDomain D => StageDomain D | TermDomain A => TermDomain (lift Term 1 k A) end.
Definition lift_term_query k (q : Query) :=
  match q with inl s => inl s | inr p => inr (lift Term 1 k p) end.
Definition weak_index k i := if Nat.leb k i then i+1 else i.

Lemma native_term_lift_comm t k :
  lift Term 1 0 (lift Term 1 k t) = lift Term 1 (S k) (lift Term 1 0 t).
Proof.
  assert (E : erase (lift Term 1 0 (lift Term 1 k t)) =
      erase (lift Term 1 (S k) (lift Term 1 0 t))).
  { rewrite !native_lift_erase; cbn [axis_num]. replace (S k) with (k+1) by lia.
    apply TapeScope.lift_lift_comm; lia. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.
Lemma native_stage_term_lift_comm t k :
  lift Stage 1 0 (lift Term 1 k t) = lift Term 1 k (lift Stage 1 0 t).
Proof.
  assert (E : erase (lift Stage 1 0 (lift Term 1 k t)) =
      erase (lift Term 1 k (lift Stage 1 0 t))).
  { rewrite !native_lift_erase; apply TapeScope.lift_comm_axes; discriminate. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.
Lemma lift_term_scope_id t a fs m ft n k :
  scoped a (depth4 fs m ft n) t=true -> n<=k -> lift Term 1 k t=t.
Proof.
  intros H Hk.
  assert (E : erase (lift Term 1 k t)=erase t).
  { rewrite native_lift_erase; cbn [axis_num].
    apply (TapeScope.lift_4_scoped_id (erase t) (sort_num a) fs m ft n 1 k).
    - exact (proj1 (native_scoped_equiv t a (depth4 fs m ft n)) H).
    - exact Hk. }
  apply (f_equal read) in E; now rewrite !read_erase in E.
Qed.

Lemma weak_index_succ k i : weak_index (S k) (S i) = S (weak_index k i).
Proof. unfold weak_index; simpl; destruct (k <=? i); lia. Qed.
Lemma term_insert_lookup k L L' :
  TermInsert k L L' ->
  forall i T, lookup_local (lift Term 1 0) L i=Some T ->
  lookup_local (lift Term 1 0) L' (weak_index k i)=Some (lift Term 1 k T).
Proof.
  induction 1 as [A L|k B L L' H IH]; intros i T E.
  - unfold weak_index; simpl; replace (i+1) with (S i) by lia; simpl; now rewrite E.
  - destruct i as [|i].
    + simpl in E. inversion E; subst T.
      cbn [weak_index Nat.leb lookup_local option_map].
      now rewrite native_term_lift_comm.
    + cbn [lookup_local] in E. rewrite weak_index_succ; cbn [lookup_local].
      destruct (lookup_local (lift Term 1 0) L i) as [A|] eqn:EA; try discriminate.
      inversion E; subst T. rewrite (IH i A EA); cbn [option_map].
      now rewrite native_term_lift_comm.
Qed.
Lemma term_insert_map_stage k L L' :
  TermInsert k L L' ->
  TermInsert k (map (lift Stage 1 0) L) (map (lift Stage 1 0) L').
Proof.
  induction 1; simpl; [constructor|].
  rewrite native_stage_term_lift_comm; now constructor.
Qed.
Lemma termweak_here C A : TermWeak 0 C (push_local (TermDomain A) C).
Proof. constructor; simpl; auto; constructor. Qed.
Lemma termweak_push k C C' d : TermWeak k C C' ->
  TermWeak (k+term_delta d) (push_local d C) (push_local (lift_term_domain k d) C').
Proof.
  intros [Hs Hf Hc Hl]. destruct d; simpl.
  - rewrite Nat.add_0_r. constructor; simpl; try congruence.
    apply term_insert_map_stage; exact Hl.
  - replace (k+1) with (S k) by lia. constructor; simpl; auto.
    now constructor.
Qed.
Lemma termweak_project k C C' mode : TermWeak k C C' ->
  project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Proof.
  destruct C as [ss [tf tc tl]],C' as [ss' [tf' tc' tl']].
  intros [Es Ef Ec El]; cbn in Es,Ef,Ec; subst ss' tf' tc'.
  destruct mode as [[s t]|]; try destruct s,t; reflexivity.
Qed.

Lemma stage_wf_termweak k C C' s : TermWeak k C C' -> StageWf C s <-> StageWf C' s.
Proof. destruct C,C'; intros [E _ _ _]; cbn in E; subst; reflexivity. Qed.
Lemma stage_le_termweak k C C' s t : TermWeak k C C' -> StageLe C s t <-> StageLe C' s t.
Proof. destruct C,C'; intros [E _ _ _]; cbn in E; subst; reflexivity. Qed.
Lemma stage_lt_termweak k C C' s t : TermWeak k C C' -> StageLt C s t <-> StageLt C' s t.
Proof. destruct C,C'; intros [E _ _ _]; cbn in E; subst; reflexivity. Qed.
Lemma stage_check_termweak k C C' d q : TermWeak k C C' -> StageCheck C d q <-> StageCheck C' d q.
Proof. destruct C,C'; intros [E _ _ _]; cbn in E; subst; reflexivity. Qed.
Lemma stage_check_lift_term k C d q :
  StageCheck C d q -> StageCheck C d (lift_term_query k q).
Proof. destruct q as [s|P]; simpl; auto. intros [s [-> H]]; exists s; auto. Qed.

Lemma lift_term_domain_cell k d r M :
  lift Term 1 k (domain_cell r d |>> M)=
  domain_cell r (lift_term_domain k d) |>> lift Term 1 (k+term_delta d) M.
Proof.
  rewrite lift_prepend_native. destruct d as [d|A]; simpl.
  - destruct d as [lim up lows]. simpl. rewrite map_map.
    assert (E : map (fun s=>lift Term 1 k (stage s)) lows=map stage lows).
    { apply map_ext; intro s; reflexivity. }
    rewrite E. reflexivity.
  - reflexivity.
Qed.
Lemma lift_term_apply k a p M :
  lift Term 1 k (cell_apply a p |>> M)=cell_apply a (lift Term 1 k p) |>> lift Term 1 k M.
Proof. rewrite lift_prepend_native; destruct a; simpl; rewrite Nat.add_0_r; reflexivity. Qed.
Lemma lift_term_seal k mode M :
  lift Term 1 k (cell_seal mode |>> M)=cell_seal mode |>> M.
Proof. rewrite lift_prepend_native. destruct mode as [[s t]|]; reflexivity. Qed.
Lemma lift_term_stage_lift_univ k n s :
  lift Term 1 k (lift Stage n 0 (univ s)) = lift Stage n 0 (univ s).
Proof. reflexivity. Qed.

Lemma lift_term_sub_legacy a p B U k :
  (match a with Stage => exists s, p=stage s | Term=>True end) ->
  structuralb B=true -> sub a p 0 B=Some U ->
  sub a (lift Term 1 k p) 0
    (lift Term 1 (k + bit (axis_eqb a Term)) B)=Some(lift Term 1 k U).
Proof.
  intros Hp HB HU.
  rewrite sub_reference in HU |- *.
  apply ReductionBridge.sub_erase in HU as [HUw EU].
  apply ReductionBridge.sub_erase; split; [now apply lift_structural_native|].
  rewrite !native_lift_erase, EU; apply structural_equiv in HB.
  destruct a; cbn [ReductionBridge.axis_num axis_num axis_eqb bit].
  - destruct Hp as [s ->].
    assert (H : exists m, O.H_scoped 1 1 m 0 0 (erase (stage s))=0).
    { destruct s as [[n|[x|i]] off]; [exists 0|exists 0|exists (S i)];
      apply (proj1 (native_scoped_equiv _ Stage (depth4 1 _ 0 0))); try reflexivity. change ((i <? S i)=true); apply Nat.ltb_lt; lia. }
    destruct H as [m H].
    rewrite Nat.add_0_r, !TapeScope.sub_2_eq.
    rewrite (TapeScope.lift_4_stage_id _ _ _ _ _ _ _ H).
    exact (TapeScope.lift_4_sub_at_2 _ 1 m _ H HB 1 k 0 0).
  - rewrite !TapeScope.sub_4_eq.
    replace (k+1) with (S k) by lia.
    pose proof (TapeScope.lift_sub_at_4_ge (erase p) (erase B) HB 1 k 0 0 (Nat.le_0_l _)) as H.
    now rewrite Nat.sub_0_r in H.
Qed.

From VTape Require Import NativeScopeOperations.
Lemma native_raw_lift_term k M : raw_wf M -> raw_wf (lift Term 1 k M).
Proof.
 intros [m [n HM]]. exists m,(n+1). now apply native_lift_term_scope_direct.
Qed.
Lemma native_step_lift_term k M N : Step M N -> Step (lift Term 1 k M) (lift Term 1 k N).
Proof.
  intro H; apply native_step_equiv in H; apply native_step_equiv.
  rewrite !native_lift_erase; apply TapeConfluence.pstep_lift; auto.
Qed.
Lemma native_steps_lift_term k M N : Steps M N -> Steps (lift Term 1 k M) (lift Term 1 k N).
Proof. induction 1; eauto using steps_refl,steps_next,native_step_lift_term. Qed.
Lemma native_conv_lift_term k M N : Conv M N -> Conv (lift Term 1 k M) (lift Term 1 k N).
Proof.
  intros [HM [HN [W [HW [HMW HNW]]]]].
  repeat split; auto using native_raw_lift_term. exists (lift Term 1 k W).
  repeat split; auto using native_raw_lift_term,native_steps_lift_term.
Qed.
Lemma native_cumul_lift_term k C C' M N :
  TermWeak k C C' -> Cumul C M N ->
  Cumul C' (lift Term 1 k M) (lift Term 1 k N).
Proof.
  intros E [H|[s [t [Hs [Hle Ht]]]]]; [left; now apply native_conv_lift_term|].
  right; exists s,t. split; [exact (native_conv_lift_term k _ _ Hs)|].
  split; [now apply (proj1 (stage_le_termweak _ _ _ _ _ E))|exact (native_conv_lift_term k _ _ Ht)].
Qed.

Lemma term_weak_free_type C x T k :
  WfCtx C -> lookup_free (free_decls (terms C)) x=Some T ->
  lift Term 1 k T=T.
Proof.
  intros HW E.
  pose proof (proj1 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped
    native_sub_stage_scoped native_sub_term_scoped) C HW) as [HF _].
  pose proof (lookup_free_Forall (fun z => scoped Term (depth4 (fs C) 0 (ft C) 0) z=true) _ _ _ HF E) as HS.
  eapply lift_term_scope_id; [exact HS|lia].
Qed.
Lemma term_weak_head k C C' hd T :
  TermWeak k C C' -> WfCtx C -> WfCtx C' -> HeadType C hd T ->
  HasType C' (lift Term 1 k (Node [] hd)) (lift Term 1 k T).
Proof.
  intros E HC HC' HT. destruct hd as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [Hlt ->]]; change (HasType C' (univ s) (univ t)).
    apply h_head; [exact HC'|]. simpl; exists t; split; [|reflexivity].
    now apply (proj1 (stage_lt_termweak _ _ _ _ _ E)).
  - destruct HT as [Hlt HL]. rewrite (term_weak_free_type _ _ _ k HC HL).
    change (HasType C' (var (FVar x)) T). apply h_head; [exact HC'|].
    simpl; rewrite <- (tw_cursor _ _ _ E), <- (tw_free _ _ _ E); auto.
  - change (HasType C' (var (BVar (weak_index k i))) (lift Term 1 k T)).
    apply h_head; [exact HC'|]. simpl.
    exact (term_insert_lookup _ _ _ (tw_local _ _ _ E) _ _ HT).
Qed.

Lemma projected_type_lift_term C mode T s k :
  HasType (project_ctx (Seal mode) C) T (univ s) -> lift Term 1 k T=T.
Proof.
  intro HT. apply native_typing_scope in HT as [_ [HS _]].
  assert (E : depth_term (project_ctx (Seal mode) C)=0) by (destruct mode as [[s' t]|]; reflexivity).
  unfold cdepth in HS. rewrite E in HS. eapply lift_term_scope_id; [exact HS|lia].
Qed.

Lemma termweak_check_context C d s : Check C d (inl s) -> WfCtx C.
Proof. intro H; inversion H; subst; eauto using typing_context_wf. Qed.
Lemma termweak_domain_axis k d : domain_axis (lift_term_domain k d)=domain_axis d.
Proof. destruct d; reflexivity. Qed.
Lemma termweak_domain_delta k d : domain_delta (lift_term_domain k d)=domain_delta d.
Proof. destruct d; reflexivity. Qed.
Lemma term_delta_axis d : term_delta d = bit (axis_eqb (domain_axis d) Term).
Proof. destruct d; reflexivity. Qed.

Theorem term_weakening_mutual :
  (forall C, WfCtx C -> True) /\
  (forall C d q, Check C d q -> forall C' k, TermWeak k C C' -> WfCtx C' ->
    Check C' (lift_term_domain k d) (lift_term_query k q)) /\
  (forall C M T, HasType C M T -> forall C' k, TermWeak k C C' -> WfCtx C' ->
    HasType C' (lift Term 1 k M) (lift Term 1 k T)).
Proof.
  apply typing_ind; try (intros; exact I).
  - intros C d q HC IH HQ C' k Hweak HC'.
    apply check_stg; [exact HC'|].
    apply (proj1 (stage_check_termweak _ _ _ _ _ Hweak)); now apply stage_check_lift_term.
  - intros C A q H IH C' k Hweak HC'. destruct q; simpl in *.
    + apply check_tm; exact (IH C' k Hweak HC').
    + apply check_tm; exact (IH C' k Hweak HC').
  - intros C hd T HC IH HT C' k Hweak HC'. eapply term_weak_head; eauto.
  - intros C d M B sd sc Hd IHd HB IHB HM IHM C' k Hweak HC'.
    rewrite !lift_term_domain_cell.
    assert (Hd' : Check C' (lift_term_domain k d) (inl sd)) by exact (IHd C' k Hweak HC').
    assert (HC'' : WfCtx (push_local (lift_term_domain k d) C')) by (eapply ctx_local; eauto).
    pose proof (termweak_push k C C' d Hweak) as Hpush.
    eapply h_lam; [exact Hd'|exact (IHB _ _ Hpush HC'')|exact (IHM _ _ Hpush HC'')].
  - intros C d B sd s Hd IHd Hle HB IHB C' k Hweak HC'.
    rewrite lift_term_domain_cell.
    assert (Hd' : Check C' (lift_term_domain k d) (inl sd)) by exact (IHd C' k Hweak HC').
    assert (HC'' : WfCtx (push_local (lift_term_domain k d) C')) by (eapply ctx_local; eauto).
    pose proof (termweak_push k C C' d Hweak) as Hpush.
    change (HasType C' (domain_cell Pi (lift_term_domain k d) |>> lift Term 1 (k+term_delta d) B) (univ s)).
    eapply h_pi; [exact Hd'|now apply (proj1 (stage_le_termweak _ _ _ _ _ Hweak))|].
    rewrite termweak_domain_delta. exact (IHB _ _ Hpush HC'').
  - intros C d P M B B' HM IHM Hd IHd Es C' k Hweak HC'.
    rewrite lift_term_apply.
    pose proof (IHM C' k Hweak HC') as HM'. rewrite lift_term_domain_cell in HM'.
    pose proof (IHd C' k Hweak HC') as Hd'.
    assert (HBstr : structuralb B=true).
    { pose proof (proj2 (native_typing_raw_wf _ _ _ HM)) as H.
      apply raw_wf_structural in H; rewrite structuralb_prepend in H; now apply andb_true_iff in H as [_ H]. }
    assert (HP : match domain_axis d with Stage=>exists s, P=stage s|Term=>True end).
    { destruct d; simpl; auto. inversion Hd; subst. match goal with H : StageCheck _ _ _ |- _ => destruct H as [s [E _]]; exists s; exact E end. }
    pose proof (lift_term_sub_legacy (domain_axis d) P B B' k HP HBstr Es) as E.
    rewrite <- term_delta_axis in E. rewrite <- (termweak_domain_axis k d) in E.
    rewrite <- (termweak_domain_axis k d).
    eapply h_elim; [exact HM'|exact Hd'|exact E].
  - intros C mode E T s HC IH HT IHT HE IHE C' k Hweak HC'.
    rewrite lift_term_seal, (projected_type_lift_term C mode T s k HT).
    pose proof (termweak_project k C C' mode Hweak) as Hproj.
    eapply h_seal; [exact HC'|rewrite <- Hproj; exact HT|rewrite <- Hproj; exact HE].
  - intros C M A B s HM IHM Hc HB IHB C' k Hweak HC'.
    eapply ty_cumul; [exact (IHM C' k Hweak HC')|eapply native_cumul_lift_term; eauto|exact (IHB C' k Hweak HC')].
Qed.

Theorem native_term_weakening C M T k C' :
  HasType C M T -> TermWeak k C C' -> WfCtx C' ->
  HasType C' (lift Term 1 k M) (lift Term 1 k T).
Proof. exact (fun H => proj2 (proj2 term_weakening_mutual) C M T H C' k). Qed.
Theorem native_term_weakening_here C M T A s :
  HasType C M T -> Check C (TermDomain A) (inl s) ->
  HasType (push_local (TermDomain A) C) (lift Term 1 0 M) (lift Term 1 0 T).
Proof.
  intros HT HC. eapply native_term_weakening; [exact HT|apply termweak_here|].
  eapply ctx_local; [eapply typing_context_wf; eauto|exact HC].
Qed.
