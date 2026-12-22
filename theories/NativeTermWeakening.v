(** Weakening by insertion into the local term layer, at arbitrary depth. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeBoundary NativeCanonicityShapes NativeCanonicity NativeTypingScope NativeStageValuation NativeParallelDevelopment.
From VTape Require Import NativeLiftAlgebra.
Import ListNotations Algebraic.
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
Proof. replace (S k) with (k+1) by lia; apply native_lift_comm_same; lia. Qed.
Lemma native_stage_term_lift_comm t k :
  lift Stage 1 0 (lift Term 1 k t) = lift Term 1 k (lift Stage 1 0 t).
Proof. apply native_lift_comm_distinct; discriminate. Qed.
Lemma lift_term_scope_id t a fs m ft n k :
  scoped a (depth4 fs m ft n) t=true -> n<=k -> lift Term 1 k t=t.
Proof. intros H Hk; exact (boundary_lift_absent t Term a (depth4 fs m ft n) 1 k H Hk). Qed.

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
 intros HP _ E. apply (native_lift_beta_square_general Term a p B U 1 k); [destruct a; exact HP|exact E].
Qed.

From VTape Require Import NativeTypingScope.
Lemma native_raw_lift_term k M : raw_wf M -> raw_wf (lift Term 1 k M).
Proof.
 intros [m [n HM]]. exists m,(n+1). now apply native_lift_term_scope_direct.
Qed.
Lemma native_step_lift_term k M N : Step M N -> Step (lift Term 1 k M) (lift Term 1 k N).
Proof. intros H; exact (native_parallel_lift _ _ H Term 1 k). Qed.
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

From VTape Require Import NativeTypingTransport.
Definition term_weak_transport_rel (k:nat) C C' := TermWeak k C C' /\ WfCtx C'.
Lemma term_weak_transport_laws :
  @TypingTransportLaws nat (lift Term 1) (fun _ s=>s) (fun _ d=>d)
    (fun k d=>k+term_delta d) term_weak_transport_rel.
Proof.
  constructor.
  - intros k C C' [_ HW]; exact HW.
  - intros k C C' d r [Hweak HW] HD HD'.
    change (Check C' (lift_term_domain k d) (inl r)) in HD'.
    change (term_weak_transport_rel (k+term_delta d) (push_local d C) (push_local (lift_term_domain k d) C')).
    split; [apply termweak_push; exact Hweak|eapply ctx_local; eauto].
  - intros k C C' d q [Hweak HW] HC HQ.
    change (StageCheck C' d (lift_term_query k q)).
    apply (proj1 (stage_check_termweak _ _ _ _ _ Hweak)); now apply stage_check_lift_term.
  - intros k C C' hd T [Hweak HW] HC HT.
    eapply term_weak_head; eauto.
  - reflexivity.
  - intros k C C' d r M T sd Hweak HD HM.
    change (lift Term 1 k (domain_cell r d |>> M)=
      domain_cell r (lift_term_domain k d) |>> lift Term 1 (k+term_delta d) M).
    apply lift_term_domain_cell.
  - intros k C C' d M B Hweak HM.
    change (lift Term 1 k (domain_cell Pi d |>> B)=
      domain_cell Pi (lift_term_domain k d) |>> lift Term 1 (k+term_delta d) B).
    apply lift_term_domain_cell.
  - intros k C C' d P M B Hweak HM HD.
    change (lift Term 1 k (cell_apply (domain_axis d) P |>> M)=cell_apply (domain_axis (lift_term_domain k d)) (lift Term 1 k P) |>> lift Term 1 k M).
    rewrite termweak_domain_axis; apply lift_term_apply.
  - intros k C C' p q [Hweak HW] Hle.
    now apply (proj1 (stage_le_termweak _ _ _ _ _ Hweak)).
  - intros k d r.
    change (lift Term 1 (k+term_delta d) (lift Stage (domain_delta d) 0 (univ r)) =
     lift Stage (domain_delta (lift_term_domain k d)) 0 (univ r)).
    rewrite termweak_domain_delta; apply lift_term_stage_lift_univ.
  - intros k C C' d P M B B' Hweak HM HD Es.
    assert (HBstr : structuralb B=true).
    { pose proof (proj2 (native_typing_raw_wf _ _ _ HM)) as H.
      apply raw_wf_structural in H; rewrite structuralb_prepend in H; now apply andb_true_iff in H as [_ H]. }
    assert (HP : match domain_axis d with Stage=>exists s,P=stage s|Term=>True end).
    { destruct d; simpl; auto. inversion HD; subst. match goal with H : StageCheck _ _ _ |- _ => destruct H as [s [E _]]; exists s; exact E end. }
    change (sub (domain_axis (lift_term_domain k d)) (lift Term 1 k P) 0
       (lift Term 1 (k+term_delta d) B)=Some(lift Term 1 k B')).
    rewrite termweak_domain_axis,term_delta_axis.
    exact (lift_term_sub_legacy (domain_axis d) P B B' k HP HBstr Es).
  - intros k C C' M A B r [Hweak HW] HM HC HB.
    eapply native_cumul_lift_term; eauto.
  - intros k C C' mode E T r [Hweak HW] HC HT HE.
    right; split; [eapply termweak_project; exact Hweak|].
    split; [apply lift_term_seal|eapply projected_type_lift_term; exact HT].
Qed.

Theorem term_weakening_mutual :
  (forall C, WfCtx C -> True) /\
  (forall C d q, Check C d q -> forall C' k, TermWeak k C C' -> WfCtx C' ->
    Check C' (lift_term_domain k d) (lift_term_query k q)) /\
  (forall C M T, HasType C M T -> forall C' k, TermWeak k C C' -> WfCtx C' ->
    HasType C' (lift Term 1 k M) (lift Term 1 k T)).
Proof.
  split; [intros; exact I|split].
  - intros C d q HD C' k Hweak HW.
    exact (@transport_check nat (lift Term 1) (fun _ s=>s) (fun _ d=>d) (fun k d=>k+term_delta d) term_weak_transport_rel term_weak_transport_laws
      C d q HD k C' (conj Hweak HW)).
  - intros C M T HT C' k Hweak HW.
    exact (@transport_typing nat (lift Term 1) (fun _ s=>s) (fun _ d=>d) (fun k d=>k+term_delta d) term_weak_transport_rel term_weak_transport_laws
      C M T HT k C' (conj Hweak HW)).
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

(** Insertion into the local stage layer. Its semantic side condition is
    transported by restricting valuations along the inserted index. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeBoundary NativeCanonicityShapes NativeCanonicity NativeTypingScope NativeParallelDevelopment.
From VTape Require Import NativeLiftAlgebra.
Import ListNotations Algebraic.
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
Proof. replace (S k) with (k+1) by lia; apply native_lift_comm_same; lia. Qed.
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
Proof. intros H Hk; exact (boundary_lift_absent t Stage a (depth4 fs m ft n) 1 k H Hk). Qed.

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
Proof. apply native_lift_comm_distinct; discriminate. Qed.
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
Lemma stageweak_membership_action k C C' : StageWeak k C C' ->
 StageMembershipAction C C' (lift_stage 1 k).
Proof.
 intros HW; constructor.
 - intros s Hs; eapply stage_wf_stageweak; eauto.
 - intros F B HV; exists F,(fun i=>B (weak_index k i)); split.
   + eapply valid_stage_weak_pullback; eauto.
   + apply eval_stage_weak.
Qed.
Lemma stage_decl_wf_stageweak k C C' D : StageWeak k C C' ->
  StageDeclWf C D -> StageDeclWf C' (lift_decl 1 k D).
Proof. intros HW H; exact (stage_action_decl_wf _ _ _ _ (stageweak_membership_action k C C' HW) H). Qed.
Lemma inhabited_stageweak k C C' D : StageWeak k C C' ->
  Inhabited C D -> Inhabited C' (lift_decl 1 k D).
Proof. intros HW H; exact (stage_action_formation _ _ _ _ (stageweak_membership_action k C C' HW) H). Qed.
Lemma stage_in_stageweak k C C' s D : StageWeak k C C' ->
  StageIn C s D -> StageIn C' (lift_stage 1 k s) (lift_decl 1 k D).
Proof. intros HW H; exact (stage_action_member _ _ _ _ _ (stageweak_membership_action k C C' HW) H). Qed.
Lemma stage_le_stageweak k C C' s t : StageWeak k C C' ->
  StageLe C s t -> StageLe C' (lift_stage 1 k s) (lift_stage 1 k t).
Proof. intros HW H; exact (stage_action_le _ _ _ _ _ (stageweak_membership_action k C C' HW) H). Qed.
Lemma stage_lt_stageweak k C C' s t : StageWeak k C C' ->
  StageLt C s t -> StageLt C' (lift_stage 1 k s) (lift_stage 1 k t).
Proof. intros HW H; exact (stage_action_lt _ _ _ _ _ (stageweak_membership_action k C C' HW) H). Qed.
Lemma stage_check_stageweak k C C' D q : StageWeak k C C' ->
  StageCheck C D q -> StageCheck C' (lift_decl 1 k D) (lift_stage_query k q).
Proof.
  intros HW. destruct q as [s|P]; simpl.
  - intros [-> H]. split; [reflexivity|exact (inhabited_stageweak k C C' D HW H)].
  - intros [s [-> H]]. exists (lift_stage 1 k s); split; [reflexivity|exact (stage_in_stageweak k C C' s D HW H)].
Qed.

From VTape Require Import NativeStageValuation.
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
    rewrite !boundary_lift_zero; reflexivity.
Qed.
Lemma lift_stage_sub_legacy a p B U k :
  structuralb B=true -> sub a p 0 B=Some U ->
  sub a (lift Stage 1 k p) 0 (lift Stage 1 (k + bit (axis_eqb a Stage)) B)=Some(lift Stage 1 k U).
Proof.
 intros _ E. apply (native_lift_beta_square_general Stage a p B U 1 k); [destruct a; exact I|exact E].
Qed.

From VTape Require Import NativeTypingScope.
Lemma native_raw_lift_stage k M : raw_wf M -> raw_wf (lift Stage 1 k M).
Proof.
 intros [m [n HM]]. exists (m+1),n. now apply native_lift_stage_scope_direct.
Qed.
Lemma native_step_lift_stage k M N : Step M N -> Step (lift Stage 1 k M) (lift Stage 1 k N).
Proof. intros H; exact (native_parallel_lift _ _ H Stage 1 k). Qed.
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

From VTape Require Import NativeTypingTransport.
Definition stage_weak_transport_rel (k:nat) C C' := StageWeak k C C' /\ WfCtx C'.
Lemma stage_weak_transport_laws :
 @TypingTransportLaws nat (lift Stage 1) (lift_stage 1) (lift_decl 1)
   (fun k d=>k+domain_delta d) stage_weak_transport_rel.
Proof.
 constructor.
 - intros k C C' [_ HW]; exact HW.
 - intros k C C' d r [Hweak HW] HD HD'.
   change (Check C' (lift_stage_domain k d) (inl (lift_stage 1 k r))) in HD'.
   change (stage_weak_transport_rel (k+domain_delta d) (push_local d C) (push_local(lift_stage_domain k d) C')).
   split; [apply stageweak_push; exact Hweak|eapply ctx_local; eauto].
 - intros k C C' d q [Hweak HW] HC HQ.
   change (StageCheck C' (lift_decl 1 k d) (lift_stage_query k q)).
   exact (stage_check_stageweak _ _ _ _ _ Hweak HQ).
 - intros k C C' hd T [Hweak HW] HC HT. eapply stage_weak_head; eauto.
 - reflexivity.
 - intros k C C' d r M T sd Hweak HD HM.
   change (lift Stage 1 k (domain_cell r d |>> M)=domain_cell r (lift_stage_domain k d) |>> lift Stage 1 (k+domain_delta d) M).
   apply lift_stage_domain_cell.
 - intros k C C' d M B Hweak HM.
   change (lift Stage 1 k (domain_cell Pi d |>> B)=domain_cell Pi (lift_stage_domain k d) |>> lift Stage 1 (k+domain_delta d) B).
   apply lift_stage_domain_cell.
 - intros k C C' d P M B Hweak HM HD.
   change (lift Stage 1 k (cell_apply (domain_axis d) P |>> M)=cell_apply (domain_axis (lift_stage_domain k d)) (lift Stage 1 k P) |>> lift Stage 1 k M).
   rewrite stageweak_domain_axis; apply lift_stage_apply.
 - intros k C C' p q [Hweak HW] Hle. exact (stage_le_stageweak _ _ _ _ _ Hweak Hle).
 - intros k d r.
   change (lift Stage 1 (k+domain_delta d) (lift Stage (domain_delta d) 0 (univ r)) =
    lift Stage (domain_delta (lift_stage_domain k d)) 0 (univ (lift_stage 1 k r))).
   rewrite stageweak_domain_delta; apply lift_stage_delta_univ.
 - intros k C C' d P M B B' Hweak HM HD Es.
   assert (HBstr : structuralb B=true).
   { pose proof (proj2 (native_typing_raw_wf _ _ _ HM)) as H.
     apply raw_wf_structural in H; rewrite structuralb_prepend in H; now apply andb_true_iff in H as [_ H]. }
   change (sub (domain_axis (lift_stage_domain k d)) (lift Stage 1 k P) 0
      (lift Stage 1 (k+domain_delta d) B)=Some(lift Stage 1 k B')).
   rewrite stageweak_domain_axis,stage_delta_axis.
   exact (lift_stage_sub_legacy (domain_axis d) P B B' k HBstr Es).
 - intros k C C' M A B r [Hweak HW] HM HC HB. eapply native_cumul_lift_stage; eauto.
 - intros k C C' mode E T r [Hweak HW] HC HT HE.
   destruct (seal_mask mode (Local Stage)) eqn:Hkeep.
   + left; exists k; split.
     * split; [eapply stageweak_project_keep; eauto|exact (native_project_wf _ HW mode)].
     * split; [rewrite lift_stage_seal,Hkeep; reflexivity|reflexivity].
   + right; split; [eapply stageweak_project_drop; eauto|].
     split; [rewrite lift_stage_seal,Hkeep; reflexivity|eapply projected_type_lift_stage; eauto].
Qed.

Theorem stage_weakening_mutual :
  (forall C, WfCtx C -> True) /\
  (forall C d q, Check C d q -> forall C' k, StageWeak k C C' -> WfCtx C' ->
    Check C' (lift_stage_domain k d) (lift_stage_query k q)) /\
  (forall C M T, HasType C M T -> forall C' k, StageWeak k C C' -> WfCtx C' ->
    HasType C' (lift Stage 1 k M) (lift Stage 1 k T)).
Proof.
  split; [intros; exact I|split].
  - intros C d q HD C' k Hweak HW.
    exact (@transport_check nat (lift Stage 1) (lift_stage 1) (lift_decl 1) (fun k d=>k+domain_delta d) stage_weak_transport_rel stage_weak_transport_laws
      C d q HD k C' (conj Hweak HW)).
  - intros C M T HT C' k Hweak HW.
    exact (@transport_typing nat (lift Stage 1) (lift_stage 1) (lift_decl 1) (fun k d=>k+domain_delta d) stage_weak_transport_rel stage_weak_transport_laws
      C M T HT k C' (conj Hweak HW)).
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
