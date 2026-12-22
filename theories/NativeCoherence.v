(** * Verification bridge and a stage-polymorphic semantic regression. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeReducibility Canonicity CanonicityRegression AlgebraicRegression NativeUniverseCanonicity.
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
    + exact (proj2 (NativeTypingScope.native_empty_typing_scope _ _ _ _ HT)).
    + exact Hsteps.
    + apply (proj1 (native_redty_unfold _ _ _)).
      apply native_redty_at_universe_intro. unfold ord_lt,ord_le; right; auto.
  - exists (fun M => exists Q, NativeRedTyAt i M Q).
    exact (native_redty_at_universe_intro j i HO).
Qed.

From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity NativePiInversion NativeReducibility.
Import ListNotations Algebraic.
Module K := AlgebraicKernel.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition NativeDomainSem rank L (d : Domain) (RA : NativePred) : Prop :=
  match d with
  | TermDomain A => NativeRedTy rank L A RA
  | StageDomain D => RA = stage_argument D /\ exists p, stage_argument D p
  end.

Theorem native_redty_view rank L T R : NativeRedTy rank L T R ->
  (exists i, ord_lt i rank /\ Steps T (univ (literal_stage i)) /\
      forall t, R t <-> exists P, L i t P) \/
  (exists d B RA RB, Steps T (domain_cell Pi d |>> B) /\
      NativeDomainSem rank L d RA /\
      (forall p, RA p -> exists B', sub (domain_axis d) p 0 B = Some B') /\
      (forall p, RA p -> forall B', sub (domain_axis d) p 0 B = Some B' ->
        NativeRedTy rank L B' (RB p)) /\
      (forall t, R t <-> native_product (domain_axis d) RA RB t)).
Proof.
  induction 1 as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext].
  - left; exists i; split; [exact Hi|split; [constructor|intro; reflexivity]].
  - right; exists (TermDomain A),B,RA,RB; split; [constructor|split; [exact HA|split; [exact Htotal|split; [exact HB|intro; reflexivity]]]].
  - right; exists (StageDomain d),B,(stage_argument d),RB;
    split; [constructor|split; [simpl; auto|split; [exact Htotal|split; [exact HB|intro; reflexivity]]]].
  - destruct IHB as [[i [Hi [HBi Hpred]]] | [d [M [RA [RB [HM [HD [Ht [Hbody Hpred]]]]]]]]].
    + left; exists i; split; [exact Hi|split; [eauto using native_steps_trans|exact Hpred]].
    + right; exists d,M,RA,RB;
      split; [eauto using native_steps_trans|split; [exact HD|split; [exact Ht|split; [exact Hbody|exact Hpred]]]].
  - destruct IHR as [[i [Hi [HBi Hpred]]] | [d [M [RA [RB [HM [HD [Ht [Hbody Hpred]]]]]]]]].
    + left; exists i; split; [exact Hi|split; [exact HBi|intro t; rewrite <- (Hext t),Hpred; reflexivity]].
    + right; exists d,M,RA,RB; split; [exact HM|split; [exact HD|split; [exact Ht|split; [exact Hbody|intro t; rewrite <- (Hext t),Hpred; reflexivity]]]].
Qed.

Definition NativeSubConv := forall a p B D B' D',
  NativeClosed a p -> Conv B D -> sub a p 0 B = Some B' -> sub a p 0 D = Some D' ->
  Conv B' D'.

Lemma native_conv_sym x y : Conv x y -> Conv y x.
Proof. intros [Hx [Hy [w [Hw [Hxw Hyw]]]]]; repeat split; auto; exists w; auto. Qed.
Lemma native_closed_raw M : NativeClosed Term M -> raw_wf M.
Proof. unfold NativeClosed; intro H; apply (scoped_to_raw _ (depth4 0 0 0 0)); [intros []; simpl; lia|exact H]. Qed.
Lemma native_closed_steps_conv (pres : NativeStepClosed) t u :
  NativeClosed Term t -> Steps t u -> Conv t u.
Proof.
  intros Ht HS; assert (Hu : NativeClosed Term u) by (induction HS; eauto).
  apply native_closed_raw in Ht,Hu.
  repeat split; auto; exists u; repeat split; auto using steps_refl.
Qed.
Lemma native_conv_univ_inv i j : Conv (univ (literal_stage i)) (univ (literal_stage j)) -> i=j.
Proof.
  intros [_ [_ [w [_ [Hi Hj]]]]]; apply steps_universe in Hi,Hj.
  apply native_literal_inj; congruence.
Qed.
Lemma native_conv_univ_pi i d B : ~ Conv (univ (literal_stage i)) (domain_cell Pi d |>> B).
Proof. intro H; apply native_conv_sym in H; exact (conv_pi_univ _ _ _ (pi_axis_domain d B) H). Qed.

Lemma native_product_equiv a RA QA RB QB :
  (forall p, RA p <-> QA p) ->
  (forall p, RA p -> forall z, RB p z <-> QB p z) ->
  forall f, native_product a RA RB f <-> native_product a QA QB f.
Proof.
  intros E1 E2 f; unfold native_product.
  split; intros [Hsf [Hfl Hprod]]; split; [exact Hsf|split; [exact Hfl|]|exact Hsf|split; [exact Hfl|]].
  - intros p Hp; assert (HpRA : RA p) by now apply E1.
    apply E2; auto.
  - intros p Hp; apply E2; auto; apply Hprod; now apply E1.
Qed.

Section NativeCoherence.
Variable confluent : RawConfluence.
Variable step_closed : NativeStepClosed.
Variable step_raw : forall t u, Step t u -> raw_wf t -> raw_wf u.
Variable subconv : NativeSubConv.

Theorem native_redty_coherence_aux rank L A R (HR : NativeRedTy rank L A R) :
  L = native_lower rank -> forall rank' T Q, NativeRedTyAt rank' T Q -> Conv A T ->
  forall t, R t <-> Q t.
Proof.
  induction HR as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext];
    intros EL m T P HP HC.
  - apply (proj1 (native_redty_unfold m T P)) in HP.
    pose proof (native_redty_type_head _ _ _ _ HP) as [HT _].
    destruct (native_redty_view _ _ _ _ HP) as [[j [Hj [HS Hpred]]]|[e [D [QA [QB [HS _]]]]]].
    + assert (Hconv : Conv (univ (literal_stage i)) (univ (literal_stage j)))
        by (eapply conv_trans_native; [exact confluent|exact step_raw|exact HC|eapply native_closed_steps_conv; eauto]).
      apply native_conv_univ_inv in Hconv; subst j L.
      intro t; rewrite Hpred, !native_lower_lookup by assumption; reflexivity.
    + exfalso; apply (native_conv_univ_pi i e D).
      eapply conv_trans_native; [exact confluent|exact step_raw|exact HC|eapply native_closed_steps_conv; eauto].
  - apply (proj1 (native_redty_unfold m T P)) in HP.
    pose proof (native_redty_type_head _ _ _ _ HP) as [HT _].
    destruct (native_redty_view _ _ _ _ HP) as [[j [Hj [HS Hpred]]]|[e [D [QA [QB [HS [HQdom [HQtotal [HQbody Hpred]]]]]]]]].
    + exfalso; apply (native_conv_univ_pi j (TermDomain A) B).
      apply native_conv_sym; eapply conv_trans_native; [exact confluent|exact step_raw|exact HC|eapply native_closed_steps_conv; eauto].
    + assert (Hconv : Conv (domain_cell Pi (TermDomain A) |>> B) (domain_cell Pi e |>> D))
        by (eapply conv_trans_native; [exact confluent|exact step_raw|exact HC|eapply native_closed_steps_conv; eauto]).
      apply pi_conv_injective in Hconv as [Hdom Hcod].
      destruct e as [stageD|C]; [contradiction|].
      change (Conv A C) in Hdom.
      change (NativeRedTy m (native_lower m) C QA) in HQdom.
      apply (proj2 (native_redty_unfold m _ _)) in HQdom.
      pose proof (IHA EL _ _ _ HQdom Hdom) as EQA.
      intro f; rewrite Hpred; apply native_product_equiv; [exact EQA|].
      intros p Hp z; assert (HpQA : QA p) by now apply EQA.
      assert (Hsp : NativeClosed Term p).
      { subst L. apply (proj2 (native_redty_unfold rank _ _)) in HA.
        exact (proj1 (proj1 (native_redty_at_good step_closed _ _ _ HA) p Hp)). }
      destruct (Htotal p Hp) as [B' Hsub].
      destruct (HQtotal p HpQA) as [D' HQsub].
      pose proof (HQbody p HpQA D' HQsub) as HQD;
        apply (proj2 (native_redty_unfold m _ _)) in HQD.
      eapply IHB; eauto using subconv.
  - apply (proj1 (native_redty_unfold m T P)) in HP.
    pose proof (native_redty_type_head _ _ _ _ HP) as [HT _].
    destruct (native_redty_view _ _ _ _ HP) as [[j [Hj [HS Hpred]]]|[e [D [QA [QB [HS [HQdom [HQtotal [HQbody Hpred]]]]]]]]].
    + exfalso; apply (native_conv_univ_pi j (StageDomain d) B).
      apply native_conv_sym; eapply conv_trans_native; [exact confluent|exact step_raw|exact HC|eapply native_closed_steps_conv; eauto].
    + assert (Hconv : Conv (domain_cell Pi (StageDomain d) |>> B) (domain_cell Pi e |>> D))
        by (eapply conv_trans_native; [exact confluent|exact step_raw|exact HC|eapply native_closed_steps_conv; eauto]).
      apply pi_conv_injective in Hconv as [Hdom Hcod].
      destruct e as [d'|C]; [|contradiction].
      change (d=d') in Hdom; subst d'.
      destruct HQdom as [-> _].
      intro f; rewrite Hpred; apply native_product_equiv; [intro; reflexivity|].
      intros p Hp z.
      destruct (Htotal p Hp) as [B' Hsub].
      destruct (HQtotal p Hp) as [D' HQsub].
      pose proof (HQbody p Hp D' HQsub) as HQD;
        apply (proj2 (native_redty_unfold m _ _)) in HQD.
      eapply IHB; eauto using subconv,stage_argument_closed.
  - eapply IHB; [exact EL|exact HP|].
    eapply conv_trans_native with (B := A); [exact confluent|exact step_raw|apply native_conv_sym; eapply native_closed_steps_conv; eauto|exact HC].
  - intro t; rewrite <- (Hext t); eapply IHR; eauto.
Qed.

Theorem native_redty_coherence rank m A B R Q :
  NativeRedTyAt rank A R -> NativeRedTyAt m B Q -> Conv A B ->
  forall t, R t <-> Q t.
Proof. intros HR HQ HC; apply (proj1 (native_redty_unfold rank A R)) in HR; eapply native_redty_coherence_aux; eauto. Qed.
End NativeCoherence.

From VTape Require Import Canonicity NativeLocalInstantiation.
Theorem native_redty_coherence_proven rank m A B R Q :
  NativeRedTyAt rank A R -> NativeRedTyAt m B Q -> Conv A B ->
  forall t, R t <-> Q t.
Proof.
  apply (native_redty_coherence raw_confluence native_step_closed_proven native_step_preserves_raw native_sub_conv_closed).
Qed.


From VTape Require Import NativeUniverseCanonicity.

Lemma native_redty_mono_le i j M R :
  ord_le i j -> NativeRedTyAt i M R -> NativeRedTyAt j M R.
Proof.
  intros H HR. apply (native_redty_at_mono i j M R); [|exact HR].
  intros q Hq. unfold ord_lt in *. eapply ord_le_trans_native; eauto.
Qed.

Lemma ord_lt_succ_native i : ord_lt i (ord_add i 1).
Proof. unfold ord_lt,ord_le; right; auto. Qed.

(** Semantic cumulativity in an empty context. This is the conversion
    case of the native fundamental lemma once its types have been closed. *)
Theorem native_semantic_cumul_closed sf tf A B M n m R Q :
  Cumul (emp_ctx sf tf) A B ->
  NativeRedTyAt n A R -> NativeRedTyAt m B Q -> R M -> Q M.
Proof.
  intros [HC|[s [t [HC [Hle HD]]]]] HR HQ HM.
  - now apply (native_redty_coherence_proven _ _ _ _ _ _ HR HQ HC).
  - destruct Hle as [Hs [Ht Hle]].
    destruct (empty_stage_literal _ _ _ Hs) as [i ->].
    destruct (empty_stage_literal _ _ _ Ht) as [j ->].
    specialize (Hle (fun _ => ord_zero) (fun _ => ord_zero) (empty_valid_val sf tf _ _)).
    change (ord_le i j) in Hle.
    pose proof (native_redty_at_universe_intro (ord_add i 1) i (ord_lt_succ_native i)) as HI.
    pose proof (native_redty_at_universe_intro (ord_add j 1) j (ord_lt_succ_native j)) as HJ.
    destruct (proj1 (native_redty_coherence_proven _ _ _ _ _ _ HR HI HC M) HM) as [P HP].
    apply (proj1 (native_redty_coherence_proven _ _ _ _ _ _ HJ HQ HD M)).
    exists P. eapply native_redty_mono_le; eauto.
Qed.

From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeReducibility NativeCanonicityShapes NativeCanonicity NativePiInversion NativeLocalInstantiation Canonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma native_closed_steps t u : NativeClosed Term t -> Steps t u -> NativeClosed Term u.
Proof. intros Ht HS; induction HS; eauto using native_step_closed_proven. Qed.
Lemma native_raw_steps t u : raw_wf t -> Steps t u -> raw_wf u.
Proof. intros Ht HS; induction HS; eauto using native_step_preserves_raw. Qed.
Lemma native_sub_exists a p t : NativeClosed a p -> raw_wf t ->
  exists u, sub a p 0 t = Some u.
Proof. intros Hp Ht. destruct (sub_scoped_raw_total a p t) as [u [Hu _]];
  eauto.
Qed.

Theorem native_redty_forward_aux rank L A R (HR : NativeRedTy rank L A R) :
  L = native_lower rank -> forall T, Steps A T -> NativeRedTy rank L T R.
Proof.
  induction HR as [i Hi|A B RA RB Hs HA IHA Htotal HB IHB|d B RB Hs Hinh Htotal HB IHB|A B R Hs Hstep HB IHB|A R Q HR IHR Hext];
    intros EL T HS.
  - apply steps_universe in HS; subst T; now apply nr_univ.
  - pose proof (native_closed_steps _ _ Hs HS) as HT.
    pose proof (proj1 (raw_pi_parts _ _ (native_closed_raw _ Hs))) as HrawB.
    destruct (steps_domain_pi_inv _ _ _ HS) as [e [D [-> [HAstep HBstep]]]].
    destruct e as [d'|A']; [contradiction|].
    assert (HD : raw_wf D) by eauto using native_raw_steps.
    assert (Harg : forall p, RA p -> NativeClosed Term p).
    { intros p Hp; subst L. apply (proj2 (native_redty_unfold rank _ _)) in HA.
      exact (proj1 (proj1 (native_redty_at_good_proven _ _ _ HA) p Hp)). }
    apply nr_pi_term.
    + exact HT.
    + eauto.
    + intros p Hp; eauto using native_sub_exists.
    + intros p Hp D' HD'.
      destruct (Htotal _ Hp) as [B' HB'].
      eapply IHB; [exact Hp|exact HB'|exact EL|].
      exact (native_sub_steps_closed Term p B D (Harg p Hp) HrawB HBstep B' D' HB' HD').
  - pose proof (native_closed_steps _ _ Hs HS) as HT.
    pose proof (proj1 (raw_pi_parts _ _ (native_closed_raw _ Hs))) as HrawB.
    destruct (steps_domain_pi_inv _ _ _ HS) as [e [D [-> [HAstep HBstep]]]].
    destruct e as [d'|A']; [|contradiction].
    change (d=d') in HAstep; subst d'.
    assert (HD : raw_wf D) by eauto using native_raw_steps.
    apply nr_pi_stage.
    + exact HT.
    + exact Hinh.
    + intros p Hp; eauto using native_sub_exists,stage_argument_closed.
    + intros p Hp D' HD'.
      destruct (Htotal _ Hp) as [B' HB'].
      eapply IHB; [exact Hp|exact HB'|exact EL|].
      exact (native_sub_steps_closed Stage p B D (stage_argument_closed _ _ Hp) HrawB HBstep B' D' HB' HD').
  - destruct (raw_confluence A B T (native_closed_raw _ Hs) Hstep HS) as [w [HBw HTw]].
    eapply nr_expand with (B := w); [eauto using native_closed_steps|exact HTw|eauto].
  - eapply nr_ext; eauto.
Qed.

Theorem native_redty_forward rank A R T :
  NativeRedTyAt rank A R -> Steps A T -> NativeRedTyAt rank T R.
Proof.
  intros HR HS. apply (proj1 (native_redty_unfold rank A R)) in HR.
  apply (proj2 (native_redty_unfold rank T R)). eapply native_redty_forward_aux; eauto.
Qed.
Theorem native_redty_conv rank A R T :
  NativeRedTyAt rank A R -> NativeClosed Term T -> Conv A T -> NativeRedTyAt rank T R.
Proof.
  intros HR HT [_ [_ [w [_ [HAw HTw]]]]].
  apply (proj2 (native_redty_unfold rank T R)).
  eapply nr_expand; [exact HT|exact HTw|].
  apply (proj1 (native_redty_unfold rank w R)); eauto using native_redty_forward.
Qed.

From VTape Require NativeTypingScope.
Lemma native_closed_pi_sub d B p B' :
  NativeClosed Term (domain_cell Pi d |>> B) ->
  NativeClosed (domain_axis d) p ->
  sub (domain_axis d) p 0 B = Some B' -> NativeClosed Term B'.
Proof.
  unfold NativeClosed; intros Hs Hp Hsub.
  rewrite scoped_prepend in Hs.
  apply andb_true_iff in Hs as [_ Hbody].
  destruct d as [d|A].
  - eapply NativeTypingScope.native_sub_stage_scoped; [exact Hp| |exact Hsub].
    eapply scoped_mono_native; [|exact Hbody].
    destruct d as [lim up ls]; destruct lim; intros [[]|[]]; vm_compute; lia.
  - eapply NativeTypingScope.native_sub_term_scoped; [exact Hp| |exact Hsub].
    eapply scoped_mono_native; [|exact Hbody].
    intros [[]|[]]; vm_compute; lia.
Qed.
Definition NativeSemanticArg d p :=
  match d with
  | StageDomain D => stage_argument D p
  | TermDomain A => exists m R, NativeRedTyAt m A R /\ R p
  end.
Lemma native_semantic_arg_closed d p : NativeSemanticArg d p -> NativeClosed (domain_axis d) p.
Proof.
  destruct d as [d|A]; simpl.
  - apply stage_argument_closed.
  - intros [m [R [HR Hp]]]; exact (proj1 (proj1 (native_redty_at_good_proven _ _ _ HR) p Hp)).
Qed.
Theorem native_semantic_elimination rank d B R f p B' :
  NativeRedTyAt rank (domain_cell Pi d |>> B) R ->
  R f -> NativeSemanticArg d p -> sub (domain_axis d) p 0 B = Some B' ->
  exists Q, NativeRedTyAt rank B' Q /\ Q (cell_apply (domain_axis d) p |>> f).
Proof.
  intros HT Hf Hp Hsub.
  pose proof (native_semantic_arg_closed _ _ Hp) as Hsp.
  apply (proj1 (native_redty_unfold rank _ _)) in HT.
  pose proof (native_redty_type_head _ _ _ _ HT) as [Hclosed _].
  pose proof (native_closed_pi_sub _ _ _ _ Hclosed Hsp Hsub) as HclosedB'.
  destruct (native_redty_view _ _ _ _ HT)
    as [[i [Hi [HS Hpred]]]|[e [D [QA [QB [HS [HDom [Htot [Hbody Hpred]]]]]]]]].
  - pose proof (steps_pi_axis _ _ _ HS (pi_axis_domain d B)); discriminate.
  - pose proof (native_closed_steps_conv native_step_closed_proven _ _ Hclosed HS) as Hconv.
    apply pi_conv_injective in Hconv as [HE HD].
    assert (Haxis : domain_axis d = domain_axis e)
      by (destruct d,e; simpl in *; try contradiction; reflexivity).
    assert (HpQA : QA p).
    { destruct d as [d|A],e as [e|C]; simpl in *; try contradiction.
      - subst e; destruct HDom as [-> _]; exact Hp.
      - destruct Hp as [m [Q [HQ Hmem]]].
        apply (proj2 (native_redty_unfold rank _ _)) in HDom.
        apply (native_redty_coherence_proven _ _ _ _ _ _ HQ HDom HE p); exact Hmem. }
    assert (Hsp' : NativeClosed (domain_axis e) p) by now rewrite <- Haxis.
    destruct (Htot p HpQA) as [D' HD'].
    pose proof (Hbody p HpQA D' HD') as HQD.
    apply (proj2 (native_redty_unfold rank _ _)) in HQD.
    assert (Hconv' : Conv D' B').
    { apply native_conv_sym. eapply native_sub_conv_closed; [exact Hsp|exact HD|exact Hsub|].
      now rewrite Haxis. }
    exists (QB p); split.
    + eapply native_redty_conv; eauto.
    + rewrite Haxis. eapply native_product_apply; [apply Hpred; exact Hf|exact HpQA].
Qed.
