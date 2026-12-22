(** Strong semantic introduction/elimination rules, building on the
    stratified scoped candidate model. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityShapes
  NativePiInversion NativeCanonicityProgress NativeReducibility NativeCoherence NativeUniverseCanonicity
  NativeStrongNormalization NativeStrictReduction NativeContractEnumeration
  NativeSNSubstitution NativeSNArgCoherence NativeSNInterpretation Canonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Theorem sn_redty_universe_inv rank i R :
  SNRedTyAt rank (univ (literal_stage i)) R ->
  ord_lt i rank /\ forall t, R t <-> exists Q, SNRedTyAt i t Q.
Proof.
  intro H; apply (proj1 (sn_redty_unfold rank _ _)) in H.
  destruct (sn_redty_view _ _ _ _ H) as [HU|[HN|HD]].
  - destruct HU as [j [Hj [HC E]]]. apply native_conv_univ_inv in HC; subst j.
    split; [exact Hj|]. intro t; rewrite E, (sn_lower_lookup rank i Hj); reflexivity.
  - destruct HN as [N [_ [Hnorm [Hneu [HC _]]]]]. exfalso.
    apply (sn_conv_normal_neutral_univ N i Hnorm Hneu), native_conv_sym; exact HC.
  - destruct HD as [d [B [RA [RB [HC _]]]]].
    exfalso. exact (native_conv_univ_pi i d B HC).
Qed.

Lemma sn_redty_mono_le rank rank' A R :
  ord_le rank rank' -> SNRedTyAt rank A R -> SNRedTyAt rank' A R.
Proof.
  intros H HR; eapply sn_redty_at_mono; [|exact HR].
  intros i Hi. unfold ord_lt in *; eapply ord_le_trans_native; eauto.
Qed.

Definition StrongDomain rank (d : Domain) (RA : SNPred) : Prop :=
  match d with
  | TermDomain A => SNRedTyAt rank A RA
  | StageDomain D => RA = stage_argument D /\ exists p, stage_argument D p
  end.

Lemma strong_domain_inhabited rank d RA : StrongDomain rank d RA -> exists p, RA p.
Proof.
  destruct d as [d|A]; simpl.
  - intros [-> H]; exact H.
  - intro H; exists (var (FVar d0)); apply osnc_free_var; exact (sn_redty_candidate _ _ _ H).
Qed.

Lemma strong_domain_arg rank d RA p :
  StrongDomain rank d RA -> RA p -> OpenArg (domain_axis d) p /\ CandidateSN p.
Proof.
  destruct d as [d|A]; simpl.
  - intros [-> _] H; exact (open_stage_literal _ _ H).
  - intros H Hp; exact (osnc_sn _ (sn_redty_candidate _ _ _ H) _ Hp).
Qed.
Lemma strong_domain_reduce rank d RA p q :
  StrongDomain rank d RA -> RA p -> Contract1 p q -> RA q.
Proof.
  destruct d as [d|A]; simpl.
  - intros [-> _] Hp HC; exfalso; exact (stage_argument_normal _ _ Hp _ HC).
  - intros H Hp HC; exact (osnc_reduce _ (sn_redty_candidate _ _ _ H) p q Hp HC).
Qed.
Lemma strong_domain_steps rank d RA p q :
  StrongDomain rank d RA -> RA p -> ContractSteps p q -> RA q.
Proof. intros HD Hp H; induction H; auto; apply IHContractSteps; eapply strong_domain_reduce; eauto. Qed.

Lemma strong_domain_annotation_sn rank d RA r :
  StrongDomain rank d RA -> Forall CandidateSN (args (domain_cell r d)).
Proof.
  destruct d as [[l u ls]|A]; simpl.
  - intro H; apply Forall_forall; intros p Hp.
    change (In p (map stage (u::ls))) in Hp; apply in_map_iff in Hp as [s [<- _]]. apply sn_leaf.
  - intro H; constructor; [exact (proj2 (sn_redty_at_type_sn _ _ _ H))|constructor].
Qed.

Lemma raw_prepend_tail c M : raw_wf (c |>> M) -> raw_wf M.
Proof.
  intros [m [n H]]; rewrite scoped_prepend in H; apply andb_true_iff in H as [_ HM].
  apply (scoped_to_raw M (run_action (shape_action (shape c)) (depth4 1 m 1 n))).
  - apply free_small_action; intros []; apply Nat.le_refl.
  - exact HM.
Qed.

Lemma open_arg_local_image a p : OpenArg a p -> LocalImage a p.
Proof.
  intros H. unfold LocalImage. eapply scoped_mono_native; [|exact H].
  intros [[]|[]]; simpl; lia.
Qed.

Lemma contract_steps_parallel M N : raw_wf M -> ContractSteps M N -> Steps M N.
Proof.
  intros Hraw HS; induction HS.
  - constructor.
  - assert (Hstep : Step M N) by (now apply contract1_raw_sound).
    eapply steps_next; [exact Hstep|apply IHHS; eapply native_step_preserves_raw; eauto].
Qed.

Lemma open_sub_arg_steps_conv a p q B U V :
  OpenArg a p -> ContractSteps p q -> raw_wf B ->
  sub a p 0 B = Some U -> sub a q 0 B = Some V -> Conv U V.
Proof.
  intros Hp HS. revert U V; induction HS; intros U V HB HU HV.
  - rewrite HU in HV; inversion HV; subst V. apply conv_refl_native.
    exact (open_sub_preserves_raw _ _ _ _ Hp HB HU).
  - assert (Hn : OpenArg a N) by (eapply open_contract_preserves; eauto).
    destruct (sub_scoped_raw_total a N B) as [W [HW _]].
    { exists open_depth; exact Hn. } { exact HB. }
    eapply sn_conv_trans.
    + exact (open_sub_arg_conv _ _ _ _ _ _ Hp H HB HU HW).
    + exact (IHHS Hn W V HB HW HV).
Qed.

Definition strong_codom_family a B p z :=
  forall U, sub a p 0 B = Some U -> forall rank R, SNRedTyAt rank U R -> R z.

Lemma strong_family_equiv a B p U rank R :
  sub a p 0 B = Some U -> SNRedTyAt rank U R ->
  forall z, R z <-> strong_codom_family a B p z.
Proof.
  intros HU HR z; split.
  - intros Hz V HV m Q HQ. rewrite HU in HV; inversion HV; subst V.
    eapply (sn_redty_coherence rank m U U R Q HR HQ); [|exact Hz].
    apply sn_conv_refl; exact (proj1 (sn_redty_at_type_sn _ _ _ HR)).
  - intro H; exact (H U HU rank R HR).
Qed.
Lemma strong_family_interpreted a B p U rank R :
  sub a p 0 B = Some U -> SNRedTyAt rank U R ->
  SNRedTyAt rank U (strong_codom_family a B p).
Proof.
  intros HU HR; apply (proj2 (sn_redty_unfold rank _ _)).
  eapply snr_ext; [apply (proj1 (sn_redty_unfold rank _ _)); exact HR|].
  exact (strong_family_equiv a B p U rank R HU HR).
Qed.

Lemma strong_domain_body_sn rank d B RA :
  StrongDomain rank d RA -> raw_wf B ->
  (forall p, RA p -> exists U R, sub (domain_axis d) p 0 B = Some U /\ SNRedTyAt rank U R) ->
  CandidateSN B.
Proof.
  intros HD Hraw Hbody.
  destruct (strong_domain_inhabited _ _ _ HD) as [p Hp].
  destruct (Hbody p Hp) as [U [R [HU HR]]].
  eapply sn_sub_local_reflect_raw; [|exact Hraw|exact HU|].
  - apply open_arg_local_image; exact (proj1 (strong_domain_arg _ _ _ _ HD Hp)).
  - exact (proj2 (sn_redty_at_type_sn _ _ _ HR)).
Qed.

Theorem strong_pi_intro rank d B RA :
  StrongDomain rank d RA -> OpenTerm (domain_cell Pi d |>> B) ->
  (forall p, RA p -> exists U R, sub (domain_axis d) p 0 B = Some U /\ SNRedTyAt rank U R) ->
  SNRedTyAt rank (domain_cell Pi d |>> B)
    (open_sn_product (domain_axis d) RA (strong_codom_family (domain_axis d) B)).
Proof.
  intros HD HO HB.
  assert (Hraw : raw_wf B) by (eapply raw_prepend_tail; apply open_raw; exact HO).
  assert (HS : CandidateSN B) by (eapply strong_domain_body_sn; eauto).
  assert (Hann : Forall CandidateSN (args (domain_cell Pi d))) by (eapply strong_domain_annotation_sn; eauto).
  assert (HSN : OpenSN (domain_cell Pi d |>> B)).
  { split; [exact HO|]. destruct d as [[l u ls]|A]; [apply sn_positive|apply sn_positive]; auto. }
  apply (proj2 (sn_redty_unfold rank _ _)).
  destruct d as [d|A]; simpl in *.
  - destruct HD as [-> Hinh].
    apply snr_pi_stage; auto.
    + intros p Hp; destruct (HB _ Hp) as [U [R [HU HR]]]; eauto.
    + intros p Hp U HU. destruct (HB _ Hp) as [V [R [HV HR]]]; rewrite HU in HV; inversion HV; subst.
      apply (proj1 (sn_redty_unfold rank _ _)). eapply strong_family_interpreted; eauto.
  - apply snr_pi_term; [exact HSN|apply (proj1 (sn_redty_unfold rank _ _)); exact HD| |].
    + intros p Hp; destruct (HB _ Hp) as [U [R [HU HR]]]; eauto.
    + intros p Hp U HU. destruct (HB _ Hp) as [V [R [HV HR]]]; rewrite HU in HV; inversion HV; subst.
      apply (proj1 (sn_redty_unfold rank _ _)). eapply strong_family_interpreted; eauto.
Qed.

Lemma osnc_beta_domain R d M p :
  OpenSNCandidate R -> Forall CandidateSN (args (domain_cell Lambda d)) ->
  CandidateSN M -> CandidateSN p -> OpenTerm (cell_apply (domain_axis d) p |>> domain_cell Lambda d |>> M) ->
  (forall M' p' U, ContractSteps M M' -> ContractSteps p p' ->
     sub (domain_axis d) p' 0 M' = Some U -> R U) ->
  R (cell_apply (domain_axis d) p |>> domain_cell Lambda d |>> M).
Proof.
  destruct d as [[l u ls]|A]; intros HR Hargs HM Hp Hopen Hred.
  - exact (osnc_beta_expansion R (Stg l) (map stage (u::ls)) M p HR Hargs HM Hp Hopen Hred).
  - exact (osnc_beta_expansion R Trm [A] M p HR Hargs HM Hp Hopen Hred).
Qed.

Theorem strong_lambda_intro rank d B M RA :
  StrongDomain rank d RA -> OpenTerm (domain_cell Pi d |>> B) ->
  OpenTerm (domain_cell Lambda d |>> M) ->
  (forall p, RA p -> exists U R m, sub (domain_axis d) p 0 B = Some U /\
    SNRedTyAt rank U R /\ sub (domain_axis d) p 0 M = Some m /\ R m) ->
  exists R, SNRedTyAt rank (domain_cell Pi d |>> B) R /\ R (domain_cell Lambda d |>> M).
Proof.
  intros HD Hpi Hlam HB.
  assert (HrawB : raw_wf B) by (eapply raw_prepend_tail; apply open_raw; exact Hpi).
  assert (HrawM : raw_wf M) by (eapply raw_prepend_tail; apply open_raw; exact Hlam).
  assert (HSM : CandidateSN M).
  { destruct (strong_domain_inhabited _ _ _ HD) as [p Hp].
    destruct (HB p Hp) as [U [R [m [HU [HR [Hm Hmem]]]]]].
    eapply sn_sub_local_reflect_raw; [apply open_arg_local_image; exact (proj1 (strong_domain_arg _ _ _ _ HD Hp))|exact HrawM|exact Hm|].
    exact (sn_semantic_member _ _ _ _ HR Hmem). }
  assert (Hann : Forall CandidateSN (args (domain_cell Lambda d))) by (eapply strong_domain_annotation_sn; eauto).
  exists (open_sn_product (domain_axis d) RA (strong_codom_family (domain_axis d) B)).
  split.
  - apply strong_pi_intro; auto.
    intros p Hp; destruct (HB p Hp) as [U [R [m [HU [HR _]]]]]; eauto.
  - split; [exact Hlam|]. intros p Hp.
    destruct (strong_domain_arg _ _ _ _ HD Hp) as [HopenP HsnP].
    destruct (HB p Hp) as [T [R [m [HT [HR [Hm Hmem]]]]]].
    pose proof (strong_family_interpreted _ _ _ _ _ _ HT HR) as HF.
    eapply osnc_beta_domain; [exact (sn_redty_candidate _ _ _ HF)|exact Hann|exact HSM|exact HsnP|now apply open_application|].
    intros M' p' W HMM Hpp HW.
    assert (Hp' : RA p') by exact (strong_domain_steps _ _ _ _ _ HD Hp Hpp).
    destruct (strong_domain_arg _ _ _ _ HD Hp') as [HopenP' HsnP'].
    destruct (HB p' Hp') as [T' [R' [m' [HT' [HR' [Hm' Hmem']]]]]].
    assert (HC : Conv T T') by exact (open_sub_arg_steps_conv _ _ _ _ _ _ HopenP Hpp HrawB HT HT').
    assert (Hsteps : Steps m' W).
    { eapply open_sub_steps; [exact HopenP'|exact HrawM|eapply contract_steps_parallel; eauto|exact Hm'|exact HW]. }
    assert (HmemW : R' W) by exact (osnc_parallel_steps _ (sn_redty_candidate _ _ _ HR') _ _ Hmem' Hsteps).
    apply (strong_family_equiv _ _ _ _ _ _ HT HR).
    apply (proj2 (sn_redty_coherence rank rank T T' R R' HR HR' HC W)); exact HmemW.
Qed.

Definition StrongSemanticArg d p :=
  match d with
  | StageDomain d => stage_argument d p
  | TermDomain A => exists T rank R, Conv A T /\ SNRedTyAt rank T R /\ R p
  end.

Lemma strong_semantic_arg_open d p :
  StrongSemanticArg d p -> OpenArg (domain_axis d) p.
Proof.
  destruct d as [d|A]; simpl.
  - intros H; exact (proj1 (open_stage_literal d p H)).
  - intros [T [rank [R [HC [HR Hp]]]]].
    exact (proj1 (osnc_sn _ (sn_redty_candidate _ _ _ HR) p Hp)).
Qed.

Theorem strong_semantic_elimination rank d B T R f p B' :
  Conv (domain_cell Pi d |>> B) T ->
  SNRedTyAt rank T R -> R f -> StrongSemanticArg d p ->
  sub (domain_axis d) p 0 B = Some B' ->
  exists V Q, Conv B' V /\ SNRedTyAt rank V Q /\ Q (cell_apply (domain_axis d) p |>> f).
Proof.
  intros HC HR Hf Hp Hsub.
  pose proof (strong_semantic_arg_open _ _ Hp) as Hsp.
  apply (proj1 (sn_redty_unfold rank _ _)) in HR.
  destruct (sn_redty_view _ _ _ _ HR) as [HU|[HN|HD]].
  - destruct HU as [i [Hi [HS _]]].
    exfalso; apply (native_conv_univ_pi i d B); apply native_conv_sym; eapply sn_conv_trans; eauto.
  - destruct HN as [N [_ [Hnorm [Hneu [HS _]]]]].
    exfalso; apply (sn_conv_normal_neutral_pi N d B Hnorm Hneu); apply native_conv_sym; eapply sn_conv_trans; eauto.
  - destruct HD as [e [D [QA [QB [HS [Hdom [Htotal [Hbody Hpred]]]]]]]].
    assert (Hconv : Conv (domain_cell Pi d |>> B) (domain_cell Pi e |>> D))
      by (eapply sn_conv_trans; eauto).
    apply pi_conv_injective in Hconv as [HE HD].
    assert (Haxis : domain_axis d = domain_axis e) by (destruct d,e; simpl in *; try contradiction; reflexivity).
    assert (HpQA : QA p).
    { destruct d as [d|A],e as [e|C]; simpl in *; try contradiction.
      - subst e; destruct Hdom as [-> _]; exact Hp.
      - destruct Hp as [T' [m [Q [HAC [HQ Hmem]]]]].
        apply (proj2 (sn_redty_unfold rank _ _)) in Hdom.
        assert (HQC : Conv T' C) by (eapply sn_conv_trans; [apply native_conv_sym; exact HAC|exact HE]).
        apply (sn_redty_coherence _ _ _ _ _ _ HQ Hdom HQC p); exact Hmem. }
    destruct (Htotal p HpQA) as [D' HD'].
    pose proof (Hbody p HpQA D' HD') as HQD.
    apply (proj2 (sn_redty_unfold rank _ _)) in HQD.
    assert (Hconv' : Conv B' D') by (eapply open_sub_conv; [exact Hsp|exact HD|exact Hsub|now rewrite Haxis]).
    exists D',(QB p); split; [exact Hconv'|split; [exact HQD|]].
    rewrite Haxis. exact ((proj2 (proj1 (Hpred f) Hf)) p HpQA).
Qed.

Lemma strong_universe_member rank T R i M :
  SNRedTyAt rank T R -> Conv T (univ (literal_stage i)) -> R M ->
  exists Q, SNRedTyAt i M Q.
Proof.
  intros HR HC HM.
  assert (HU : SNRedTyAt rank (univ (literal_stage i)) R).
  { eapply sn_redty_at_conv; [exact HR|split; [reflexivity|apply sn_leaf]|now apply native_conv_sym]. }
  destruct (sn_redty_universe_inv _ _ _ HU) as [_ H]. exact (proj1 (H M) HM).
Qed.
