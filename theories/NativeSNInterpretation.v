(** Reduction of an open argument preserves the instantiated type. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeStrongNormalization NativeStrictReduction NativeParallelDevelopment NativeCanonicityShapes Canonicity.
Import Algebraic.

Lemma open_sub_arg_step a p q B U V :
  OpenArg a p -> Contract1 p q -> raw_wf B ->
  sub a p 0 B = Some U -> sub a q 0 B = Some V -> Step U V.
Proof.
  intros HP Hpq HB HU HV. destruct a.
  - destruct (open_stage_literal p HP) as [i ->].
    exact (False_rect _ (contract_leaf_absurd _ _ Hpq)).
  - eapply (native_parallel_sub_compat Term p q B B U V 0); [exact (open_arg_port Term p HP)| |exact (raw_wf_reflexive_native B HB)|exact HU|exact HV].
    apply contract1_raw_sound; [now apply open_term_raw|exact Hpq].
Qed.
Theorem open_sub_arg_conv a p q B U V :
  OpenArg a p -> Contract1 p q -> raw_wf B ->
  sub a p 0 B = Some U -> sub a q 0 B = Some V -> Conv U V.
Proof.
  intros HP Hpq HB HU HV.
  pose proof (open_sub_arg_step _ _ _ _ _ _ HP Hpq HB HU HV) as HS.
  assert (HUw : raw_wf U) by (eapply open_sub_preserves_raw; eauto).
  assert (HVw : raw_wf V) by (eapply native_step_preserves_raw; eauto).
  split; [exact HUw|split; [exact HVw|]].
  exists V; split; [exact HVw|split; [eapply steps_next; [exact HS|constructor]|constructor]].
Qed.

(** * The strong logical relation over the ordinal tower.
    Types themselves must be strongly normalizing. Universe candidates
    recognize interpreted types; neutral normal types interpret OpenSN.
    This avoids the unrestricted backwards expansion of weak canonicity. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativePiInversion NativeReducibility NativeCoherence Canonicity NativeStrongNormalization NativeStrictReduction.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition SNLower := ord_w2 -> tm -> SNPred -> Prop.
Inductive SNRedTy (rank : ord_w2) (lower : SNLower) : tm -> SNPred -> Prop :=
| snr_univ i : ord_lt i rank ->
    SNRedTy rank lower (univ (literal_stage i)) (fun t => exists R, lower i t R)
| snr_neutral M : OpenTerm M -> SNNeutral M -> ContractNormal M ->
    SNRedTy rank lower M OpenSN
| snr_pi_term A B RA RB :
    OpenSN (domain_cell Pi (TermDomain A) |>> B) ->
    SNRedTy rank lower A RA ->
    (forall p, RA p -> exists B', sub Term p 0 B = Some B') ->
    (forall p, RA p -> forall B', sub Term p 0 B = Some B' -> SNRedTy rank lower B' (RB p)) ->
    SNRedTy rank lower (domain_cell Pi (TermDomain A) |>> B) (open_sn_product Term RA RB)
| snr_pi_stage d B RB :
    OpenSN (domain_cell Pi (StageDomain d) |>> B) ->
    (exists p, stage_argument d p) ->
    (forall p, stage_argument d p -> exists B', sub Stage p 0 B = Some B') ->
    (forall p, stage_argument d p -> forall B', sub Stage p 0 B = Some B' -> SNRedTy rank lower B' (RB p)) ->
    SNRedTy rank lower (domain_cell Pi (StageDomain d) |>> B) (open_sn_product Stage (stage_argument d) RB)
| snr_conv A B R :
    OpenSN A -> Conv A B -> SNRedTy rank lower B R -> SNRedTy rank lower A R
| snr_ext A R Q :
    SNRedTy rank lower A R -> (forall t, R t <-> Q t) -> SNRedTy rank lower A Q.

Definition SNLayer := tm -> SNPred -> Prop.
Definition sn_lookup (f : ord_w2 -> option SNLayer) i : SNLayer :=
  match f i with Some v => v | None => fun _ _ => False end.
Definition sn_layer rank lookup : SNLayer := SNRedTy rank (sn_lookup lookup).
Definition SNRedTyAt rank := tower sn_layer rank.
Definition sn_lower rank := sn_lookup (tower_lookup sn_layer rank).

Lemma sn_redty_unfold rank A R :
  SNRedTyAt rank A R <-> SNRedTy rank (sn_lower rank) A R.
Proof. destruct rank; reflexivity. Qed.

Lemma sn_lower_lookup rank i : ord_lt i rank -> sn_lower rank i = SNRedTyAt i.
Proof. intro H. unfold sn_lower,sn_lookup,SNRedTyAt. now rewrite tower_lookup_lower. Qed.

Lemma open_raw t : OpenTerm t -> raw_wf t.
Proof. intro H; apply (scoped_to_raw t open_depth); [intros []; discriminate || auto|exact H]. Qed.

Lemma open_stage_literal d p : stage_argument d p -> OpenArg Stage p /\ CandidateSN p.
Proof. intros [i [-> _]]; split; [reflexivity|apply sn_leaf]. Qed.

Lemma sn_redty_type_sn rank L A R : SNRedTy rank L A R -> OpenSN A.
Proof.
  induction 1; auto.
  - split; [reflexivity|apply sn_leaf].
  - split; [exact H|constructor; intros u Hu; exfalso; exact (H1 u Hu)].
Qed.

Lemma sn_redty_at_type_sn rank A R : SNRedTyAt rank A R -> OpenSN A.
Proof. intro H; apply (proj1 (sn_redty_unfold rank A R)) in H; eapply sn_redty_type_sn; exact H. Qed.

Lemma sn_redty_member_open rank L A R :
  (forall i t Q, ord_lt i rank -> L i t Q -> OpenTerm t) ->
  SNRedTy rank L A R -> forall t, R t -> OpenTerm t.
Proof.
  intros HL H; induction H as [i Hi|M Ho Hneu Hnorm|A B RA RB Hsn HA IHA HT HB IHB|
    d B RB Hsn Hinh HT HB IHB|A B R Hsn HC HR IHR|A R Q HR IHR Hext]; intros t Ht.
  - destruct Ht as [P HP]; eauto.
  - exact (proj1 Ht).
  - exact (proj1 Ht).
  - exact (proj1 Ht).
  - now apply IHR.
  - apply IHR; now apply Hext.
Qed.

Lemma sn_redty_at_member_open rank A R : SNRedTyAt rank A R -> forall t, R t -> OpenTerm t.
Proof.
  intro H; apply (proj1 (sn_redty_unfold rank A R)) in H.
  eapply sn_redty_member_open; [|exact H].
  intros i t Q Hi HQ; rewrite (sn_lower_lookup rank i Hi) in HQ. exact (proj1 (sn_redty_at_type_sn _ _ _ HQ)).
Qed.

Lemma sn_redty_at_mono rank rank' A R :
  (forall i, ord_lt i rank -> ord_lt i rank') ->
  SNRedTyAt rank A R -> SNRedTyAt rank' A R.
Proof.
  intros H HR; apply (proj1 (sn_redty_unfold rank A R)) in HR.
  apply (proj2 (sn_redty_unfold rank' A R)).
  induction HR; try solve [econstructor; eauto].
  - rewrite (sn_lower_lookup rank i H0), <- (sn_lower_lookup rank' i (H i H0)).
    apply snr_univ, H; exact H0.
Qed.

Lemma sn_redty_at_universe rank i :
  ord_lt i rank -> SNRedTyAt rank (univ (literal_stage i)) (fun t => exists R, SNRedTyAt i t R).
Proof.
  intro H; apply (proj2 (sn_redty_unfold rank _ _)).
  rewrite <- (sn_lower_lookup rank i H). now apply snr_univ.
Qed.

Lemma open_step_conv t u : OpenTerm t -> Step t u -> Conv t u.
Proof.
  intros Ht HS.
  assert (Hu : OpenTerm u) by (unfold OpenTerm; eapply native_step_preserves_scoped; eauto).
  apply open_raw in Ht,Hu.
  repeat split; auto. exists u; repeat split; auto using steps_refl.
  eapply steps_next; eauto using steps_refl.
Qed.
Lemma open_contract_conv t u : OpenTerm t -> Contract1 t u -> Conv t u.
Proof.
  intros Ht HC; apply open_step_conv; [exact Ht|].
  apply (contract1_sound _ _ HC Term open_depth); [intros []; simpl; lia|exact Ht].
Qed.

Lemma sn_redty_at_conv rank A B R :
  SNRedTyAt rank B R -> OpenSN A -> Conv A B -> SNRedTyAt rank A R.
Proof.
  intros H Hsn HC; apply (proj2 (sn_redty_unfold rank _ _)).
  eapply snr_conv; eauto; apply (proj1 (sn_redty_unfold rank _ _)); exact H.
Qed.

Theorem sn_redty_at_forward rank A B R :
  SNRedTyAt rank A R -> Contract1 A B -> SNRedTyAt rank B R.
Proof.
  intros HR HC. pose proof (sn_redty_at_type_sn _ _ _ HR) as [HO HS].
  eapply sn_redty_at_conv; [exact HR| |].
  - split; eauto using open_term_contract_preserves,candidate_sn_red.
  - apply native_conv_sym; eapply open_contract_conv; eauto.
Qed.

Definition SNDomainSem rank L (d : Domain) (RA : SNPred) : Prop :=
  match d with
  | TermDomain A => SNRedTy rank L A RA
  | StageDomain D => RA = stage_argument D /\ exists p, stage_argument D p
  end.

Lemma sn_conv_refl t : OpenTerm t -> Conv t t.
Proof. intro H; apply conv_refl_native, open_raw; exact H. Qed.
Lemma sn_conv_trans A B C : Conv A B -> Conv B C -> Conv A C.
Proof. exact (conv_trans_native raw_confluence native_step_preserves_raw A B C). Qed.
Lemma sn_interp_conv_refl rank L A R : SNRedTy rank L A R -> Conv A A.
Proof. intro H; apply sn_conv_refl; exact (proj1 (sn_redty_type_sn _ _ _ _ H)). Qed.

Theorem sn_redty_view rank L T R : SNRedTy rank L T R ->
  (exists i, ord_lt i rank /\ Conv T (univ (literal_stage i)) /\
      forall t, R t <-> exists P, L i t P) \/
  (exists N, OpenTerm N /\ ContractNormal N /\ SNNeutral N /\ Conv T N /\
    forall t, R t <-> OpenSN t) \/
  (exists d B RA RB, Conv T (domain_cell Pi d |>> B) /\
      SNDomainSem rank L d RA /\
      (forall p, RA p -> exists B', sub (domain_axis d) p 0 B = Some B') /\
      (forall p, RA p -> forall B', sub (domain_axis d) p 0 B = Some B' ->
        SNRedTy rank L B' (RB p)) /\
      (forall t, R t <-> open_sn_product (domain_axis d) RA RB t)).
Proof.
  induction 1 as [i Hi|M Ho Hneu Hnorm|A B RA RB Hs HA IHA Htotal HB IHB|
    d B RB Hs Hinh Htotal HB IHB|A B R Hs Hconv HR IHR|A R Q HR IHR Hext].
  - left; exists i; split; [exact Hi|split; [apply sn_conv_refl; reflexivity|intro; reflexivity]].
  - right; left; exists M; split; [exact Ho|split; [exact Hnorm|split; [exact Hneu|split; [now apply sn_conv_refl|intro t; reflexivity]]]].
  - right; right; exists (TermDomain A),B,RA,RB; split; [apply sn_conv_refl; exact (proj1 Hs)|].
    split; [exact HA|split; [exact Htotal|split; [exact HB|intro; reflexivity]]].
  - right; right; exists (StageDomain d),B,(stage_argument d),RB; split; [apply sn_conv_refl; exact (proj1 Hs)|].
    split; [simpl; auto|split; [exact Htotal|split; [exact HB|intro; reflexivity]]].
  - destruct IHR as [HU|[Hneutral|HP]].
    + destruct HU as [i [Hi [HC E]]]. left; exists i; split; [exact Hi|split; [eapply sn_conv_trans; eauto|exact E]].
    + destruct Hneutral as [N [HO [HN [Hneu [HC E]]]]]. right; left; exists N; split; [exact HO|split; [exact HN|split; [exact Hneu|split; [eapply sn_conv_trans; eauto|exact E]]]].
    + destruct HP as [d [D [RA [RB [HC [HD [HT [HB E]]]]]]]]. right; right; exists d,D,RA,RB; split; [eapply sn_conv_trans; eauto|].
      split; [exact HD|split; [exact HT|split; [exact HB|exact E]]].
  - destruct IHR as [HU|[Hneutral|HP]].
    + destruct HU as [i [Hi [HC E]]]. left; exists i; split; [exact Hi|split; [exact HC|intro t; rewrite <- (Hext t), E; reflexivity]].
    + destruct Hneutral as [N [HO [HN [Hneu [HC E]]]]]. right; left; exists N; split; [exact HO|split; [exact HN|split; [exact Hneu|split; [exact HC|intro t; rewrite <- (Hext t), E; reflexivity]]]].
    + destruct HP as [d [D [RA [RB [HC [HD [HT [HB E]]]]]]]]. right; right; exists d,D,RA,RB; split; [exact HC|split; [exact HD|split; [exact HT|split; [exact HB|intro t; rewrite <- (Hext t), E; reflexivity]]]].
Qed.

Lemma contract_normal_steps_identity M N : ContractNormal M -> Steps M N -> N = M.
Proof.
  intros H HS; apply parallel_steps_sequentialize in HS.
  destruct HS as [M|M N P H1 H2]; [reflexivity|exfalso; exact (H N H1)].
Qed.
Lemma sn_neutral_pi_axis N : SNNeutral N -> pi_axis N = None.
Proof. intro H; destruct H; [reflexivity|rewrite pi_axis_prepend; reflexivity|rewrite pi_axis_prepend; reflexivity]. Qed.
Lemma sn_neutral_not_universe N i : SNNeutral N -> N <> univ (literal_stage i).
Proof.
  intros H E; destruct H; [discriminate|destruct M; discriminate|destruct M; discriminate].
Qed.
Lemma sn_conv_normal_neutral_univ N i :
  ContractNormal N -> SNNeutral N -> ~ Conv N (univ (literal_stage i)).
Proof.
  intros Hnormal Hneu [_ [_ [w [_ [HS HT]]]]].
  apply (contract_normal_steps_identity _ _ Hnormal) in HS. apply steps_universe in HT.
  apply (sn_neutral_not_universe N i Hneu); congruence.
Qed.
Lemma sn_conv_normal_neutral_pi N d B :
  ContractNormal N -> SNNeutral N -> ~ Conv N (domain_cell Pi d |>> B).
Proof.
  intros Hnormal Hneu [_ [_ [w [_ [HS HT]]]]].
  apply (contract_normal_steps_identity _ _ Hnormal) in HS; subst w.
  pose proof (steps_pi_axis _ _ _ HT (pi_axis_domain d B)) as E.
  rewrite (sn_neutral_pi_axis _ Hneu) in E; discriminate.
Qed.

Lemma open_sn_product_equiv a RA QA RB QB :
  (forall p, RA p <-> QA p) ->
  (forall p, RA p -> forall z, RB p z <-> QB p z) ->
  forall f, open_sn_product a RA RB f <-> open_sn_product a QA QB f.
Proof.
  intros H E f. unfold open_sn_product,sn_product.
  split; intros [HO HF]; split; [exact HO| |exact HO|].
  - intros p Hp; assert (HRA : RA p) by now apply H.
    apply E; auto.
  - intros p Hp; apply E; auto; apply HF; now apply H.
Qed.

Theorem sn_redty_coherence_aux rank L A R (HR : SNRedTy rank L A R) :
  L = sn_lower rank -> forall m T P, SNRedTyAt m T P -> Conv A T ->
  forall t, R t <-> P t.
Proof.
  induction HR as [i Hi|M Ho Hneu Hnorm|A B RA RB Hs HA IHA Htotal HB IHB|
    d B RB Hs Hinh Htotal HB IHB|A B R Hs Hconv HR IHR|A R Q HR IHR Hext];
    intros EL m T P HP HC.
  - apply (proj1 (sn_redty_unfold m _ _)) in HP.
    destruct (sn_redty_view _ _ _ _ HP) as [HU|[HN|HD]].
    + destruct HU as [j [Hj [HS E]]].
      assert (H : Conv (univ (literal_stage i)) (univ (literal_stage j)))
        by (eapply sn_conv_trans; eauto).
      apply native_conv_univ_inv in H; subst j L.
      intro t; rewrite E, !sn_lower_lookup by assumption; reflexivity.
    + destruct HN as [N [_ [Hnormal [Hneu [HS _]]]]].
      exfalso; apply (sn_conv_normal_neutral_univ N i Hnormal Hneu).
      apply native_conv_sym; eapply sn_conv_trans; eauto.
    + destruct HD as [e [D [QA [QB [HS _]]]]].
      exfalso; apply (native_conv_univ_pi i e D). eapply sn_conv_trans; eauto.
  - apply (proj1 (sn_redty_unfold m _ _)) in HP.
    destruct (sn_redty_view _ _ _ _ HP) as [HU|[HN|HD]].
    + destruct HU as [j [Hj [HS E]]].
      exfalso; apply (sn_conv_normal_neutral_univ M j Hnorm Hneu).
      eapply sn_conv_trans; eauto.
    + destruct HN as [N [_ [_ [_ [HS E]]]]].
      intro t; rewrite E; reflexivity.
    + destruct HD as [e [D [QA [QB [HS _]]]]].
      exfalso; apply (sn_conv_normal_neutral_pi M e D Hnorm Hneu).
      eapply sn_conv_trans; eauto.
  - apply (proj1 (sn_redty_unfold m _ _)) in HP.
    destruct (sn_redty_view _ _ _ _ HP) as [HU|[HN|HD]].
    + destruct HU as [j [Hj [HS E]]].
      exfalso; apply (native_conv_univ_pi j (TermDomain A) B).
      apply native_conv_sym; eapply sn_conv_trans; eauto.
    + destruct HN as [N [_ [Hnorm [Hneu [HS E]]]]].
      exfalso; apply (sn_conv_normal_neutral_pi N (TermDomain A) B Hnorm Hneu).
      apply native_conv_sym; eapply sn_conv_trans; eauto.
    + destruct HD as [e [D [QA [QB [HS [HQdom [HQtotal [HQbody E]]]]]]]].
      assert (HC' : Conv (domain_cell Pi (TermDomain A) |>> B) (domain_cell Pi e |>> D))
        by (eapply sn_conv_trans; eauto).
      apply pi_conv_injective in HC' as [Hdom Hcod].
      destruct e as [d|C]; [contradiction|].
      change (Conv A C) in Hdom.
      change (SNRedTy m (sn_lower m) C QA) in HQdom.
      apply (proj2 (sn_redty_unfold m _ _)) in HQdom.
      pose proof (IHA EL _ _ _ HQdom Hdom) as EQA.
      intro f; rewrite E; apply open_sn_product_equiv; [exact EQA|].
      intros p Hp z. assert (HpQA : QA p) by now apply EQA.
      assert (Hsp : OpenArg Term p).
      { apply (sn_redty_at_member_open rank A RA); [apply (proj2 (sn_redty_unfold rank _ _)); now rewrite <- EL|exact Hp]. }
      destruct (Htotal p Hp) as [B' Hsub].
      destruct (HQtotal p HpQA) as [D' HQsub].
      pose proof (HQbody p HpQA D' HQsub) as HQD.
      apply (proj2 (sn_redty_unfold m _ _)) in HQD.
      assert (HCsub : Conv B' D') by (eapply open_sub_conv; eauto).
      exact (IHB p Hp B' Hsub EL m D' (QB p) HQD HCsub z).
  - apply (proj1 (sn_redty_unfold m _ _)) in HP.
    destruct (sn_redty_view _ _ _ _ HP) as [HU|[HN|HD]].
    + destruct HU as [j [Hj [HS E]]].
      exfalso; apply (native_conv_univ_pi j (StageDomain d) B).
      apply native_conv_sym; eapply sn_conv_trans; eauto.
    + destruct HN as [N [_ [Hnorm [Hneu [HS E]]]]].
      exfalso; apply (sn_conv_normal_neutral_pi N (StageDomain d) B Hnorm Hneu).
      apply native_conv_sym; eapply sn_conv_trans; eauto.
    + destruct HD as [e [D [QA [QB [HS [HQdom [HQtotal [HQbody E]]]]]]]].
      assert (HC' : Conv (domain_cell Pi (StageDomain d) |>> B) (domain_cell Pi e |>> D))
        by (eapply sn_conv_trans; eauto).
      apply pi_conv_injective in HC' as [Hdom Hcod].
      destruct e as [d'|C]; [|contradiction].
      change (d=d') in Hdom; subst d'. destruct HQdom as [-> _].
      intro f; rewrite E; apply open_sn_product_equiv; [intro; reflexivity|].
      intros p Hp z. destruct (Htotal p Hp) as [B' Hsub].
      destruct (HQtotal p Hp) as [D' HQsub].
      pose proof (HQbody p Hp D' HQsub) as HQD.
      apply (proj2 (sn_redty_unfold m _ _)) in HQD.
      assert (Hsp : OpenArg Stage p) by exact (proj1 (open_stage_literal _ _ Hp)).
      assert (HCsub : Conv B' D') by (eapply open_sub_conv; eauto).
      exact (IHB p Hp B' Hsub EL m D' (QB p) HQD HCsub z).
  - eapply IHR; [exact EL|exact HP|].
    eapply sn_conv_trans with (B := A); [apply native_conv_sym; exact Hconv|exact HC].
  - intro t; rewrite <- (Hext t); eapply IHR; eauto.
Qed.

Theorem sn_redty_coherence rank m A B R Q :
  SNRedTyAt rank A R -> SNRedTyAt m B Q -> Conv A B -> forall t, R t <-> Q t.
Proof.
  intros HR HQ HC. apply (proj1 (sn_redty_unfold rank _ _)) in HR.
  eapply sn_redty_coherence_aux; eauto.
Qed.



Theorem sn_universe_candidate i :
  OpenSNCandidate (fun t => exists R, SNRedTyAt i t R).
Proof.
  constructor.
  - intros t [R HR]. exact (sn_redty_at_type_sn i t R HR).
  - intros t u [R HR] HC; exists R; eapply sn_redty_at_forward; eauto.
  - intros t HO Hneu Hred.
    assert (HS : CandidateSN t).
    { constructor; intros u HC. destruct (Hred u HC) as [R HR].
      exact (proj2 (sn_redty_at_type_sn i u R HR)). }
    destruct (contraction_or_normal t) as [Hnormal|[u HC]].
    + exists OpenSN. apply (proj2 (sn_redty_unfold i _ _)).
      apply snr_neutral; assumption.
    + destruct (Hred u HC) as [R HR]. exists R.
      eapply sn_redty_at_conv; [exact HR|split; auto|eapply open_contract_conv; eauto].
Qed.

Lemma stage_argument_normal d p : stage_argument d p -> ContractNormal p.
Proof.
  intros [v [-> _]] u H. apply contract_successors_complete in H. contradiction.
Qed.

Theorem sn_redty_candidate_aux rank L A R (HR : SNRedTy rank L A R) :
  L = sn_lower rank -> OpenSNCandidate R.
Proof.
  induction HR as [i Hi|M Ho Hneu Hnorm|A B RA RB Hs HA IHA Htotal HB IHB|
    d B RB Hs Hinh Htotal HB IHB|A B R Hs HC HR IHR|A R Q HR IHR Hext]; intro EL.
  - subst L. rewrite (sn_lower_lookup rank i Hi). apply sn_universe_candidate.
  - exact osnc_all_OpenSN.
  - specialize (IHA EL).
    apply open_sn_product_candidate.
    + exists (var (FVar d0)); now apply osnc_free_var.
    + intros p Hp; exact (osnc_sn _ IHA p Hp).
    + intros p q Hp HC; eapply osnc_reduce; eauto.
    + intros p Hp; destruct (Htotal p Hp) as [U HU]. exact (IHB p Hp U HU EL).
    + intros p q Hp HC z.
      assert (Hq : RA q) by exact (osnc_reduce _ IHA p q Hp HC).
      destruct (Htotal p Hp) as [U HU].
      destruct (Htotal q Hq) as [V HV].
      assert (Hraw : raw_wf B) by exact (proj1 (raw_pi_parts _ _ (open_raw _ (proj1 Hs)))).
      assert (Hconv : Conv U V).
      { eapply open_sub_arg_conv; [exact (proj1 (osnc_sn _ IHA p Hp))|exact HC|exact Hraw|exact HU|exact HV]. }
      subst L. apply (sn_redty_coherence rank rank U V (RB p) (RB q)).
      * apply (proj2 (sn_redty_unfold rank _ _)); exact (HB p Hp U HU).
      * apply (proj2 (sn_redty_unfold rank _ _)); exact (HB q Hq V HV).
      * exact Hconv.
  - apply open_sn_product_candidate.
    + exact Hinh.
    + exact (open_stage_literal d).
    + intros p q Hp HC; exfalso; exact (stage_argument_normal d p Hp q HC).
    + intros p Hp; destruct (Htotal p Hp) as [U HU]. exact (IHB p Hp U HU EL).
    + intros p q Hp HC z; exfalso; exact (stage_argument_normal d p Hp q HC).
  - now apply IHR.
  - specialize (IHR EL). constructor.
    + intros t Ht. exact (osnc_sn _ IHR t (proj2 (Hext t) Ht)).
    + intros t u Ht HC. apply (proj1 (Hext u)). exact (osnc_reduce _ IHR t u (proj2 (Hext t) Ht) HC).
    + intros t HO Hneu Hred. apply (proj1 (Hext t)). eapply osnc_neutral; [exact IHR|exact HO|exact Hneu|].
      intros u H; exact (proj2 (Hext u) (Hred u H)).
Qed.

Theorem sn_redty_candidate rank A R : SNRedTyAt rank A R -> OpenSNCandidate R.
Proof.
  intro H; apply (proj1 (sn_redty_unfold rank _ _)) in H.
  exact (sn_redty_candidate_aux rank _ A R H eq_refl).
Qed.

Theorem sn_semantic_member rank A R M :
  SNRedTyAt rank A R -> R M -> CandidateSN M.
Proof.
  intros HR HM; exact (proj2 (osnc_sn _ (sn_redty_candidate _ _ _ HR) M HM)).
Qed.
