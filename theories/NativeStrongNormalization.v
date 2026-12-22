(** * Strong-normalization candidate foundations for genuine contractions.
    No reflexive or weak-head normalization step is treated as strict. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicity NativeStrictReduction.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition CandidateSN (t : tm) := Acc (fun u t => Contract1 t u) t.
Lemma candidate_sn_red t u : CandidateSN t -> Contract1 t u -> CandidateSN u.
Proof. intros H E. exact (Acc_inv H E). Qed.

Inductive ListContract : list tm -> list tm -> Prop :=
| lc_here p q xs : Contract1 p q -> ListContract (p::xs) (q::xs)
| lc_later p xs ys : ListContract xs ys -> ListContract (p::xs) (p::ys).
Lemma lc_context pre post p q : Contract1 p q ->
  ListContract (pre ++ p::post) (pre ++ q::post).
Proof. induction pre; simpl; auto using lc_here,lc_later. Qed.
Definition ListSN xs := Acc (fun ys xs => ListContract xs ys) xs.

Lemma list_contract_cons_inv p xs ys : ListContract (p::xs) ys ->
  (exists q, Contract1 p q /\ ys=q::xs) \/
  (exists zs, ListContract xs zs /\ ys=p::zs).
Proof. intro H; inversion H; subst; eauto. Qed.

Lemma list_sn_cons p xs : CandidateSN p -> ListSN xs -> ListSN (p::xs).
Proof.
  intros Hp Hxs; revert xs Hxs.
  induction Hp as [p Hp IH]; intros xs Hxs.
  induction Hxs as [xs Hxs IHxs].
  constructor. intros ys E. apply list_contract_cons_inv in E.
  destruct E as [[q [HQ ->]]|[zs [HZ ->]]].
  - apply IH; [exact HQ|constructor; exact Hxs].
  - exact (IHxs zs HZ).
Qed.
Lemma list_sn_forall xs : Forall CandidateSN xs -> ListSN xs.
Proof. induction 1; [constructor; intros ? H; inversion H|auto using list_sn_cons]. Qed.

Lemma positive_contract_inv b r xs M N :
  Contract1 (mkCell (Positive b r) xs |>> M) N ->
  (exists M', Contract1 M M' /\ N=mkCell (Positive b r) xs |>> M') \/
  (exists ys, ListContract xs ys /\ N=mkCell (Positive b r) ys |>> M).
Proof.
  intro H. remember (mkCell (Positive b r) xs |>> M) as t eqn:E.
  destruct H; apply prepend_inj in E as [Ec Em]; try discriminate Ec.
  - inversion Ec; subst. left; eauto.
  - inversion Ec; subst. right; eexists; split; [eapply lc_context; eauto|reflexivity].
Qed.

Lemma sn_positive b r xs M : Forall CandidateSN xs -> CandidateSN M ->
  CandidateSN (mkCell (Positive b r) xs |>> M).
Proof.
  intros Hxs HM; apply list_sn_forall in Hxs. revert M HM.
  induction Hxs as [xs Hxs IHxs]; intros M HM.
  induction HM as [M HM IHM].
  constructor; intros N H; apply positive_contract_inv in H.
  destruct H as [[M' [HM' ->]]|[ys [Hys ->]]].
  - exact (IHM M' HM').
  - apply IHxs; [exact Hys|constructor; exact HM].
Qed.

Lemma seal_contract_inv mode M N : Contract1 (cell_seal mode |>> M) N ->
  N=M \/ exists M', Contract1 M M' /\ N=cell_seal mode |>> M'.
Proof.
  intro H; remember (cell_seal mode |>> M) as t eqn:E.
  destruct H; apply prepend_inj in E as [Ec Em]; try discriminate Ec.
  - subst; auto.
  - subst; right; eauto.
  - inversion Ec; subst. destruct pre; discriminate.
Qed.

Lemma sn_seal mode M : CandidateSN M -> CandidateSN (cell_seal mode |>> M).
Proof.
  intros HM. induction HM as [M HM IHM].
  constructor; intros N H. apply seal_contract_inv in H as [->|[M' [HM' ->]]].
  - constructor; exact HM.
  - exact (IHM M' HM').
Qed.

Lemma sn_inverse_map (f : tm -> tm) :
  (forall t u, Contract1 t u -> Contract1 (f t) (f u)) ->
  forall t, CandidateSN (f t) -> CandidateSN t.
Proof.
  intros Hf t H. remember (f t) as F eqn:E.
  revert t E. induction H as [F HF IH]; intros t E; subst F.
  constructor; intros u Hu. eapply IH; [apply Hf; exact Hu|reflexivity].
Qed.
Lemma sn_tail c M : CandidateSN (c |>> M) -> CandidateSN M.
Proof. apply (sn_inverse_map (fun t => c |>> t)); intros; now apply contract1_tail. Qed.
Lemma sn_argument sh pre post p M :
  CandidateSN (mkCell sh (pre++p::post) |>> M) -> CandidateSN p.
Proof.
  apply (sn_inverse_map (fun t => mkCell sh (pre++t::post) |>> M)); intros.
  now apply contract1_arg.
Qed.

Inductive SNNeutral : tm -> Prop :=
| snn_var v : SNNeutral (var v)
| snn_app a p M : SNNeutral (cell_apply a p |>> M)
| snn_seal mode M : SNNeutral (cell_seal mode |>> M).

Definition SNPred := tm -> Prop.
Record SNCandidate (R : SNPred) : Prop := {
  snc_sn : forall t, R t -> CandidateSN t;
  snc_reduce : forall t u, R t -> Contract1 t u -> R u;
  snc_neutral : forall t, SNNeutral t -> (forall u, Contract1 t u -> R u) -> R t
}.
Lemma sn_leaf h : CandidateSN (Node [] h).
Proof. constructor. intros u H; inversion H; subst; match goal with
  | E : ?c |>> ?m = Node [] _ |- _ => destruct m; discriminate
  | E : Node [] _ = ?c |>> ?m |- _ => destruct m; discriminate
end. Qed.
Lemma snc_all_SN : SNCandidate CandidateSN.
Proof. constructor; [auto|exact candidate_sn_red|intros t _ H; constructor; exact H]. Qed.
Lemma snc_var R : SNCandidate R -> forall v, R (var v).
Proof.
  intros HR v. apply (snc_neutral _ HR); [constructor|].
  intros u H; inversion H; subst; match goal with
  | E : ?c |>> ?m = var _ |- _ => destruct m; discriminate
  | E : var _ = ?c |>> ?m |- _ => destruct m; discriminate
end.
Qed.
Lemma snc_seal R : SNCandidate R -> forall mode M, R M -> R (cell_seal mode |>> M).
Proof.
  intros HR mode M HM. pose proof (snc_sn _ HR _ HM) as Hsn.
  induction Hsn as [M HS IH]; intros.
  apply (snc_neutral _ HR); [constructor|].
  intros N H; apply seal_contract_inv in H as [->|[M' [HM' ->]]]; auto.
  apply IH; [exact HM'|eapply snc_reduce; eauto].
Qed.

Lemma app_contract_inv a p M N : Contract1 (cell_apply a p |>> M) N ->
  (exists B, peel a M = Some B /\ sub a p 0 B = Some N) \/
  (exists M', Contract1 M M' /\ N=cell_apply a p |>> M') \/
  (exists q, Contract1 p q /\ N=cell_apply a q |>> M).
Proof.
  intro H; remember (cell_apply a p |>> M) as t eqn:E.
  destruct H; apply prepend_inj in E as [Ec Em]; try discriminate Ec.
  - inversion Ec; subst. left; eauto.
  - subst; right; left; eauto.
  - inversion Ec; subst. destruct pre as [|x xs]; simpl in *.
    + inversion H2; subst. right; right; eauto.
    + destruct xs; discriminate.
Qed.

Lemma neutral_peel_contract a M B : SNNeutral M -> peel a M = Some B ->
  exists N, Contract1 M N /\ peel a N = Some B.
Proof.
  intro H; destruct H; intro E.
  - discriminate.
  - rewrite peel_prepend in E. discriminate.
  - rewrite peel_prepend in E. exists M; split; [constructor|exact E].
Qed.

Definition sn_product (a : Axis) (RA : SNPred) (RB : tm -> SNPred) : SNPred :=
  fun f => forall p, RA p -> RB p (cell_apply a p |>> f).

Theorem sn_product_candidate a RA RB :
  (exists p, RA p) ->
  (forall p, RA p -> CandidateSN p) ->
  (forall p q, RA p -> Contract1 p q -> RA q) ->
  (forall p, RA p -> SNCandidate (RB p)) ->
  (forall p q, RA p -> Contract1 p q -> forall t, RB p t <-> RB q t) ->
  SNCandidate (sn_product a RA RB).
Proof.
  intros [w Hw] Hsn Hred Hcan Hcoh.
  constructor; unfold sn_product.
  - intros t Ht. apply (sn_tail (cell_apply a w)).
    eapply snc_sn; [apply Hcan; exact Hw|apply Ht; exact Hw].
  - intros t u Ht Htu p Hp.
    eapply snc_reduce; [apply Hcan; exact Hp|apply Ht; exact Hp|].
    now apply contract1_tail.
  - intros t Hneu Ht p Hp.
    pose proof (Hsn _ Hp) as HS. revert Hp.
    induction HS as [p HS IH]; intro Hp.
    apply (snc_neutral _ (Hcan _ Hp)); [constructor|].
    intros N H. apply app_contract_inv in H.
    destruct H as [[B [HB Hsub]]|[[t' [Ht' ->]]|[q [Hq ->]]]].
    + destruct (neutral_peel_contract _ _ _ Hneu HB) as [t' [Ht' HB']].
      eapply snc_reduce; [apply Hcan; exact Hp|exact (Ht _ Ht' _ Hp)|].
      eapply contract1_beta; eauto.
    + exact (Ht _ Ht' _ Hp).
    + apply (proj2 (Hcoh _ _ Hp Hq _)).
      apply IH; [exact Hq|eapply Hred; eauto].
Qed.

Lemma snc_steps R : SNCandidate R -> forall t u, R t -> ContractSteps t u -> R u.
Proof. intros HC t u Ht Hs; induction Hs; auto. apply IHHs; eapply snc_reduce; eauto. Qed.
Lemma sn_steps t u : CandidateSN t -> ContractSteps t u -> CandidateSN u.
Proof. apply (snc_steps _ snc_all_SN). Qed.
Lemma snc_parallel_steps R : SNCandidate R -> forall t u, R t -> Steps t u -> R u.
Proof. intros HC t u Ht Hs; eapply snc_steps; eauto using parallel_steps_sequentialize. Qed.

(** A beta-expansion theorem that does not hide divergence in annotations or
    arguments. The final premise is stable under taking any reduct of the
    uncontracted body or argument. *)
Theorem snc_beta_expansion R b xs M p :
  SNCandidate R ->
  Forall CandidateSN xs -> CandidateSN M -> CandidateSN p ->
  (forall M' p' U, ContractSteps M M' -> ContractSteps p p' ->
     sub (binder_axis b) p' 0 M' = Some U -> R U) ->
  R (cell_apply (binder_axis b) p |>> (mkCell (Positive b Lambda) xs |>> M)).
Proof.
  intros HC Hxs HM Hp. apply list_sn_forall in Hxs.
  revert M HM p Hp. induction Hxs as [xs Hxs IHxs].
  intros M HM.
  induction HM as [M HM IHM]; intros p Hp.
  induction Hp as [p Hp IHp]; intros HB.
  apply (snc_neutral _ HC); [constructor|].
  intros U HU. apply app_contract_inv in HU.
  destruct HU as [[B [HB' Hsub]]|[[F [HF ->]]|[p' [Hp' ->]]]].
  - rewrite peel_prepend in HB'; cbn [shape].
    assert (E : axis_eqb (binder_axis b) (binder_axis b) = true)
      by (destruct b; reflexivity).
    change ((if axis_eqb (binder_axis b) (binder_axis b) then Some M else None) = Some B) in HB'.
    rewrite E in HB'. inversion HB'; subst B.
    eapply HB; [constructor|constructor|exact Hsub].
  - apply positive_contract_inv in HF.
    destruct HF as [[M' [HM' ->]]|[ys [Hys ->]]].
    + eapply IHM; [exact HM'|constructor; exact Hp|].
      intros M'' p'' U HMM' Hpp' Hsub.
      eapply HB; [eapply cs_next; eauto|exact Hpp'|exact Hsub].
    + eapply IHxs; [exact Hys|constructor; exact HM|constructor; exact Hp|exact HB].
  - apply IHp; [exact Hp'|].
    intros M' p'' U HMM' Hpp' Hsub.
    eapply HB; [exact HMM'|eapply cs_next; eauto|exact Hsub].
Qed.

(** Direct beta contracts a visible lambda. The kernel's peeled-beta rule
    also skips seals; each such shortcut factors into a nonempty sequence
    of these direct contractions on structural syntax. *)
Inductive DirectContract : tm -> tm -> Prop :=
| dc_seal mode M : DirectContract (cell_seal mode |>> M) M
| dc_beta b xs p M U : sub (binder_axis b) p 0 M = Some U ->
    DirectContract (cell_apply (binder_axis b) p |>> (mkCell (Positive b Lambda) xs |>> M)) U
| dc_tail c M N : DirectContract M N -> DirectContract (c |>> M) (c |>> N)
| dc_arg sh pre post p q M : DirectContract p q ->
    DirectContract (mkCell sh (pre++p::post) |>> M) (mkCell sh (pre++q::post) |>> M).

Inductive DirectStar : tm -> tm -> Prop :=
| ds_refl M : DirectStar M M
| ds_next M N U : DirectContract M N -> DirectStar N U -> DirectStar M U.
Inductive DirectPlus : tm -> tm -> Prop :=
| dp_one M N : DirectContract M N -> DirectPlus M N
| dp_next M N U : DirectContract M N -> DirectPlus N U -> DirectPlus M U.

Lemma direct_sound M N : DirectContract M N -> Contract1 M N.
Proof.
  induction 1; eauto using contract1_seal,contract1_tail,contract1_arg.
  eapply contract1_beta; [rewrite peel_prepend; destruct b; reflexivity|eauto].
Qed.
Lemma direct_star_tail c M N : DirectStar M N -> DirectStar (c |>> M) (c |>> N).
Proof. induction 1; eauto using ds_refl,ds_next,dc_tail. Qed.
Lemma direct_star_plus M N U : DirectStar M N -> DirectPlus N U -> DirectPlus M U.
Proof. induction 1; eauto using dp_next. Qed.
Lemma direct_plus_tail c M N : DirectPlus M N -> DirectPlus (c |>> M) (c |>> N).
Proof. induction 1; eauto using dp_one,dp_next,dc_tail. Qed.
Lemma direct_plus_arg sh pre post p q M : DirectPlus p q ->
  DirectPlus (mkCell sh (pre++p::post) |>> M) (mkCell sh (pre++q::post) |>> M).
Proof. induction 1; eauto using dp_one,dp_next,dc_arg. Qed.

Lemma peel_direct_exposes a M :
  structuralb M = true -> forall B, peel a M = Some B ->
  exists b xs, binder_axis b=a /\ DirectStar M (mkCell (Positive b Lambda) xs |>> B).
Proof.
  induction M as [hd|c M Hall IH] using tape_ind; intros H B E; [discriminate|].
  rewrite structuralb_prepend in H. rewrite peel_prepend in E.
  apply andb_true_iff in H as [Hc HM].
  apply andb_true_iff in Hc as [Ha _].
  destruct c as [sh xs]; destruct sh as [mode|b r|ax]; cbn [shape] in E,Ha; try discriminate.
  - destruct xs; [|discriminate].
    destruct (IH HM B E) as [b [xs [Hb HS]]].
    exists b,xs; split; [exact Hb|]. eapply ds_next; [apply dc_seal|exact HS].
  - destruct r; try discriminate.
    destruct (axis_eqb a (binder_axis b)) eqn:Ea; try discriminate.
    inversion E; subst B.
    assert (Haxis : binder_axis b = a) by (destruct a,b; try discriminate; reflexivity).
    exists b,xs; split; [exact Haxis|constructor].
Qed.

Lemma contract1_preserves_structural M N :
  Contract1 M N -> structuralb M = true -> structuralb N = true.
Proof.
  induction 1 as [mode M|a p M B R Hpeel Hsub|c M N H IH|sh pre post p q M H IH]; intro Hs.
  - now rewrite structuralb_prepend in Hs.
  - unfold sub,sub_at,checked in Hsub; destruct (sub_at_raw _ _ _ _ _) as [u|] eqn:E; simpl in Hsub; try discriminate.
    destruct (structuralb u) eqn:Eu; inversion Hsub; subst; auto.
  - rewrite structuralb_prepend in Hs |- *. apply andb_true_iff in Hs as [Hc HM].
    apply andb_true_iff; auto.
  - rewrite structuralb_prepend in Hs |- *; cbn [shape args] in *.
    rewrite !length_app, !forallb_app in *; simpl in *.
    apply andb_true_iff in Hs as [Hcell HM]. apply andb_true_iff in Hcell as [Ha Hargs].
    apply andb_true_iff in Hargs as [Hpre Hrest]. apply andb_true_iff in Hrest as [Hp Hpost].
    rewrite Ha,Hpre,(IH Hp),Hpost,HM; reflexivity.
Qed.

Theorem contract1_direct_plus M N : structuralb M = true -> Contract1 M N -> DirectPlus M N.
Proof.
  intros HM H; induction H as [mode M|a p M B R Hpeel Hsub|c M N H IH|sh pre post p q M H IH].
  - apply dp_one,dc_seal.
  - rewrite structuralb_prepend in HM. apply andb_true_iff in HM as [_ HM].
    destruct (peel_direct_exposes _ _ HM _ Hpeel) as [b [xs [Hb HS]]].
    subst a. eapply direct_star_plus; [apply direct_star_tail; exact HS|].
    apply dp_one,dc_beta; exact Hsub.
  - apply direct_plus_tail,IH. rewrite structuralb_prepend in HM; now apply andb_true_iff in HM as [_ HM].
  - apply direct_plus_arg,IH.
    rewrite structuralb_prepend in HM; cbn [shape args] in HM.
    apply andb_true_iff in HM as [Hc _]; apply andb_true_iff in Hc as [_ Hargs].
    rewrite forallb_app in Hargs. apply andb_true_iff in Hargs as [_ Hrest].
    simpl in Hrest; now apply andb_true_iff in Hrest as [Hp _].
Qed.

Definition DirectSN M := Acc (fun N M => DirectContract M N) M.
Lemma direct_sn_plus_accessible M : DirectSN M -> Acc (fun N M => DirectPlus M N) M.
Proof.
  intros H; induction H as [M HM IH].
  constructor; intros U HU. inversion HU; subst.
  - now apply IH.
  - eapply Acc_inv; [eapply IH; eauto|eauto].
Qed.
Theorem direct_sn_full M : structuralb M=true -> DirectSN M -> CandidateSN M.
Proof.
  intros HM HS. apply direct_sn_plus_accessible in HS.
  revert HM. induction HS as [M Hsn IH]; intro HM.
  constructor; intros N HN. apply IH.
  - now apply contract1_direct_plus.
  - eapply contract1_preserves_structural; eauto.
Qed.
Theorem full_sn_direct M : CandidateSN M -> DirectSN M.
Proof.
  intro H; induction H as [M H IH].
  constructor; intros N E; apply IH; now apply direct_sound.
Qed.

(** Open candidates admit inert free term neutrals, but no free stage
    variables and no uninstantiated local indices. *)
From VTape Require Import Canonicity NativeCanonicityScope.

Definition open_depth := depth4 0 0 1 0.
Definition OpenTerm t := scoped Term open_depth t = true.
Definition OpenArg a p := scoped a open_depth p = true.
Definition OpenSN t := OpenTerm t /\ CandidateSN t.
Record OpenSNCandidate (R : SNPred) : Prop := {
  osnc_sn : forall t, R t -> OpenSN t;
  osnc_reduce : forall t u, R t -> Contract1 t u -> R u;
  osnc_neutral : forall t, OpenTerm t -> SNNeutral t ->
    (forall u, Contract1 t u -> R u) -> R t
}.
Lemma open_contract_preserves a M N :
  OpenArg a M -> Contract1 M N -> OpenArg a N.
Proof.
  intros HM HN. unfold OpenArg in *.
  eapply native_step_preserves_scoped; [|exact HM].
  eapply contract1_sound; [exact HN| |exact HM].
  intros []; simpl; lia.
Qed.
Lemma open_term_contract_preserves M N :
  OpenTerm M -> Contract1 M N -> OpenTerm N.
Proof. exact (open_contract_preserves Term M N). Qed.
Lemma open_application a p M :
  OpenArg a p -> OpenTerm M -> OpenTerm (cell_apply a p |>> M).
Proof.
  unfold OpenArg,OpenTerm; intros Hp HM; rewrite scoped_prepend.
  assert (Htail : scoped Term (run_action (shape_action (Negative a)) open_depth) M=true).
  { eapply scoped_mono_native; [|exact HM]. intro b; rewrite negative_scope_identity; lia. }
  destruct a; simpl in Hp |- *; rewrite Hp; exact Htail.
Qed.
Lemma osnc_all_OpenSN : OpenSNCandidate OpenSN.
Proof.
  constructor.
  - exact (fun _ H=>H).
  - intros t u [Ho HS] E; split; eauto using open_term_contract_preserves,candidate_sn_red.
  - intros t Ht _ Hred; split; [exact Ht|].
    constructor; intros u H; exact (proj2 (Hred u H)).
Qed.
Lemma osnc_free_var R : OpenSNCandidate R -> forall x, R (var (FVar x)).
Proof.
  intros HR x. apply (osnc_neutral _ HR); [reflexivity|constructor|].
  intros u H. inversion H; subst; match goal with
  | E : ?c |>> ?m = var _ |- _ => destruct m; discriminate
  | E : var _ = ?c |>> ?m |- _ => destruct m; discriminate
  end.
Qed.
Lemma osnc_steps R : OpenSNCandidate R -> forall t u, R t -> ContractSteps t u -> R u.
Proof. intros HC t u Ht Hs; induction Hs; auto. apply IHHs; eapply osnc_reduce; eauto. Qed.
Lemma osnc_parallel_steps R : OpenSNCandidate R -> forall t u, R t -> Steps t u -> R u.
Proof. intros HC t u Ht Hs; eapply osnc_steps; eauto using parallel_steps_sequentialize. Qed.
Lemma osnc_seal R : OpenSNCandidate R -> forall mode M, OpenTerm (cell_seal mode |>> M) ->
  R M -> R (cell_seal mode |>> M).
Proof.
  intros HR mode M Hopen HM. pose proof (proj2 (osnc_sn _ HR _ HM)) as Hsn.
  revert Hopen HM. induction Hsn as [M HS IH]; intros Hopen HM.
  apply (osnc_neutral _ HR); [exact Hopen|constructor|].
  intros N H; apply seal_contract_inv in H as [->|[M' [HM' ->]]]; auto.
  apply IH; [exact HM'| |eapply osnc_reduce; eauto].
  eapply open_term_contract_preserves; [exact Hopen|apply contract1_tail; exact HM'].
Qed.

Definition open_sn_product a RA RB f :=
  OpenTerm f /\ sn_product a RA RB f.
Theorem open_sn_product_candidate a RA RB :
  (exists p, RA p) ->
  (forall p, RA p -> OpenArg a p /\ CandidateSN p) ->
  (forall p q, RA p -> Contract1 p q -> RA q) ->
  (forall p, RA p -> OpenSNCandidate (RB p)) ->
  (forall p q, RA p -> Contract1 p q -> forall t, RB p t <-> RB q t) ->
  OpenSNCandidate (open_sn_product a RA RB).
Proof.
  intros [w Hw] Hsn Hred Hcan Hcoh.
  constructor; unfold open_sn_product, sn_product.
  - intros t [Hopen Ht]. split; [exact Hopen|].
    apply (sn_tail (cell_apply a w)).
    exact (proj2 (osnc_sn _ (Hcan _ Hw) _ (Ht _ Hw))).
  - intros t u [Hopen Ht] Htu. split; [eauto using open_term_contract_preserves|].
    intros p Hp. eapply osnc_reduce; [apply Hcan; exact Hp|apply Ht; exact Hp|].
    now apply contract1_tail.
  - intros t Hopen Hneu Ht. split; [exact Hopen|].
    intros p Hp. pose proof (proj2 (Hsn _ Hp)) as HS. revert Hp.
    induction HS as [p HS IH]; intro Hp.
    apply (osnc_neutral _ (Hcan _ Hp)).
    + apply open_application; [exact (proj1 (Hsn _ Hp))|exact Hopen].
    + constructor.
    + intros N H. apply app_contract_inv in H.
      destruct H as [[B [HB Hsub]]|[[t' [Ht' ->]]|[q [Hq ->]]]].
      * destruct (neutral_peel_contract _ _ _ Hneu HB) as [t' [Ht' HB']].
        eapply osnc_reduce; [apply Hcan; exact Hp|exact (proj2 (Ht _ Ht') _ Hp)|].
        eapply contract1_beta; eauto.
      * exact (proj2 (Ht _ Ht') _ Hp).
      * apply (proj2 (Hcoh _ _ Hp Hq _)).
        apply IH; [exact Hq|eapply Hred; eauto].
Qed.

Theorem osnc_beta_expansion R b xs M p :
  OpenSNCandidate R ->
  Forall CandidateSN xs -> CandidateSN M -> CandidateSN p ->
  OpenTerm (cell_apply (binder_axis b) p |>> (mkCell (Positive b Lambda) xs |>> M)) ->
  (forall M' p' U, ContractSteps M M' -> ContractSteps p p' ->
     sub (binder_axis b) p' 0 M' = Some U -> R U) ->
  R (cell_apply (binder_axis b) p |>> (mkCell (Positive b Lambda) xs |>> M)).
Proof.
  intros HC Hxs HM Hp. apply list_sn_forall in Hxs.
  revert M HM p Hp. induction Hxs as [xs Hxs IHxs].
  intros M HM.
  induction HM as [M HM IHM]; intros p Hp.
  induction Hp as [p Hp IHp]; intros Hopen HB.
  apply (osnc_neutral _ HC); [exact Hopen|constructor|].
  intros U HU. pose proof (open_term_contract_preserves _ _ Hopen HU) as HUopen.
  apply app_contract_inv in HU.
  destruct HU as [[B [HB' Hsub]]|[[F [HF ->]]|[p' [Hp' ->]]]].
  - rewrite peel_prepend in HB'; cbn [shape].
    assert (E : axis_eqb (binder_axis b) (binder_axis b) = true)
      by (destruct b; reflexivity).
    change ((if axis_eqb (binder_axis b) (binder_axis b) then Some M else None) = Some B) in HB'.
    rewrite E in HB'. inversion HB'; subst B.
    eapply HB; [constructor|constructor|exact Hsub].
  - apply positive_contract_inv in HF.
    destruct HF as [[M' [HM' ->]]|[ys [Hys ->]]].
    + eapply IHM; [exact HM'|constructor; exact Hp|exact HUopen|].
      intros M'' p'' U HMM' Hpp' Hsub.
      eapply HB; [eapply cs_next; eauto|exact Hpp'|exact Hsub].
    + eapply IHxs; [exact Hys|constructor; exact HM|constructor; exact Hp|exact HUopen|exact HB].
  - apply IHp; [exact Hp'|exact HUopen|].
    intros M' p'' U HMM' Hpp' Hsub.
    eapply HB; [exact HMM'|eapply cs_next; eauto|exact Hsub].
Qed.

(** Head-normal neutral syntax is stable under reducing annotations and
    other non-head redexes. This includes stuck applications whose head is
    not a variable: CR3 cannot assume a typing derivation. *)
Lemma contract_leaf_absurd h N : ~ Contract1 (Node [] h) N.
Proof.
  intro H. inversion H; subst; match goal with
  | E : ?c |>> ?m = Node [] _ |- _ => destruct m; discriminate
  | E : Node [] _ = ?c |>> ?m |- _ => destruct m; discriminate
  end.
Qed.

Lemma headnormal_contract_stable M :
  HeadNormal M -> forall N, Contract1 M N ->
  HeadNormal N /\ forall a, (peel a M = None <-> peel a N = None).
Proof.
  induction 1 as [h|b r xs M|a p M HM IH E]; intros N H.
  - contradiction (contract_leaf_absurd h N H).
  - apply positive_contract_inv in H.
    destruct H as [[M' [_ ->]]|[ys [_ ->]]]; split; [constructor| |constructor|];
    intro a; rewrite !peel_prepend; cbn [shape]; destruct r; auto;
    destruct (axis_eqb a (binder_axis b)); split; congruence.
  - apply app_contract_inv in H.
    destruct H as [[B [HB _]]|[[M' [HM' ->]]|[q [Hq ->]]]]; try congruence.
    + destruct (IH _ HM') as [HN Hpeel]. split.
      * apply hn_negative; [exact HN|now apply Hpeel].
      * intro b; rewrite !peel_prepend; reflexivity.
    + split; [now apply hn_negative|intro b; rewrite !peel_prepend; reflexivity].
Qed.

Lemma headnormal_steps_stable M N :
  HeadNormal M -> ContractSteps M N -> HeadNormal N.
Proof. intros HM H; induction H; auto; apply IHContractSteps; exact (proj1 (headnormal_contract_stable _ HM _ H)). Qed.

Lemma neutral_headnormal_contract M N :
  HeadNormal M -> SNNeutral M -> Contract1 M N -> SNNeutral N.
Proof.
  intros HN Hneu. destruct Hneu; intro H.
  - contradiction (contract_leaf_absurd _ _ H).
  - pose proof (proj2 (headnormal_negative_inv _ _ _ HN)) as E.
    apply app_contract_inv in H. destruct H as [[B [HB _]]|[[M' [_ ->]]|[q [_ ->]]]]; try congruence; constructor.
  - contradiction (headnormal_seal_absurd _ _ HN).
Qed.
Lemma neutral_headnormal_steps M N :
  HeadNormal M -> SNNeutral M -> ContractSteps M N -> HeadNormal N /\ SNNeutral N.
Proof.
  intros HM Hneu HS. induction HS; auto.
  apply IHHS; [exact (proj1 (headnormal_contract_stable _ HM _ H))|eapply neutral_headnormal_contract; eauto].
Qed.

Definition NeutralTypeHead t := HeadNormal t /\ SNNeutral t.
Lemma neutral_type_steps M N : NeutralTypeHead M -> ContractSteps M N -> NeutralTypeHead N.
Proof. intros [HM HN] HS; exact (neutral_headnormal_steps _ _ HM HN HS). Qed.
Lemma neutral_type_parallel_steps M N : NeutralTypeHead M -> Steps M N -> NeutralTypeHead N.
Proof. intros HM HS; apply neutral_type_steps with (M:=M); [exact HM|now apply parallel_steps_sequentialize]. Qed.
Lemma neutral_type_not_universe t s : NeutralTypeHead t -> t <> univ s.
Proof.
  intros [_ H] ->. inversion H; subst; try discriminate.
  all: match goal with
  | E : ?c |>> ?m = univ _ |- _ => destruct m; discriminate
  | E : univ _ = ?c |>> ?m |- _ => destruct m; discriminate
  end.
Qed.
Lemma neutral_type_not_pi t d B : NeutralTypeHead t -> t <> domain_cell Pi d |>> B.
Proof.
  intros [_ H] ->. inversion H; subst.
  - destruct B; discriminate.
  - match goal with E : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in E as [E _]; destruct d; discriminate E end.
  - match goal with E : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in E as [E _]; destruct d; discriminate E end.
Qed.

(** Dependent lambda introduction for strong open candidates. In contrast
    to weak-head expansion, body and annotations are required to be SN.
    Candidate interpretations of reducts of the instantiated body and
    coherence along reductions of the argument give the hereditary beta
    premise used by [osnc_beta_expansion]. *)
Lemma predicate_steps_closed (R : SNPred) :
  (forall p q, R p -> Contract1 p q -> R q) ->
  forall p q, R p -> ContractSteps p q -> R q.
Proof. intros H p q Hp HS; induction HS; auto. apply IHHS; eauto. Qed.
Lemma candidate_family_steps_back (RA : SNPred) (RB : tm -> SNPred) :
  (forall p q, RA p -> Contract1 p q -> RA q) ->
  (forall p q, RA p -> Contract1 p q -> forall M, RB p M <-> RB q M) ->
  forall p q, RA p -> ContractSteps p q -> forall M, RB q M -> RB p M.
Proof.
  intros Hrad Hcoh p q Hp HS. induction HS; auto.
  intros X HM. apply (proj2 (Hcoh _ _ Hp H _)).
  apply IHHS; [eauto|exact HM].
Qed.

Theorem open_sn_lambda_intro b xs M RA RB :
  OpenTerm (mkCell (Positive b Lambda) xs |>> M) ->
  Forall CandidateSN xs -> CandidateSN M ->
  (forall p, RA p -> OpenArg (binder_axis b) p /\ CandidateSN p) ->
  (forall p q, RA p -> Contract1 p q -> RA q) ->
  (forall p, RA p -> OpenSNCandidate (RB p)) ->
  (forall p q, RA p -> Contract1 p q -> forall t, RB p t <-> RB q t) ->
  (forall p, RA p -> forall M' U, ContractSteps M M' ->
      sub (binder_axis b) p 0 M' = Some U -> RB p U) ->
  open_sn_product (binder_axis b) RA RB (mkCell (Positive b Lambda) xs |>> M).
Proof.
  intros Hopen Hxs HM Hsn Hrad Hcan Hcoh Hbody.
  split; [exact Hopen|]. unfold sn_product.
  intros p Hp. destruct (Hsn _ Hp) as [Hpa Hps].
  eapply osnc_beta_expansion; [exact (Hcan _ Hp)|exact Hxs|exact HM|exact Hps| |].
  - now apply open_application.
  - intros M' p' U HM' Hp' Hu.
    eapply candidate_family_steps_back; [exact Hrad|exact Hcoh|exact Hp|exact Hp'|].
    eapply Hbody; [eapply predicate_steps_closed; eauto|exact HM'|exact Hu].
Qed.

(** Open semantic substitutions preserve the same raw conversion and scope
    laws as the closed semantics, allowing inert term neutrals. *)
From VTape Require Import NativeCanonicityProgress NativeTypingScopeTransfer NativeKernelEquivalence NativeOperationsEquivalence
  AlgebraicEncoding AlgebraicEquivalence NativeLocalInstantiation NativeReducibility.
From VTape Require ScopeSub Confluence AlgebraicBridge.
Import Encoding.

Lemma open_stage_literal p : OpenArg Stage p -> exists i, p=stage (literal_stage i).
Proof.
  destruct p as [cs [[|] [[tier|[x|i]] off]|v]]; destruct cs; try discriminate.
  intros _. exists (Ord tier off); reflexivity.
Qed.
Lemma open_stage_legacy p : OpenArg Stage p -> O.H_scoped 1 1 0 0 0 (erase p)=0.
Proof.
  intro H; destruct (open_stage_literal p H) as [i ->].
  apply (proj1 (native_scoped_equiv _ Stage (depth4 1 0 0 0))); reflexivity.
Qed.
Lemma open_term_raw p : OpenArg Term p -> raw_wf p.
Proof. intro H. eapply scoped_to_raw; [|exact H]. intros []; simpl; lia. Qed.

Lemma open_pi_sub d B p U :
  OpenTerm (domain_cell Pi d |>> B) -> OpenArg (domain_axis d) p ->
  sub (domain_axis d) p 0 B=Some U -> OpenTerm U.
Proof.
  unfold OpenTerm,OpenArg,open_depth; intros Hs Hp Hsub.
  rewrite scoped_prepend in Hs. apply andb_true_iff in Hs as [_ Hbody].
  destruct d as [d|A].
  - eapply native_sub_stage_scoped; [exact Hp| |exact Hsub].
    eapply scoped_mono_native; [|exact Hbody].
    destruct d as [lim up ls]; destruct lim; intros [[]|[]]; vm_compute; lia.
  - eapply native_sub_term_scoped; [exact Hp| |exact Hsub].
    eapply scoped_mono_native; [|exact Hbody].
    intros [[]|[]]; vm_compute; lia.
Qed.

Lemma open_sub_preserves_raw a p M N :
  OpenArg a p -> raw_wf M -> sub a p 0 M = Some N -> raw_wf N.
Proof.
  intros HP HM E.
  apply AlgebraicBridge.raw_wf_equiv in HM.
  apply (proj2 (AlgebraicBridge.raw_wf_equiv N)).
  rewrite sub_reference in E; apply AlgebraicBridge.sub_erase in E as [_ E].
  rewrite E. destruct a; cbn [axis_num].
  - pose proof (open_stage_legacy p HP) as Hp.
    rewrite ScopeSub.sub_2_eq. eapply ScopeSub.wf_raw_sub_at_2; [exact Hp|exact HM].
  - pose proof (open_term_raw p HP) as Hr.
    apply AlgebraicBridge.raw_wf_equiv in Hr. rewrite ScopeSub.sub_4_eq.
    now apply ScopeSub.wf_raw_sub_at_4.
Qed.

Lemma open_sub_step a p M N U V :
  OpenArg a p -> Step M N ->
  sub a p 0 M = Some U -> sub a p 0 N = Some V -> Step U V.
Proof.
  intros HP HS HU HV.
  assert (Hpp : Step p p) by (apply (scoped_reflexive_native p a open_depth); [intros []; simpl; lia|exact HP]).
  apply native_step_equiv in HS,Hpp. apply native_step_equiv.
  rewrite sub_reference in HU,HV.
  apply AlgebraicBridge.sub_erase in HU as [_ HU].
  apply AlgebraicBridge.sub_erase in HV as [_ HV].
  rewrite HU,HV. destruct a; cbn [axis_num].
  - eapply Confluence.pstep_sub_2; [exact (open_stage_legacy p HP)|exact Hpp|exact HS].
  - pose proof (open_term_raw p HP) as Hr.
    apply AlgebraicBridge.raw_wf_equiv in Hr. eapply Confluence.pstep_sub_4; eauto.
Qed.

Lemma open_sub_steps a p M N :
  OpenArg a p -> raw_wf M -> Steps M N ->
  forall U V, sub a p 0 M = Some U -> sub a p 0 N = Some V -> Steps U V.
Proof.
  intros HP HM HS. induction HS; intros U V HU HV.
  - rewrite HU in HV; inversion HV; constructor.
  - assert (Hraw : raw_wf u) by (eapply native_step_preserves_raw; eauto).
    destruct (sub_scoped_raw_total a p u) as [W [HW _]].
    { exists open_depth; exact HP. }
    { exact Hraw. }
    eapply steps_next; [eapply open_sub_step; eauto|eapply IHHS; eauto].
Qed.

Theorem open_sub_conv a p M N U V :
  OpenArg a p -> Conv M N ->
  sub a p 0 M = Some U -> sub a p 0 N = Some V -> Conv U V.
Proof.
  intros HP [HM [HN [W [HW [HMW HNW]]]]] HU HV.
  destruct (sub_scoped_raw_total a p W) as [Z [HZ _]].
  { exists open_depth; exact HP. }
  { exact HW. }
  split; [exact (open_sub_preserves_raw a p M U HP HM HU)|split; [exact (open_sub_preserves_raw a p N V HP HN HV)|]].
  exists Z; split; [exact (open_sub_preserves_raw a p W Z HP HW HZ)|].
  split; [exact (open_sub_steps a p M W HP HM HMW U Z HU HZ)|exact (open_sub_steps a p N W HP HN HNW V Z HV HZ)].
Qed.
