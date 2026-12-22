From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityShapes NativeCanonicity
  NativePiInversion NativeReducibility NativeReducibilityTower.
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

From VTape Require Import Canonicity NativeReducibilityTransfer NativeLocalInstantiation.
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
