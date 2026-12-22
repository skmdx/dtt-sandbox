From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceStrongNormalization SurfaceOpenSubstitution
 SurfaceCoherence SurfaceReductionReflection.
Module S := Surface.
Definition BetaConv M N := exists w, BetaSteps M w /\ BetaSteps N w.
Definition BetaNormal t := forall u, ~ Beta1 t u.
Lemma beta_confluence M N P :
  BetaSteps M N -> BetaSteps M P -> exists w, BetaSteps N w /\ BetaSteps P w.
Proof.
  intros HN HP; destruct (every_source_scoped M) as [n Hscope].
  destruct (surface_confluence n _ _ _ Hscope
    (beta_steps_parallel _ _ _ Hscope HN) (beta_steps_parallel _ _ _ Hscope HP)) as [w [Hw Hw']].
  exists w; split; eauto using parallel_steps_beta.
Qed.
Lemma bconv_sym M N : BetaConv M N -> BetaConv N M.
Proof. intros [w [H1 H2]]; exists w; auto. Qed.
Lemma bconv_trans M N P : BetaConv M N -> BetaConv N P -> BetaConv M P.
Proof.
  intros [u [HM HNu]] [v [HNv HP]].
  destruct (beta_confluence _ _ _ HNu HNv) as [w [Hu Hv]].
  exists w; split; eauto using beta_steps_trans.
Qed.
Lemma bconv_steps M N : BetaSteps M N -> BetaConv M N.
Proof. intro H; exists N; split; auto using beta_steps_refl. Qed.
Lemma bconv_refl M : BetaConv M M.
Proof. exists M; split; constructor. Qed.

Lemma beta_pi_steps A B t : BetaSteps (S.Pi A B) t ->
 exists C D, t = S.Pi C D /\ BetaSteps A C /\ BetaSteps B D.
Proof.
  intro H; destruct (every_source_scoped (S.Pi A B)) as [n Hs].
  pose proof (beta_steps_parallel _ _ _ Hs H) as HP.
  destruct (source_pi_steps _ _ _ _ HP) as [C [D [-> [HA HB]]]].
  exists C,D; repeat split; eauto using parallel_steps_beta.
Qed.
Lemma beta_normal_steps M N : BetaNormal M -> BetaSteps M N -> N=M.
Proof. intros HN HS; destruct HS as [t|t u v H1 H2]; [reflexivity|exfalso; exact (HN u H1)]. Qed.
Lemma beta_type_steps i t : BetaSteps (S.TypeAt i) t -> t=S.TypeAt i.
Proof. intro H; eapply beta_normal_steps; [exact (beta_type_absurd i)|exact H]. Qed.
Lemma bconv_univ_inv i j : BetaConv (S.TypeAt i) (S.TypeAt j) -> i=j.
Proof. intros [w [H1 H2]]; apply beta_type_steps in H1,H2; congruence. Qed.
Lemma bconv_univ_pi i A B : ~ BetaConv (S.TypeAt i) (S.Pi A B).
Proof. intros [w [H1 H2]]; apply beta_type_steps in H1; apply beta_pi_steps in H2 as [C [D [E _]]]; congruence. Qed.
Lemma bconv_neutral_univ M i : Neutral M -> BetaNormal M -> ~ BetaConv M (S.TypeAt i).
Proof. intros Hn Hnorm [w [HA HB]]; apply (beta_normal_steps _ _ Hnorm) in HA; apply beta_type_steps in HB; assert (M = S.TypeAt i) by congruence; now rewrite H in Hn. Qed.
Lemma bconv_neutral_pi M A B : Neutral M -> BetaNormal M -> ~ BetaConv M (S.Pi A B).
Proof. intros Hn Hnorm [w [HA HB]]; apply (beta_normal_steps _ _ Hnorm) in HA; apply beta_pi_steps in HB as [C [D [E _]]]; assert (M = S.Pi C D) by congruence; now rewrite H in Hn. Qed.
Lemma beta_sub_body_steps p M N k : BetaSteps M N -> BetaSteps (S.sub p k M) (S.sub p k N).
Proof. induction 1; eauto using beta_steps_refl,beta_steps_trans,beta_sub_body. Qed.
Lemma bconv_pi_inv A B C D : BetaConv (S.Pi A B) (S.Pi C D) ->
  BetaConv A C /\ forall p, BetaConv (S.sub p 0 B) (S.sub p 0 D).
Proof.
  intros [w [H1 H2]].
  apply beta_pi_steps in H1 as [A' [B' [H1 [HA HB]]]].
  apply beta_pi_steps in H2 as [C' [D' [H2 [HC HD]]]].
  assert (S.Pi A' B' = S.Pi C' D') by congruence; inversion H; subst.
  split; [exists C'; auto|intro p; exists (S.sub p 0 D'); split; now apply beta_sub_body_steps].
Qed.

Definition StrongPred := S.Expr -> Prop.
Definition StrongLower := nat -> S.Expr -> StrongPred -> Prop.
Inductive StrongRedTy (n:nat) (lower:StrongLower) : S.Expr -> StrongPred -> Prop :=
| sr_univ i : i<n -> StrongRedTy n lower (S.TypeAt i) (fun t => exists R, lower i t R)
| sr_pi A B RA RB : StrongRedTy n lower A RA -> SN B ->
    (forall p, RA p -> StrongRedTy n lower (S.sub p 0 B) (RB p)) ->
    StrongRedTy n lower (S.Pi A B) (DepProduct RA RB)
| sr_neutral A : Neutral A -> BetaNormal A -> StrongRedTy n lower A SN
| sr_expand A B R : SN A -> BetaSteps A B -> StrongRedTy n lower B R -> StrongRedTy n lower A R
| sr_ext A R Q : StrongRedTy n lower A R -> (forall t, R t <-> Q t) -> StrongRedTy n lower A Q.
Fixpoint strong_tower n : StrongLower :=
  match n with 0 => fun _ _ _ => False | Datatypes.S m =>
    fun i => if i =? m then StrongRedTy m (strong_tower m) else strong_tower m i
  end.
Definition StrongAt n := StrongRedTy n (strong_tower n).
Lemma strong_tower_lt n i : i<n -> strong_tower n i = StrongAt i.
Proof.
  revert i; induction n as [|n IH]; intros i H; [lia|].
  cbn [strong_tower]; destruct (i =? n) eqn:E.
  - apply Nat.eqb_eq in E; subst; reflexivity.
  - apply IH; apply Nat.eqb_neq in E; lia.
Qed.
Theorem strong_at_mono n m A R : n<=m -> StrongAt n A R -> StrongAt m A R.
Proof.
  intros Hnm H; change (StrongRedTy n (strong_tower n) A R) in H.
  remember (strong_tower n) as L eqn:EL in H.
  induction H as [i Hi|A B RA RB HRA IHA HSN HB IHB|A HN Hnorm|A B R HSN HS HR IHR|A R Q HR IHR Hext].
  - rewrite EL, (strong_tower_lt n i Hi), <- (strong_tower_lt m i) by lia. apply sr_univ; lia.
  - apply sr_pi; eauto.
  - now apply sr_neutral.
  - eapply sr_expand; eauto.
  - eapply sr_ext; eauto.
Qed.
Theorem strong_type_sn n L A R : StrongRedTy n L A R -> SN A.
Proof.
  induction 1 as [i Hi|A B RA RB HRA IHA HSN HB IHB|A HN Hnorm|A B R HSN HS HR IHR|A R Q HR IHR Hext].
  - apply sn_type.
  - exact (sn_bind_intro S.PiRole _ _ IHA HSN).
  - constructor; intros u Hu; exfalso; exact (Hnorm u Hu).
  - exact HSN.
  - exact IHR.
Qed.
Theorem strong_forward n L A R : StrongRedTy n L A R -> forall T,
  BetaSteps A T -> StrongRedTy n L T R.
Proof.
  induction 1 as [i Hi|A B RA RB HRA IHA HSN HB IHB|A HN Hnorm|A B R HSN HS HR IHR|A R Q HR IHR Hext]; intros T HAT.
  - apply beta_type_steps in HAT; subst T; now apply sr_univ.
  - apply beta_pi_steps in HAT as [C [D [-> [HAC HBD]]]].
    apply sr_pi; [eauto|eauto using sn_steps|].
    intros p Hp; apply IHB; [exact Hp|now apply beta_sub_body_steps].
  - apply (beta_normal_steps _ _ Hnorm) in HAT; subst T; now apply sr_neutral.
  - destruct (beta_confluence _ _ _ HS HAT) as [w [HBw HTw]].
    eapply sr_expand; eauto using sn_steps.
  - eapply sr_ext; eauto.
Qed.

Theorem strong_view n L A R : StrongRedTy n L A R ->
  (exists i, i<n /\ BetaSteps A (S.TypeAt i) /\ forall t, R t <-> exists Q, L i t Q) \/
  (exists B C RA RB, BetaSteps A (S.Pi B C) /\ StrongRedTy n L B RA /\
     (forall p, RA p -> StrongRedTy n L (S.sub p 0 C) (RB p)) /\
     (forall t, R t <-> DepProduct RA RB t)) \/
  (exists N, BetaSteps A N /\ Neutral N /\ BetaNormal N /\ forall t, R t <-> SN t).
Proof.
  induction 1 as [i Hi|A B RA RB HRA IHA HSN HB IHB|A HN Hnorm|A B R HSN HS HR IHR|A R Q HR IHR Hext].
  - left; exists i; split; [exact Hi|split; [constructor|intro; reflexivity]].
  - right; left; exists A,B,RA,RB; split; [constructor|split; [exact HRA|split; [exact HB|intro; reflexivity]]].
  - right; right; exists A; split; [constructor|split; [exact HN|split; [exact Hnorm|intro; reflexivity]]].
  - destruct IHR as [[i [Hi [Hstep Hpred]]]|[[C [D [RA [RB [Hstep [Hdom [Hcod Hpred]]]]]]]|[N [Hstep [Hn [Hnor Hpred]]]]]].
    + left; exists i; split; [exact Hi|split; [eauto using beta_steps_trans|exact Hpred]].
    + right; left; exists C,D,RA,RB; split; [eauto using beta_steps_trans|split; [exact Hdom|split; [exact Hcod|exact Hpred]]].
    + right; right; exists N; split; [eauto using beta_steps_trans|split; [exact Hn|split; [exact Hnor|exact Hpred]]].
  - destruct IHR as [[i [Hi [Hstep Hpred]]]|[[C [D [RA [RB [Hstep [Hdom [Hcod Hpred]]]]]]]|[N [Hstep [Hn [Hnor Hpred]]]]]].
    + left; exists i; split; [exact Hi|split; [exact Hstep|intro t; rewrite <- (Hext t),Hpred; reflexivity]].
    + right; left; exists C,D,RA,RB; split; [exact Hstep|split; [exact Hdom|split; [exact Hcod|intro t; rewrite <- (Hext t),Hpred; reflexivity]]].
    + right; right; exists N; split; [exact Hstep|split; [exact Hn|split; [exact Hnor|intro t; rewrite <- (Hext t),Hpred; reflexivity]]].
Qed.

Lemma dep_product_ext RA QA RB QB :
  (forall p, RA p <-> QA p) ->
  (forall p, RA p -> forall z, RB p z <-> QB p z) ->
  forall f, DepProduct RA RB f <-> DepProduct QA QB f.
Proof.
  intros E1 E2 f; unfold DepProduct; split; intros H p Hp.
  - assert (HpRA : RA p) by now apply E1.
    apply E2; auto.
  - apply E2; auto; apply H; now apply E1.
Qed.
Theorem strong_coherence_aux n L A R (HR : StrongRedTy n L A R) :
  L = strong_tower n -> forall m T Q, StrongAt m T Q -> BetaConv A T ->
  forall z, R z <-> Q z.
Proof.
  induction HR as [i Hi|A B RA RB HRA IHA HSN HB IHB|A HN Hnorm|A B R HSN HS HR IHR|A R Q HR IHR Hext]; intros EL m T P HP HC.
  - change (StrongRedTy m (strong_tower m) T P) in HP.
    destruct (strong_view _ _ _ _ HP) as [[j [Hj [Hstep Hpred]]]|[[C [D [QA [QB [Hstep _]]]]]|[N [Hstep [Hn [Hnor Hpred]]]]]].
    + assert (Hc : BetaConv (S.TypeAt i) (S.TypeAt j)) by (eapply bconv_trans; [exact HC|now apply bconv_steps]).
      apply bconv_univ_inv in Hc; subst j L.
      intro z; rewrite Hpred,!strong_tower_lt by assumption; reflexivity.
    + exfalso; apply (bconv_univ_pi i C D); eapply bconv_trans; [exact HC|now apply bconv_steps].
    + exfalso; apply (bconv_neutral_univ N i Hn Hnor); apply bconv_sym; eapply bconv_trans; [exact HC|now apply bconv_steps].
  - change (StrongRedTy m (strong_tower m) T P) in HP.
    destruct (strong_view _ _ _ _ HP) as [[j [Hj [Hstep Hpred]]]|[[C [D [QA [QB [Hstep [HQD [HQB Hpred]]]]]]]|[N [Hstep [Hn [Hnor Hpred]]]]]].
    + exfalso; apply (bconv_univ_pi j A B); apply bconv_sym; eapply bconv_trans; [exact HC|now apply bconv_steps].
    + assert (Hc : BetaConv (S.Pi A B) (S.Pi C D)) by (eapply bconv_trans; [exact HC|now apply bconv_steps]).
      apply bconv_pi_inv in Hc as [Hdom Hcod].
      pose proof (IHA EL _ _ _ HQD Hdom) as EQ.
      intro f; rewrite Hpred; apply dep_product_ext; [exact EQ|].
      intros p Hp z; assert (HpQ : QA p) by now apply EQ.
      exact (IHB p Hp EL _ _ _ (HQB p HpQ) (Hcod p) z).
    + exfalso; apply (bconv_neutral_pi N A B Hn Hnor); apply bconv_sym; eapply bconv_trans; [exact HC|now apply bconv_steps].
  - change (StrongRedTy m (strong_tower m) T P) in HP.
    destruct (strong_view _ _ _ _ HP) as [[j [Hj [Hstep Hpred]]]|[[C [D [QA [QB [Hstep _]]]]]|[N [Hstep [Hn [Hnor Hpred]]]]]].
    + exfalso; apply (bconv_neutral_univ A j HN Hnorm); eapply bconv_trans; [exact HC|now apply bconv_steps].
    + exfalso; apply (bconv_neutral_pi A C D HN Hnorm); eapply bconv_trans; [exact HC|now apply bconv_steps].
    + intro z; rewrite Hpred; reflexivity.
  - eapply IHR; [exact EL|exact HP|]; eapply bconv_trans with (N:=A); [apply bconv_sym,bconv_steps; exact HS|exact HC].
  - intro z; rewrite <- (Hext z); eapply IHR; eauto.
Qed.
Theorem strong_coherence n m A B R Q :
  StrongAt n A R -> StrongAt m B Q -> BetaConv A B -> forall z, R z <-> Q z.
Proof. intros H1 H2 HC; eapply strong_coherence_aux; eauto. Qed.

Lemma beta_reducible_or_normal t : (exists u, Beta1 t u) \/ BetaNormal t.
Proof.
  induction t as [i|i|A IHA M IHM|A IHA B IHB|F IHF P IHP].
  - right; exact (beta_var_absurd i).
  - right; exact (beta_type_absurd i).
  - destruct IHA as [[A' HA]|HA], IHM as [[M' HM]|HM].
    + left; eexists; exact (beta_frame (S.BindDomain S.LambdaRole M) _ _ HA).
    + left; eexists; exact (beta_frame (S.BindDomain S.LambdaRole M) _ _ HA).
    + left; eexists; exact (beta_frame (S.BindBody S.LambdaRole A) _ _ HM).
    + right; intros u H; change (Beta1 (S.bind_expr S.LambdaRole A M) u) in H.
      apply beta_bind_inv in H as [[A' [H _]]|[M' [H _]]]; [exact (HA A' H)|exact (HM M' H)].
  - destruct IHA as [[A' HA]|HA], IHB as [[B' HB]|HB].
    + left; eexists; exact (beta_frame (S.BindDomain S.PiRole B) _ _ HA).
    + left; eexists; exact (beta_frame (S.BindDomain S.PiRole B) _ _ HA).
    + left; eexists; exact (beta_frame (S.BindBody S.PiRole A) _ _ HB).
    + right; intros u H; change (Beta1 (S.bind_expr S.PiRole A B) u) in H.
      apply beta_bind_inv in H as [[A' [H _]]|[B' [H _]]]; [exact (HA A' H)|exact (HB B' H)].
  - destruct IHF as [[F' HF]|HF], IHP as [[P' HP]|HP].
    + left; eexists; exact (beta_frame (S.AppFun P) _ _ HF).
    + left; eexists; exact (beta_frame (S.AppFun P) _ _ HF).
    + left; eexists; exact (beta_frame (S.AppArg F) _ _ HP).
    + destruct F; try (left; eexists; apply beta_root).
      all: right; intros u H; apply beta_app_inv in H as [[A [M [E _]]]|[[F' [H _]]|[P' [H _]]]]; try discriminate; first [exact (HF _ H)|exact (HP _ H)].
Qed.
Lemma strong_candidate_ext R Q : Candidate R -> (forall t, R t <-> Q t) -> Candidate Q.
Proof.
  intros HR Hext; constructor.
  - intros t Ht; exact (cand_sn R HR t (proj2 (Hext t) Ht)).
  - intros t u Ht Hstep; apply (proj1 (Hext u)); exact (cand_step R HR t u (proj2 (Hext t) Ht) Hstep).
  - intros t HN H; apply (proj1 (Hext t)); eapply (cand_neutral R HR); [exact HN|].
    intros u Hu; exact (proj2 (Hext u) (H u Hu)).
Qed.
Theorem strong_candidate_aux n L A R (HR : StrongRedTy n L A R) :
  L = strong_tower n -> Candidate R.
Proof.
  induction HR as [i Hi|A B RA RB HRA IHA HSN HB IHB|A HN Hnorm|A B R HSN HS HR IHR|A R Q HR IHR Hext]; intro EL.
  - subst L; rewrite strong_tower_lt by exact Hi.
    constructor.
    + intros t [Q HQ]; exact (strong_type_sn _ _ _ _ HQ).
    + intros t u [Q HQ] HS; exists Q; eapply strong_forward; [exact HQ|now apply beta_steps_once].
    + intros t Hn Hred.
      destruct (beta_reducible_or_normal t) as [[u Htu]|Hnorm].
      * destruct (Hred u Htu) as [Q HQ]; exists Q.
        eapply sr_expand with (B:=u); [|exact (beta_steps_once _ _ Htu)|exact HQ].
        constructor; intros w Htw; destruct (Hred w Htw) as [P HP]; exact (strong_type_sn _ _ _ _ HP).
      * exists SN; now apply sr_neutral.
  - apply dependent_product_candidate; [now apply IHA|intros; eapply IHB; eauto|].
    intros p q Hp HS z.
    assert (Hq : RA q) by exact (cand_step RA (IHA EL) p q Hp HS).
    subst L.
    eapply strong_coherence; [exact (HB _ Hp)|exact (HB _ Hq)|].
    apply bconv_steps; now apply beta_sub_arg.
  - exact sn_candidate.
  - now apply IHR.
  - eapply strong_candidate_ext; eauto.
Qed.
Theorem strong_candidate n A R : StrongAt n A R -> Candidate R.
Proof. intros H; eapply strong_candidate_aux; [exact H|reflexivity]. Qed.

