From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceStrongNormalization SurfaceOpenSubstitution SurfaceStrongReducibility.
Import ListNotations.
Module S := Surface.

Lemma strong_universe_intro n i : i<n ->
  StrongAt n (S.TypeAt i) (fun t => exists Q, StrongAt i t Q).
Proof. intro H; unfold StrongAt at 1; rewrite <- (strong_tower_lt n i H); apply sr_univ; exact H. Qed.
Lemma strong_universe_inv n i R :
  StrongAt n (S.TypeAt i) R -> i<n /\ forall t, R t <-> exists Q, StrongAt i t Q.
Proof.
  intro H; apply strong_view in H as [[j [Hj [Hstep Hpred]]]|[Hpi|[N [Hstep [HN [Hnorm _]]]]]].
  - apply beta_type_steps in Hstep; inversion Hstep; subst j; split; [exact Hj|intro t; rewrite <- (strong_tower_lt n i Hj); apply Hpred].
  - destruct Hpi as [C [D [RA [RB [Hstep _]]]]]. apply beta_type_steps in Hstep; discriminate.
  - apply beta_type_steps in Hstep; subst N; exfalso; exact HN.
Qed.

Definition strong_family B p z :=
  forall n R, StrongAt n (S.sub p 0 B) R -> R z.
Lemma strong_family_equiv n B p R : StrongAt n (S.sub p 0 B) R ->
  forall z, R z <-> strong_family B p z.
Proof.
  intros HR z; split.
  - intros H m Q HQ; apply (strong_coherence n m _ _ R Q HR HQ (bconv_refl _) z); exact H.
  - intro H; exact (H _ _ HR).
Qed.
Lemma strong_family_interpreted n B p R :
  StrongAt n (S.sub p 0 B) R -> StrongAt n (S.sub p 0 B) (strong_family B p).
Proof. intro H; eapply sr_ext; [exact H|now apply strong_family_equiv with (n:=n)]. Qed.
Theorem strong_pi_intro n A B RA :
  StrongAt n A RA ->
  (forall p, RA p -> exists RB, StrongAt n (S.sub p 0 B) RB) ->
  StrongAt n (S.Pi A B) (DepProduct RA (strong_family B)).
Proof.
  intros HA HB.
  pose proof (candidate_var _ (strong_candidate _ _ _ HA) 0) as Hp.
  destruct (HB _ Hp) as [R HR].
  assert (HSN : SN B) by (apply (sn_single_sub_reflect (S.Var 0) B 0); exact (strong_type_sn _ _ _ _ HR)).
  apply sr_pi; [exact HA|exact HSN|].
  intros p H; destruct (HB p H) as [Q HQ]; exact (strong_family_interpreted n B p Q HQ).
Qed.
Theorem strong_lam_intro n A B M RA :
  StrongAt n A RA ->
  (forall p, RA p -> exists RB, StrongAt n (S.sub p 0 B) RB /\ RB (S.sub p 0 M)) ->
  exists R, StrongAt n (S.Pi A B) R /\ R (S.Lam A M).
Proof.
  intros HA HB.
  assert (Hpi : StrongAt n (S.Pi A B) (DepProduct RA (strong_family B))).
  { apply strong_pi_intro; [exact HA|]; intros p Hp; destruct (HB _ Hp) as [Q [HQ _]]; eauto. }
  exists (DepProduct RA (strong_family B)); split; [exact Hpi|].
  pose proof (strong_candidate _ _ _ HA) as CRA.
  pose proof (candidate_var _ CRA 0) as Hv.
  destruct (HB _ Hv) as [Q [HQ Hq]].
  assert (HSM : SN M) by
    (apply (sn_single_sub_reflect (S.Var 0) M 0); exact (cand_sn _ (strong_candidate _ _ _ HQ) _ Hq)).
  intros p Hp.
  destruct (HB _ Hp) as [Qp [HQp Hmp]].
  apply candidate_beta_expansion.
  - exact (strong_candidate _ _ _ (strong_family_interpreted _ _ _ _ HQp)).
  - exact (strong_type_sn _ _ _ _ HA).
  - exact HSM.
  - exact (cand_sn _ CRA _ Hp).
  - exact (proj1 (strong_family_equiv _ _ _ _ HQp _) Hmp).
Qed.
Lemma strong_member_change n m A B R Q t :
  StrongAt n A R -> StrongAt m B Q -> BetaConv A B -> R t -> Q t.
Proof. intros HR HQ HC; exact (proj1 (strong_coherence _ _ _ _ _ _ HR HQ HC t)). Qed.

Definition OpenEnv G rho :=
  forall i A, S.lookup G i = Some A ->
  exists n R, StrongAt n (subst_all rho A) R /\ R (rho i).
Definition RenEnv G := forall r : nat -> nat, OpenEnv G (fun i => S.Var (r i)).
Definition StrongTyping G M T :=
  forall rho, OpenEnv G rho ->
  exists U n R, StrongAt n U R /\ BetaConv (subst_all rho T) U /\ R (subst_all rho M).

Lemma open_env_ext G rho tau :
  (forall i, rho i = tau i) -> OpenEnv G rho -> OpenEnv G tau.
Proof.
  intros E H i A Hlookup. destruct (H _ _ Hlookup) as [n [R [HR Hmem]]].
  exists n,R; rewrite <- (subst_ext A rho tau E), <- E; auto.
Qed.
Lemma open_env_cons G A rho p n R :
  OpenEnv G rho -> StrongAt n (subst_all rho A) R -> R p -> OpenEnv (A::G) (cons_sub p rho).
Proof.
  intros Hen HR Hmem [|i] T E; simpl in E.
  - inversion E; subst T; exists n,R; rewrite subst_lift_skip_open; auto.
  - destruct (S.lookup G i) as [D|] eqn:HD; [|discriminate].
    inversion E; subst T.
    destruct (Hen _ _ HD) as [m [Q [HQ Hq]]].
    exists m,Q; rewrite subst_lift_skip_open; auto.
Qed.
Lemma strong_sem_univ G M i :
  StrongTyping G M (S.TypeAt i) ->
  forall rho, OpenEnv G rho -> exists R, StrongAt i (subst_all rho M) R.
Proof.
  intros H rho Hen; destruct (H _ Hen) as [U [n [R [HR [[w [H1 H2]] Hmem]]]]].
  change (BetaSteps (S.TypeAt i) w) in H1; apply beta_type_steps in H1; subst w.
  pose proof (strong_forward _ _ _ _ HR _ H2) as HR'.
  destruct (strong_universe_inv n i R HR') as [_ Hinv].
  exact (proj1 (Hinv _) Hmem).
Qed.
Lemma strong_ren_cons G A i :
  RenEnv G -> StrongTyping G A (S.TypeAt i) -> RenEnv (A::G).
Proof.
  intros HR HT r.
  set (rho := fun i => S.Var (r (Datatypes.S i))).
  pose proof (HR (fun i => r (Datatypes.S i))) as Hen.
  destruct (strong_sem_univ _ _ _ HT rho Hen) as [R HA].
  pose proof (open_env_cons _ _ _ _ _ _ Hen HA (candidate_var _ (strong_candidate _ _ _ HA) (r 0))) as Hcons.
  eapply open_env_ext; [|exact Hcons].
  intros [|j]; reflexivity.
Qed.
Lemma strong_lookup_typing G i A : S.lookup G i = Some A -> StrongTyping G (S.Var i) A.
Proof.
  intros Hlook rho Hen; destruct (Hen _ _ Hlook) as [n [R [HR Hmem]]].
  exists (subst_all rho A),n,R; repeat split; eauto using bconv_refl.
Qed.
Lemma strong_type_typing G i j : i<j -> StrongTyping G (S.TypeAt i) (S.TypeAt j).
Proof.
  intros Hij rho Hen.
  exists (S.TypeAt j), (Datatypes.S j), (fun t => exists Q, StrongAt j t Q).
  repeat split.
  - apply strong_universe_intro; lia.
  - apply bconv_refl.
  - exists (fun t => exists Q, StrongAt i t Q); now apply strong_universe_intro.
Qed.

Lemma strong_lam_rule G A M B i j :
  StrongTyping G A (S.TypeAt i) ->
  StrongTyping (A::G) B (S.TypeAt j) ->
  StrongTyping (A::G) M B ->
  StrongTyping G (S.Lam A M) (S.Pi A B).
Proof.
  intros HA HB HM rho Hen.
  destruct (strong_sem_univ _ _ _ HA rho Hen) as [RA HRA].
  pose proof (strong_at_mono i (Nat.max i j) _ _ (Nat.le_max_l _ _) HRA) as Hdom.
  assert (Hbody : forall p, RA p ->
      exists RB, StrongAt (Nat.max i j) (S.sub p 0 (subst_all (up_sub rho) B)) RB /\
        RB (S.sub p 0 (subst_all (up_sub rho) M))).
  { intros p Hp.
    pose proof (open_env_cons _ _ _ _ _ _ Hen HRA Hp) as Hen'.
    destruct (strong_sem_univ _ _ _ HB (cons_sub p rho) Hen') as [RB HRB].
    destruct (HM _ Hen') as [U [n [Q [HQ [Hconv Hmem]]]]].
    assert (Hmem' : RB (subst_all (cons_sub p rho) M)).
    { eapply strong_member_change; [exact HQ|exact HRB|apply bconv_sym; exact Hconv|exact Hmem]. }
    exists RB; rewrite <- !subst_cons_open; split; [eapply strong_at_mono; [apply Nat.le_max_r|exact HRB]|exact Hmem']. }
  destruct (strong_lam_intro _ _ _ _ _ Hdom Hbody) as [R [HR Hmem]].
  exists (subst_all rho (S.Pi A B)),(Nat.max i j),R; split; [exact HR|split; [apply bconv_refl|exact Hmem]].
Qed.
Lemma strong_pi_rule G A B i j :
  StrongTyping G A (S.TypeAt i) ->
  StrongTyping (A::G) B (S.TypeAt j) ->
  StrongTyping G (S.Pi A B) (S.TypeAt (Nat.max i j)).
Proof.
  intros HA HB rho Hen.
  destruct (strong_sem_univ _ _ _ HA rho Hen) as [RA HRA].
  pose proof (strong_at_mono i (Nat.max i j) _ _ (Nat.le_max_l _ _) HRA) as Hdom.
  assert (Hbody : forall p, RA p ->
      exists RB, StrongAt (Nat.max i j) (S.sub p 0 (subst_all (up_sub rho) B)) RB).
  { intros p Hp.
    pose proof (open_env_cons _ _ _ _ _ _ Hen HRA Hp) as Hen'.
    destruct (strong_sem_univ _ _ _ HB (cons_sub p rho) Hen') as [RB HRB].
    exists RB; rewrite <- subst_cons_open; eapply strong_at_mono; [apply Nat.le_max_r|exact HRB]. }
  exists (S.TypeAt (Nat.max i j)), (Datatypes.S (Nat.max i j)), (fun t => exists Q, StrongAt (Nat.max i j) t Q).
  repeat split; [apply strong_universe_intro; lia|apply bconv_refl|].
  exists (DepProduct RA (strong_family (subst_all (up_sub rho) B))); exact (strong_pi_intro _ _ _ _ Hdom Hbody).
Qed.

Lemma subst_steps_preserve rho M N : BetaSteps M N -> BetaSteps (subst_all rho M) (subst_all rho N).
Proof. induction 1; eauto using beta_steps_refl,beta_steps_next,subst_preserves_beta1. Qed.
Lemma subst_conv_preserve rho n M N :
  S.Conv n M N -> BetaConv (subst_all rho M) (subst_all rho N).
Proof. intros [_ [_ [w [_ [HM HN]]]]]; exists (subst_all rho w); split; eauto using subst_steps_preserve,parallel_steps_beta. Qed.
Lemma strong_app_rule G F P A B :
  StrongTyping G F (S.Pi A B) -> StrongTyping G P A ->
  StrongTyping G (S.App F P) (S.sub P 0 B).
Proof.
  intros HF HP rho Hen.
  destruct (HF _ Hen) as [U [n [R [HR [HC Hmem]]]]].
  destruct (HP _ Hen) as [V [m [Q [HQ [HC' Hp]]]]].
  change (BetaConv (S.Pi (subst_all rho A) (subst_all (up_sub rho) B)) U) in HC.
  change (StrongRedTy n (strong_tower n) U R) in HR.
  destruct (strong_view _ _ _ _ HR) as [[i [Hi [Hstep Hpred]]]|[[C [D [RA [RB [Hstep [Hdom [Hcod Hpred]]]]]]]|[N [Hstep [Hn [Hnor Hpred]]]]]].
  - exfalso; apply (bconv_univ_pi i (subst_all rho A) (subst_all (up_sub rho) B)).
    apply bconv_sym; eapply bconv_trans; [exact HC|now apply bconv_steps].
  - assert (Hc : BetaConv (S.Pi (subst_all rho A) (subst_all (up_sub rho) B)) (S.Pi C D)) by
      (eapply bconv_trans; [exact HC|now apply bconv_steps]).
    apply bconv_pi_inv in Hc as [Hdomconv Hcodconv].
    assert (HVC : BetaConv V C) by (eapply bconv_trans with (N := subst_all rho A); [apply bconv_sym; exact HC'|exact Hdomconv]).
    assert (Harg : RA (subst_all rho P)) by exact (strong_member_change m n V C Q RA _ HQ Hdom HVC Hp).
    exists (S.sub (subst_all rho P) 0 D),n,(RB (subst_all rho P)); repeat split.
    + exact (Hcod _ Harg).
    + rewrite subst_beta_comm; apply Hcodconv.
    + exact (proj1 (Hpred _) Hmem _ Harg).
  - exfalso; apply (bconv_neutral_pi N (subst_all rho A) (subst_all (up_sub rho) B) Hn Hnor).
    apply bconv_sym; eapply bconv_trans; [exact HC|now apply bconv_steps].
Qed.

Lemma strong_cumul_rule G M A B i :
  StrongTyping G M A -> S.Cumul (length G) A B -> StrongTyping G B (S.TypeAt i) ->
  StrongTyping G M B.
Proof.
  intros HM HC HB rho Hen.
  destruct (HM _ Hen) as [U [n [R [HR [Hconv Hmem]]]]].
  destruct (strong_sem_univ _ _ _ HB rho Hen) as [Q HQ].
  exists (subst_all rho B),i,Q; split; [exact HQ|split; [apply bconv_refl|]].
  destruct HC as [HC|[j [k [HC [Hle HD]]]]].
  - assert (HUB : BetaConv U (subst_all rho B)) by (eapply bconv_trans with (N := subst_all rho A); [apply bconv_sym; exact Hconv|exact (subst_conv_preserve rho _ _ _ HC)]).
    exact (strong_member_change n i U (subst_all rho B) R Q _ HR HQ HUB Hmem).
  - pose proof (subst_conv_preserve rho _ _ _ HC) as HC'.
    pose proof (subst_conv_preserve rho _ _ _ HD) as HD'.
    change (BetaConv (subst_all rho A) (S.TypeAt j)) in HC'.
    change (BetaConv (S.TypeAt k) (subst_all rho B)) in HD'.
    pose proof (strong_universe_intro (Datatypes.S j) j (Nat.lt_succ_diag_r j)) as HJ.
    pose proof (strong_universe_intro (Datatypes.S k) k (Nat.lt_succ_diag_r k)) as HK.
    assert (HC'' : BetaConv U (S.TypeAt j)) by (eapply bconv_trans with (N:=subst_all rho A); [apply bconv_sym; exact Hconv|exact HC']).
    destruct (strong_member_change _ _ _ _ _ _ _ HR HJ HC'' Hmem) as [P HP].
    eapply strong_member_change; [exact HK|exact HQ|exact HD'|].
    exists P; eapply strong_at_mono; eauto.
Qed.

Theorem surface_sn_fundamental_mutual :
  (forall G, S.WfCtx G -> RenEnv G) /\
  (forall G M T, S.HasType G M T -> RenEnv G /\ StrongTyping G M T).
Proof.
  apply S.typing_ind.
  - intros r i A H; discriminate.
  - intros G A i HA [HG IH]; eapply strong_ren_cons; eauto.
  - intros G i A HG IH Hlookup; split; [exact IH|now apply strong_lookup_typing].
  - intros G i j HG IH Hlt; split; [exact IH|now apply strong_type_typing].
  - intros G A M B i j HA [HG IHA] HB [_ IHB] HM [_ IHM].
    split; [exact HG|eapply strong_lam_rule; eauto].
  - intros G A B i j HA [HG IHA] HB [_ IHB].
    split; [exact HG|eapply strong_pi_rule; eauto].
  - intros G F P A B HF [HG IHF] HP [_ IHP].
    split; [exact HG|eapply strong_app_rule; eauto].
  - intros G M A B i HM [HG IHM] HC HB [_ IHB].
    split; [exact HG|eapply strong_cumul_rule; eauto].
Qed.
Theorem surface_strong_normalization G M T : S.HasType G M T -> SN M.
Proof.
  intros HT; destruct (proj2 surface_sn_fundamental_mutual _ _ _ HT) as [Hen HT'].
  destruct (HT' S.Var (Hen (fun i=>i))) as [U [n [R [HR [_ HM]]]]].
  rewrite subst_id in HM; exact (cand_sn _ (strong_candidate _ _ _ HR) _ HM).
Qed.

