(** Strong fundamental lambda and product rules. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeFreeTermSNDef NativeSNInterpretation NativeSNRules
  NativeFreeTermEnvironment NativeFreeTermEnvironmentHelpers NativeSemanticEnvDef NativeStageInstantiation
  NativeFundamental NativeCoherence NativeReducibility NativeLocalInstantiation NativeStrongNormalization.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma ft_sem_body_member C B M s rank sv tv :
  HasType C B (univ s) -> FTSemTyping C B (univ s) -> FTSemTyping C M B ->
  FreeTermEnv SNRedTyAt C sv tv -> ord_le (sem_stage sv s) rank ->
  exists b R m, close_locals sv tv B = Some b /\ SNRedTyAt rank b R /\
    close_locals sv tv M = Some m /\ R m.
Proof.
  intros HB IHB IHM Hen Hrank.
  destruct (ft_sem_univ_elim _ _ _ HB IHB _ _ Hen) as [b [R [Hb HR]]].
  destruct (IHM _ _ Hen) as [m [b' [V [rank' [R' [Hm [Hb' [HC [HR' Hmem]]]]]]]]].
  rewrite Hb in Hb'; inversion Hb'; subst b'.
  exists b,R,m; split; [exact Hb|split; [eauto using sn_redty_mono_le|split; [exact Hm|]]].
  apply (proj1 (sn_redty_coherence rank' (sem_stage sv s) V b R' R HR' HR (native_conv_sym _ _ HC) m)).
  exact Hmem.
Qed.

Lemma ft_sem_lam_rule C d M B sd sc :
  Check C d (inl sd) -> FTSemCheck C d (inl sd) ->
  HasType (push_local d C) B (univ sc) -> FTSemTyping (push_local d C) B (univ sc) ->
  HasType (push_local d C) M B -> FTSemTyping (push_local d C) M B ->
  FTSemTyping C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B).
Proof.
  intros HD IHD HB IHB HM IHM sv tv Hen.
  destruct (IHD _ _ Hen) as [e [He Hquery]].
  destruct (free_law_under_total SNRedTyAt _ _ _ _ _ _ Hen HB) as [b Hb].
  destruct (free_law_under_total SNRedTyAt _ _ _ _ _ _ Hen HM) as [m Hm].
  pose proof (check_domain_scope_proven _ _ _ HD) as Hscope.
  pose proof (free_law_binder_close SNRedTyAt _ _ _ _ _ _ _ Pi Hen Hscope He Hb) as Hpiclose.
  pose proof (free_law_binder_close SNRedTyAt _ _ _ _ _ _ _ Lambda Hen Hscope He Hm) as Hlamclose.
  assert (HT : HasType C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B)) by (eapply h_lam; eauto).
  pose proof (free_law_type SNRedTyAt _ _ _ _ _ _ Hen HT Hpiclose) as Hpiclosed.
  pose proof (free_law_typed SNRedTyAt _ _ _ _ _ _ Hen HT Hlamclose) as Hlamclosed.
  destruct d as [d|A]; simpl in He.
  - inversion He; subst e. simpl in Hquery.
    destruct (stage_rank_bound sv d sc) as [rank Hbound].
    assert (Hdom : StrongDomain rank (StageDomain (sem_decl sv d)) (stage_argument (sem_decl sv d))) by (simpl; auto).
    assert (Hbody : forall p, stage_argument (sem_decl sv d) p ->
        exists U R u, sub Stage p 0 b = Some U /\ SNRedTyAt rank U R /\
          sub Stage p 0 m = Some u /\ R u).
    { intros p [v [-> Hv]].
      assert (Hp : stage_argument (sem_decl sv d) (stage (literal_stage v))) by (exists v; auto).
      pose proof (free_env_push_stage SNRedTyAt _ _ _ _ _ _ Hen HD Hp) as Hen'.
      destruct (ft_sem_body_member _ _ _ _ _ _ _ HB IHB IHM Hen' (Hbound v Hv)) as [U [R [u [HU [HR [Hu Hmem]]]]]].
      exists U,R,u; split.
      - rewrite <- (free_law_extend_stage_close SNRedTyAt _ _ _ _ _ _ _ _ Hen HB Hb); exact HU.
      - split; [exact HR|split; [|exact Hmem]].
        rewrite <- (free_law_extend_stage_close SNRedTyAt _ _ _ _ _ _ _ _ Hen HM Hm); exact Hu. }
    destruct (strong_lambda_intro rank _ _ _ _ Hdom Hpiclosed Hlamclosed Hbody) as [R [HR Hmem]].
    exists (domain_cell Lambda (StageDomain (sem_decl sv d)) |>> m),
      (domain_cell Pi (StageDomain (sem_decl sv d)) |>> b),
      (domain_cell Pi (StageDomain (sem_decl sv d)) |>> b),rank,R.
    split; [exact Hlamclose|]. split; [exact Hpiclose|]. split; [now apply sn_conv_refl|exact (conj HR Hmem)].
  - destruct (close_locals sv tv A) as [a|] eqn:HA; [|discriminate].
    inversion He; subst e; simpl in Hquery.
    destruct Hquery as [RA HRA].
    set (rank := rank_join (sem_stage sv sd) (sem_stage sv sc)).
    assert (Hdom : StrongDomain rank (TermDomain a) RA) by
      (simpl; eapply sn_redty_mono_le; [apply rank_join_left|exact HRA]).
    assert (Hbody : forall p, RA p ->
        exists U R u, sub Term p 0 b = Some U /\ SNRedTyAt rank U R /\
          sub Term p 0 m = Some u /\ R u).
    { intros p Hp.
      pose proof (proj1 (strong_domain_arg _ _ _ _ Hdom Hp)) as Hsp.
      pose proof (free_env_push_term SNRedTyAt _ _ _ _ _ _ _ _ _ Hen HD HA HRA Hp Hsp) as Hen'.
      destruct (ft_sem_body_member _ _ _ _ _ _ _ HB IHB IHM Hen' (rank_join_right (sem_stage sv sd) (sem_stage sv sc))) as [U [R [u [HU [HR [Hu Hmem]]]]]].
      exists U,R,u; split.
      - rewrite <- (free_law_extend_term_close SNRedTyAt _ _ _ _ _ _ _ _ Hen Hsp HB Hb); exact HU.
      - split; [exact HR|split; [|exact Hmem]].
        rewrite <- (free_law_extend_term_close SNRedTyAt _ _ _ _ _ _ _ _ Hen Hsp HM Hm); exact Hu. }
    destruct (strong_lambda_intro rank _ _ _ _ Hdom Hpiclosed Hlamclosed Hbody) as [R [HR Hmem]].
    exists (domain_cell Lambda (TermDomain a) |>> m),
      (domain_cell Pi (TermDomain a) |>> b), (domain_cell Pi (TermDomain a) |>> b),rank,R.
    split; [exact Hlamclose|]. split; [exact Hpiclose|]. split; [now apply sn_conv_refl|exact (conj HR Hmem)].
Qed.

Lemma ft_sem_pi_rule C d B sd s :
  Check C d (inl sd) -> FTSemCheck C d (inl sd) -> StageLe C sd s ->
  HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)) ->
  FTSemTyping (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)) ->
  FTSemTyping C (domain_cell Pi d |>> B) (univ s).
Proof.
  intros HD IHD Hle HB IHB sv tv Hen.
  destruct (IHD _ _ Hen) as [e [He Hquery]].
  destruct (free_law_under_total SNRedTyAt _ _ _ _ _ _ Hen HB) as [b Hb].
  pose proof (check_domain_scope_proven _ _ _ HD) as Hscope.
  pose proof (free_law_binder_close SNRedTyAt _ _ _ _ _ _ _ Pi Hen Hscope He Hb) as Hpiclose.
  assert (HT : HasType C (domain_cell Pi d |>> B) (univ s)) by (eapply h_pi; eauto).
  pose proof (free_law_typed SNRedTyAt _ _ _ _ _ _ Hen HT Hpiclose) as Hpiclosed.
  pose proof (free_sem_close_stage_wf_univ SNRedTyAt _ _ _ _ Hen (proj1 (proj2 Hle))) as HUs.
  assert (Hinterpret : exists R, SNRedTyAt (sem_stage sv s) (domain_cell Pi e |>> b) R).
  { destruct d as [d|A]; simpl in He.
    - inversion He; subst e; simpl in Hquery.
      assert (Hdom : StrongDomain (sem_stage sv s) (StageDomain (sem_decl sv d)) (stage_argument (sem_decl sv d))) by (simpl; auto).
      assert (Hbody : forall p, stage_argument (sem_decl sv d) p ->
          exists U R, sub Stage p 0 b = Some U /\ SNRedTyAt (sem_stage sv s) U R).
      { intros p [v [-> Hv]].
        assert (Hp : stage_argument (sem_decl sv d) (stage (literal_stage v))) by (exists v; auto).
        pose proof (free_env_push_stage SNRedTyAt _ _ _ _ _ _ Hen HD Hp) as Hen'.
        change (HasType (push_local (StageDomain d) C) B (univ (lift_stage 1 0 s))) in HB.
        change (FTSemTyping (push_local (StageDomain d) C) B (univ (lift_stage 1 0 s))) in IHB.
        destruct (ft_sem_univ_elim _ _ _ HB IHB _ _ Hen') as [U [R [HU HR]]].
        exists U,R; split.
        - rewrite <- (free_law_extend_stage_close SNRedTyAt _ _ _ _ _ _ _ _ Hen HB Hb); exact HU.
        - change (SNRedTyAt (closed_stage (v::sv) (lift_stage 1 0 s)) U R) in HR.
          rewrite closed_stage_lift in HR; exact HR. }
      eexists; eapply strong_pi_intro; eauto.
    - destruct (close_locals sv tv A) as [a|] eqn:HA; [|discriminate].
      inversion He; subst e; simpl in Hquery.
      destruct Hquery as [RA HRA].
      assert (Hdom : StrongDomain (sem_stage sv s) (TermDomain a) RA).
      { simpl; eapply sn_redty_mono_le; [eapply stage_close_le; eauto using free_env_val|exact HRA]. }
      assert (Hbody : forall p, RA p ->
          exists U R, sub Term p 0 b = Some U /\ SNRedTyAt (sem_stage sv s) U R).
      { intros p Hp.
        pose proof (proj1 (strong_domain_arg _ _ _ _ Hdom Hp)) as Hsp.
        pose proof (free_env_push_term SNRedTyAt _ _ _ _ _ _ _ _ _ Hen HD HA HRA Hp Hsp) as Hen'.
        change (HasType (push_local (TermDomain A) C) B (lift Stage 0 0 (univ s))) in HB.
        change (FTSemTyping (push_local (TermDomain A) C) B (lift Stage 0 0 (univ s))) in IHB.
        rewrite native_lift_zero in HB,IHB.
        destruct (ft_sem_univ_elim _ _ _ HB IHB _ _ Hen') as [U [R [HU HR]]].
        exists U,R; split; [|exact HR].
        rewrite <- (free_law_extend_term_close SNRedTyAt _ _ _ _ _ _ _ _ Hen Hsp HB Hb); exact HU. }
      eexists; eapply strong_pi_intro; eauto. }
  exists (domain_cell Pi e |>> b), (univ (literal_stage (sem_stage sv s))),
    (univ (literal_stage (sem_stage sv s))),
    (ord_add (sem_stage sv s) 1), (fun t => exists R, SNRedTyAt (sem_stage sv s) t R).
  split; [exact Hpiclose|]. split; [exact HUs|]. split; [apply sn_conv_refl; reflexivity|].
  split; [apply sn_redty_at_universe, ord_lt_succ_native|exact Hinterpret].
Qed.

