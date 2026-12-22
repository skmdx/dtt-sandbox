(** Semantic typing uses a reducible representative of the instantiated
    type. This avoids assuming subject reduction or type regularity. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSNInterpretation NativeSNRules NativeFreeTermEnvironment NativeSemanticEnvDef NativeTypingScope NativeCoherence NativeLocalInstantiation NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition FTSemTyping C M T :=
  forall sv tv, FreeTermEnv SNRedTyAt C sv tv ->
  exists m t V rank R, close_locals sv tv M = Some m /\ close_locals sv tv T = Some t /\
    Conv t V /\ SNRedTyAt rank V R /\ R m.
Definition FTSemQuery sv tv e q :=
  match q with
  | inl s => match e with
    | TermDomain A => exists R, SNRedTyAt (sem_stage sv s) A R
    | StageDomain d => exists p, stage_argument d p
    end
  | inr P => exists p, close_locals sv tv P = Some p /\ StrongSemanticArg e p
  end.
Definition FTSemCheck C d q :=
  forall sv tv, FreeTermEnv SNRedTyAt C sv tv ->
    exists e, close_domain sv tv d = Some e /\ FTSemQuery sv tv e q.

Lemma ft_sem_univ_elim C M s :
  HasType C M (univ s) -> FTSemTyping C M (univ s) ->
  forall sv tv, FreeTermEnv SNRedTyAt C sv tv ->
  exists m R, close_locals sv tv M = Some m /\ SNRedTyAt (sem_stage sv s) m R.
Proof.
  intros HT Hsem sv tv Henv.
  pose proof (native_typing_scope _ _ _ HT) as [_ [_ Hs]].
  change (stage_scoped (cdepth C) s = true) in Hs.
  assert (Hscope : stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true).
  { destruct s as [[n|[x|i]] k]; try reflexivity.
    - change (Nat.leb 1 (cdepth C (Free Stage)) = true) in Hs.
      rewrite (free_env_depth _ _ _ _ Henv (Free Stage)) in Hs; discriminate.
    - change (Nat.ltb i (cdepth C (Local Stage)) = true) in Hs.
      rewrite (free_env_depth _ _ _ _ Henv (Local Stage)) in Hs; exact Hs. }
  destruct (Hsem _ _ Henv) as [m [t [V [r [P [Hm [Ht [HC [HP Hmem]]]]]]]]].
  pose proof (free_law_univ sv tv s (free_env_terms _ _ _ _ Henv) Hscope) as E.
  rewrite E in Ht; inversion Ht; subst t.
  destruct (strong_universe_member r V P (sem_stage sv s) m HP (native_conv_sym _ _ HC) Hmem) as [Q HQ].
  exists m,Q; auto.
Qed.

(** Strong fundamental lambda and product rules. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSNInterpretation NativeSNRules NativeFreeTermEnvironment NativeSemanticEnvDef NativeLocalInstantiation NativeFundamental NativeCoherence NativeReducibility NativeStrongNormalization.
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

(** Native strong reducibility fundamental lemma. A semantic type may be
    represented by a convertible strongly normalizing type; this avoids
    assuming subject reduction or type validity. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSNInterpretation NativeSNRules NativeFreeTermEnvironment NativeOpenClosure NativeSNSubstitution NativeStrongNormalization NativeStrictReduction NativeLocalInstantiation NativeStageValuation NativeSemanticEnvDef NativeTypingScope NativeReducibility NativeCanonicity NativeCanonicityShapes NativePiInversion NativeCoherence NativeUniverseCanonicity NativeFundamental.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma ft_sem_stage_check C d q : StageCheck C d q -> FTSemCheck C (StageDomain d) q.
Proof.
  intros H sv tv Hen. exists (StageDomain (sem_decl sv d)); split; [reflexivity|].
  destruct q as [s|P]; simpl in *.
  - destruct H as [_ Hinh].
    destruct (stage_close_inhabited C sv d (free_env_val _ _ _ _ Hen) Hinh) as [v Hv].
    exists (stage (literal_stage v)),v; auto.
  - destruct H as [s [-> Hsin]].
    exists (stage (literal_stage (sem_stage sv s))); split.
    + eapply free_sem_close_stage_wf_atom; [exact Hen|exact (proj1 Hsin)].
    + exists (sem_stage sv s); split; [reflexivity|].
      exact (stage_close_in C sv s d (free_env_val _ _ _ _ Hen) Hsin).
Qed.

Lemma ft_sem_term_check C A q :
  HasType C (query_subject A q) (query_type A q) ->
  FTSemTyping C (query_subject A q) (query_type A q) -> FTSemCheck C (TermDomain A) q.
Proof.
  destruct q as [s|P]; simpl; intros HT Hsem sv tv Hen.
  - destruct (ft_sem_univ_elim _ _ _ HT Hsem _ _ Hen) as [a [R [Ha HR]]].
    exists (TermDomain a); split; [simpl; now rewrite Ha|exists R; exact HR].
  - destruct (Hsem _ _ Hen) as [p [a [V [rank [R [Hp [Ha [HC [HR Hmem]]]]]]]]].
    exists (TermDomain a); split; [simpl; now rewrite Ha|exists p; split; [exact Hp|exists V,rank,R; auto]].
Qed.

Lemma ft_sem_head C hd T :
  WfCtx C -> HeadType C hd T -> FTSemTyping C (Node [] hd) T.
Proof.
  intros Hw HT sv tv Hen.
  destruct hd as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [Hlt ->]]. destruct Hlt as [Hs [Ht Hlt]].
    specialize (Hlt (fun _=>ord_zero) (local_values sv) (free_env_val _ _ _ _ Hen)).
    change (ord_lt (sem_stage sv s) (sem_stage sv t)) in Hlt.
    exists (univ (literal_stage (sem_stage sv s))), (univ (literal_stage (sem_stage sv t))),
      (univ (literal_stage (sem_stage sv t))), (ord_add (sem_stage sv t) 1),
      (fun u => exists R, SNRedTyAt (sem_stage sv t) u R).
    split; [eapply free_sem_close_stage_wf_univ; eauto|split; [eapply free_sem_close_stage_wf_univ; eauto|]].
    split; [apply sn_conv_refl; reflexivity|]. split.
    + apply sn_redty_at_universe, ord_lt_succ_native.
    + exists (fun u => exists R, SNRedTyAt (sem_stage sv s) u R); now apply sn_redty_at_universe.
  - destruct HT as [_ HL].
    destruct (free_env_lookup_free SNRedTyAt _ _ _ _ _ Hw Hen HL) as [rank [R [Hp [HA HR]]]].
    exists (var (FVar x)),T,T,rank,R. split; [exact Hp|split; [exact HA|split; [|split; [exact HR|]]]].
    + apply sn_conv_refl; exact (proj1 (sn_redty_at_type_sn _ _ _ HR)).
    + apply osnc_free_var; exact (sn_redty_candidate _ _ _ HR).
  - destruct (free_env_lookup SNRedTyAt _ _ _ _ _ Hw Hen HT) as [p [A [rank [R [Hp [HA [HR Hmem]]]]]]].
    exists p,A,A,rank,R. split; [exact Hp|split; [exact HA|split; [|auto]]].
    apply sn_conv_refl; exact (proj1 (sn_redty_at_type_sn _ _ _ HR)).
Qed.

Lemma ft_semantic_cumul_env C sv tv A B a b V rank m R Q t :
  FreeTermEnv SNRedTyAt C sv tv -> Cumul C A B ->
  close_locals sv tv A = Some a -> close_locals sv tv B = Some b ->
  Conv a V -> SNRedTyAt rank V R -> SNRedTyAt m b Q -> R t -> Q t.
Proof.
  intros Hen [HC|[s [u [HC [Hle HD]]]]] Ha Hb HV HR HQ HM.
  all: pose proof (open_terms_local_images _ (free_env_terms _ _ _ _ Hen)) as Henvimgs.
  - assert (H : Conv a b) by exact (close_locals_conv_local sv tv A B a b Henvimgs HC Ha Hb).
    assert (H' : Conv V b) by (eapply sn_conv_trans; [apply native_conv_sym; exact HV|exact H]).
    apply (sn_redty_coherence _ _ _ _ _ _ HR HQ H'); exact HM.
  - destruct Hle as [Hs [Hu Hle]].
    specialize (Hle (fun _=>ord_zero) (local_values sv) (free_env_val _ _ _ _ Hen)).
    change (ord_le (sem_stage sv s) (sem_stage sv u)) in Hle.
    pose proof (free_sem_close_stage_wf_univ _ _ _ _ _ Hen Hs) as HUs.
    pose proof (free_sem_close_stage_wf_univ _ _ _ _ _ Hen Hu) as HUu.
    assert (HC' : Conv a (univ (literal_stage (sem_stage sv s))))
      by exact (close_locals_conv_local sv tv A (univ s) a _ Henvimgs HC Ha HUs).
    assert (HD' : Conv (univ (literal_stage (sem_stage sv u))) b)
      by exact (close_locals_conv_local sv tv (univ u) B _ b Henvimgs HD HUu Hb).
    assert (HI : Conv V (univ (literal_stage (sem_stage sv s))))
      by (eapply sn_conv_trans; [apply native_conv_sym; exact HV|exact HC']).
    destruct (strong_universe_member _ _ _ _ _ HR HI HM) as [P' HP'].
    pose proof (sn_redty_at_universe (ord_add (sem_stage sv u) 1) (sem_stage sv u) (ord_lt_succ_native _)) as HJ.
    apply (proj1 (sn_redty_coherence _ _ _ _ _ _ HJ HQ HD' t)).
    exists P'; eapply sn_redty_mono_le; eauto.
Qed.

Lemma ft_sem_cumul_rule C M A B s :
  HasType C M A -> FTSemTyping C M A -> Cumul C A B ->
  HasType C B (univ s) -> FTSemTyping C B (univ s) -> FTSemTyping C M B.
Proof.
  intros HM IHM HC HB IHB sv tv Hen.
  destruct (IHM _ _ Hen) as [m [a [V [rank [R [Hm [Ha [HV [HR Hmem]]]]]]]]].
  destruct (ft_sem_univ_elim _ _ _ HB IHB _ _ Hen) as [b [Q [Hb HQ]]].
  exists m,b,b,(sem_stage sv s),Q. split; [exact Hm|split; [exact Hb|split; [|split; [exact HQ|]]]].
  - apply sn_conv_refl; exact (proj1 (sn_redty_at_type_sn _ _ _ HQ)).
  - eapply ft_semantic_cumul_env; eauto.
Qed.

Lemma ft_sem_elim_rule C d P F B B' :
  HasType C F (domain_cell Pi d |>> B) -> FTSemTyping C F (domain_cell Pi d |>> B) ->
  Check C d (inr P) -> FTSemCheck C d (inr P) ->
  sub (domain_axis d) P 0 B = Some B' -> FTSemTyping C (cell_apply (domain_axis d) P |>> F) B'.
Proof.
  intros HF IHF HP IHP HS sv tv Hen.
  destruct (IHF _ _ Hen) as [f [t [V [rank [R [Hf [Ht [HV [HR Hmem]]]]]]]]].
  destruct (free_law_binder_open SNRedTyAt _ _ _ _ _ _ _ Hen (check_domain_scope_proven _ _ _ HP) Ht)
    as [e [b [He [Hb ->]]]].
  destruct (IHP _ _ Hen) as [e' [He' [p [Hp Harg]]]].
  rewrite He in He'; inversion He'; subst e'.
  pose proof (close_domain_axis _ _ _ _ He) as Haxis.
  pose proof (strong_semantic_arg_open _ _ Harg) as Hsp.
  assert (HrB : raw_wf b).
  { apply raw_prepend_tail with (c:=domain_cell Pi e).
    apply open_raw. eapply free_law_type; [exact Hen|exact HF|exact Ht]. }
  destruct (sub_scoped_raw_total (domain_axis e) p b) as [b' [Hb' _]].
  { exists open_depth; exact Hsp. } { exact HrB. }
  pose proof (free_law_sub_close SNRedTyAt _ _ _ _ _ _ _ _ _ _ Hen HP HF HS Hp Hb) as E.
  rewrite Haxis,Hb' in E.
  destruct (strong_semantic_elimination _ _ _ _ _ _ _ _ HV HR Hmem Harg Hb')
    as [W [Q [HC [HQ Hmem']]]].
  exists (cell_apply (domain_axis e) p |>> f),b',W,rank,Q; split.
  - rewrite <- Haxis; eapply free_law_apply_close; eauto.
  - split; [exact E|split; [exact HC|split; [exact HQ|exact Hmem']]].
Qed.

Lemma ft_sem_seal_rule C mode E T s :
  WfCtx C ->
  HasType (project_ctx (Seal mode) C) T (univ s) -> FTSemTyping (project_ctx (Seal mode) C) T (univ s) ->
  HasType (project_ctx (Seal mode) C) E T -> FTSemTyping (project_ctx (Seal mode) C) E T ->
  FTSemTyping C (cell_seal mode |>> E) T.
Proof.
  intros Hw HT IHT HE IHE sv tv Hen.
  pose proof (free_env_project SNRedTyAt C sv tv mode Hw Hen) as Hen'.
  destruct (IHE _ _ Hen') as [e [t [V [rank [R [He [Ht [HV [HR Hmem]]]]]]]]].
  pose proof (free_law_seal_close _ _ _ _ _ _ _ _ Hen HE He) as Hseal.
  pose proof (free_law_seal_type_close _ _ _ _ _ _ _ _ Hen HT Ht) as Hty.
  exists (cell_seal mode |>> e),t,V,rank,R; split; [exact Hseal|split; [exact Hty|split; [exact HV|split; [exact HR|]]]].
  eapply osnc_seal; [exact (sn_redty_candidate _ _ _ HR)| |exact Hmem].
  eapply (free_law_typed SNRedTyAt); [exact Hen|eapply h_seal; eauto|exact Hseal].
Qed.

From VTape Require Import NativeStrictReductionRegression.

(** Every well-formed context with no free declarations has a semantic
    environment: term binders are interpreted by neutral free variables,
    not necessarily by closed inhabitants of their types. *)
Theorem native_ft_sn_fundamental_mutual :
  (forall C, WfCtx C -> free_decls (stages C)=[] -> exists sv tv, FreeTermEnv SNRedTyAt C sv tv) /\
  (forall C d q, Check C d q -> FTSemCheck C d q) /\
  (forall C M T, HasType C M T -> FTSemTyping C M T).
Proof.
  apply typing_ind.
  - intros sf tf _. exists [],[]; apply free_env_empty.
  - intros C d s rs rt Hw IH Hs Ht HC IHC HF.
    destruct d as [d|A].
    + cbn [pad_ctx push_free pad_layer append_free stages free_decls] in HF; discriminate.
    + assert (Hfs : free_decls (stages C)=[]) by exact HF.
      destruct (IH Hfs) as [sv [tv HE]].
      pose proof HE as [_ [Hsv [Htv _]]].
      assert (Es : sv=[]) by (apply length_zero_iff_nil; congruence).
      assert (Et : tv=[]) by (apply length_zero_iff_nil; congruence).
      subst sv tv.
      destruct (IHC _ _ HE) as [e [He HQ]].
      change (Some (TermDomain A) = Some e) in He; inversion He; subst e.
      destruct HQ as [R HR].
      exists [],[]. eapply free_env_push_free_term; [exact HE|exact Hs|exact Ht|exact HR].
  - intros C d s Hw IHW HC IHC Hnf.
    assert (Hnf' : free_decls (stages C)=[]) by (destruct d; exact Hnf).
    destruct (IHW Hnf') as [sv [tv HE]].
    destruct (IHC _ _ HE) as [e [He HQ]].
    destruct d as [d|A].
    + cbn [close_domain] in He. inversion He; subst e.
      destruct HQ as [p [v [-> Hv]]].
      exists (v::sv),tv. eapply free_env_push_stage; [exact HE|exact HC|].
      exists v; auto.
    + cbn [close_domain] in He.
      destruct (close_locals sv tv A) as [a|] eqn:Ha; [|discriminate].
      inversion He; subst e. destruct HQ as [R HR].
      exists sv,(var (FVar d0)::tv).
      eapply free_env_push_term; [exact HE|exact HC|exact Ha|exact HR|apply osnc_free_var; exact (sn_redty_candidate _ _ _ HR)|reflexivity].
  - intros; eapply ft_sem_stage_check; eauto.
  - intros; eapply ft_sem_term_check; eauto.
  - intros; eapply ft_sem_head; eauto.
  - intros; eapply ft_sem_lam_rule; eauto.
  - intros; eapply ft_sem_pi_rule; eauto.
  - intros; eapply ft_sem_elim_rule; eauto.
  - intros; eapply ft_sem_seal_rule; eauto.
  - intros; eapply ft_sem_cumul_rule; eauto.
Qed.

Theorem native_ft_sn_fundamental C M T : HasType C M T -> FTSemTyping C M T.
Proof. exact (proj2 (proj2 native_ft_sn_fundamental_mutual) C M T). Qed.

Theorem native_strong_normalization_no_free_stage C M T :
  free_decls (stages C)=[] -> HasType C M T -> ContractSN M.
Proof.
  intros Hnf HT.
  pose proof (typing_context_wf _ _ _ HT) as HW.
  destruct (proj1 native_ft_sn_fundamental_mutual _ HW Hnf) as [sv [tv HE]].
  destruct (native_ft_sn_fundamental _ _ _ HT sv tv HE) as [m [t [V [rank [R [Hm [Ht [HV [HR Hmem]]]]]]]]].
  pose proof (sn_semantic_member _ _ _ _ HR Hmem) as Hsn.
  apply (sn_close_locals_reflect sv tv M m).
  - apply open_terms_local_images; exact (free_env_terms _ _ _ _ HE).
  - exact (proj1 (native_typing_raw_wf _ _ _ HT)).
  - exact Hm.
  - exact Hsn.
Qed.

(** Compatibility results for the no-free-declarations fragment.

    The strong fundamental induction is now performed exactly once, in
    [NativeFreeTermSNFundamental], for the more general free-term fragment.
    The original semantic predicates and public no-free/closed corollaries
    are retained as a restriction of that result. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeStrongNormalization NativeSNInterpretation NativeSNRules NativeOpenClosure NativeFreeTermEnvironment NativeSemanticEnvDef NativeLocalInstantiation NativeReducibility NativeStageValuation NativeCanonicity NativeStrictReduction NativeStrictReductionRegression.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition OpenSemEnv (I:SNInterp) C sv tv :=
  NoFree C /\ length sv = depth_stage C /\ length tv = depth_term C /\ Forall OpenTerm tv /\
  ValidStageVal C (fun _=>ord_zero) (local_values sv) /\
  (forall i p A, nth_error tv i=Some p ->
    lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
    exists A' rank R, close_locals sv tv A=Some A' /\ I rank A' R /\ R p).

Lemma open_env_to_free I C sv tv : OpenSemEnv I C sv tv -> FreeTermEnv I C sv tv.
Proof.
  intros [[Hfs Hft] [Hls [Hlt [Hterms [HV HS]]]]].
  split; [exact Hfs|split; [exact Hls|split; [exact Hlt|split; [exact Hterms|split; [exact HV|]]]]].
  split; [exact HS|intros x A HL; rewrite Hft in HL; discriminate].
Qed.

Lemma free_env_to_open I C sv tv :
  NoFree C -> FreeTermEnv I C sv tv -> OpenSemEnv I C sv tv.
Proof.
  intros Hnf [Hfs [Hls [Hlt [Hterms [HV [HS HF]]]]]].
  split; [exact Hnf|split; [exact Hls|split; [exact Hlt|split; [exact Hterms|split; assumption]]]].
Qed.

Theorem open_sem_env_restriction I C sv tv :
  OpenSemEnv I C sv tv <-> NoFree C /\ FreeTermEnv I C sv tv.
Proof.
  split; [intro H; split; [exact (proj1 H)|now apply open_env_to_free]|].
  intros [Hnf H]; now apply free_env_to_open.
Qed.

Theorem open_env_push_term I C sv tv A a p rank R s :
  OpenSemEnv I C sv tv -> Check C (TermDomain A) (inl s) ->
  close_locals sv tv A = Some a -> I rank a R -> R p -> OpenTerm p ->
  OpenSemEnv I (push_local (TermDomain A) C) sv (p::tv).
Proof.
  intros HE HC HA HR HP Hopen. apply free_env_to_open.
  - exact (proj1 HE).
  - eapply free_env_push_term; eauto using open_env_to_free.
Qed.

Theorem open_env_push_stage I C sv tv d s v :
  OpenSemEnv I C sv tv -> Check C (StageDomain d) (inl s) ->
  stage_argument (sem_decl sv d) (stage (literal_stage v)) ->
  OpenSemEnv I (push_local (StageDomain d) C) (v::sv) tv.
Proof.
  intros HE HC H. apply free_env_to_open.
  - exact (proj1 HE).
  - eapply free_env_push_stage; eauto using open_env_to_free.
Qed.

Definition SNSemTyping C M T :=
  forall sv tv, OpenSemEnv SNRedTyAt C sv tv ->
  exists m t V rank R, close_locals sv tv M = Some m /\ close_locals sv tv T = Some t /\
    Conv t V /\ SNRedTyAt rank V R /\ R m.
Definition SNSemQuery sv tv e q := FTSemQuery sv tv e q.
Definition SNSemCheck C d q :=
  forall sv tv, OpenSemEnv SNRedTyAt C sv tv ->
    exists e, close_domain sv tv d = Some e /\ SNSemQuery sv tv e q.

Lemma free_sem_typing_to_open C M T :
  FTSemTyping C M T -> SNSemTyping C M T.
Proof. intros H sv tv HE; exact (H _ _ (open_env_to_free _ _ _ _ HE)). Qed.

Lemma free_sem_check_to_open C d q :
  FTSemCheck C d q -> SNSemCheck C d q.
Proof. intros H sv tv HE; exact (H _ _ (open_env_to_free _ _ _ _ HE)). Qed.

Theorem open_sem_typing_restriction C M T :
  NoFree C -> (SNSemTyping C M T <-> FTSemTyping C M T).
Proof.
  intro HF; split; [|apply free_sem_typing_to_open].
  intros H sv tv HE; exact (H _ _ (free_env_to_open _ _ _ _ HF HE)).
Qed.

Theorem open_sem_check_restriction C d q :
  NoFree C -> (SNSemCheck C d q <-> FTSemCheck C d q).
Proof.
  intro HF; split; [|apply free_sem_check_to_open].
  intros H sv tv HE; exact (H _ _ (free_env_to_open _ _ _ _ HF HE)).
Qed.

Theorem native_sn_fundamental_mutual :
  (forall C, WfCtx C -> NoFree C -> exists sv tv, OpenSemEnv SNRedTyAt C sv tv) /\
  (forall C d q, Check C d q -> SNSemCheck C d q) /\
  (forall C M T, HasType C M T -> SNSemTyping C M T).
Proof.
  destruct native_ft_sn_fundamental_mutual as [Henv [Hcheck Htype]].
  split.
  - intros C HW HF. destruct (Henv C HW (proj1 HF)) as [sv [tv HE]].
    exists sv,tv; now apply free_env_to_open.
  - split.
    + intros C d q HC. apply free_sem_check_to_open; now apply Hcheck.
    + intros C M T HT. apply free_sem_typing_to_open; now apply Htype.
Qed.

Theorem native_sn_fundamental C M T : HasType C M T -> SNSemTyping C M T.
Proof. exact (proj2 (proj2 native_sn_fundamental_mutual) C M T). Qed.

Theorem native_strong_normalization_nofree C M T :
  NoFree C -> HasType C M T -> ContractSN M.
Proof.
  intros Hnf HT; exact (native_strong_normalization_no_free_stage _ _ _ (proj1 Hnf) HT).
Qed.

Theorem native_closed_strong_normalization sf tf M T :
  HasType (emp_ctx sf tf) M T -> ContractSN M.
Proof. apply native_strong_normalization_nofree; split; reflexivity. Qed.

Theorem native_closed_strict_parallel_sn sf tf M T :
  HasType (emp_ctx sf tf) M T -> Acc (fun N M => StrictParallel M N) M.
Proof. intro H; apply contract_sn_strict_parallel, (native_closed_strong_normalization sf tf M T); exact H. Qed.

Lemma headstep_contract1 M N : HeadStep M N -> Contract1 M N.
Proof. induction 1; eauto using contract1_seal,contract1_beta,contract1_tail. Qed.

Lemma head_next_contract1 u t : HeadNext u t -> Contract1 t u.
Proof. unfold HeadNext; intro H; apply headstep_contract1, head_reduce_sound; exact H. Qed.

Theorem contract_sn_head_accessible M : ContractSN M -> Acc HeadNext M.
Proof.
  intro H; induction H as [M H IH]; constructor.
  intros u Hu; apply IH, head_next_contract1; exact Hu.
Qed.

Theorem native_closed_head_eval_terminates sf tf M T :
  HasType (emp_ctx sf tf) M T -> exists fuel N, head_eval fuel M = Some N.
Proof.
  intro HT; apply (proj1 (head_accessible_iff_evaluates M)).
  apply contract_sn_head_accessible, (native_closed_strong_normalization sf tf M T); exact HT.
Qed.

Print Assumptions native_sn_fundamental_mutual.
Print Assumptions native_strong_normalization_nofree.
Print Assumptions native_closed_strong_normalization.
Print Assumptions native_closed_strict_parallel_sn.
Print Assumptions native_closed_head_eval_terminates.
