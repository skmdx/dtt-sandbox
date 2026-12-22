From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeReducibility NativeReducibilityTower
  NativeReducibilityTransfer NativeCoherence NativeSemanticElimination NativeLocalInstantiation
  NativeSemanticEnvDef NativeStageInstantiation NativeTypingScope NativeTypingScopeTransfer
  NativeCanonicityShapes NativePiInversion.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition SemTyping C M T :=
  forall sv tv, SemEnv C sv tv ->
  exists m t rank R, close_locals sv tv M = Some m /\ close_locals sv tv T = Some t /\
    NativeRedTyAt rank t R /\ R m.
Definition SemQuery sv tv e q :=
  match q with
  | inl s => match e with
    | TermDomain A => exists R, NativeRedTyAt (sem_stage sv s) A R
    | StageDomain d => exists p, stage_argument d p
    end
  | inr P => exists p, close_locals sv tv P = Some p /\ NativeSemanticArg e p
  end.
Definition SemCheck C d q :=
  forall sv tv, SemEnv C sv tv ->
  exists e, close_domain sv tv d = Some e /\ SemQuery sv tv e q.

Lemma sem_env_val C sv tv : SemEnv C sv tv ->
  ValidStageVal C (fun _=>ord_zero) (local_values sv).
Proof. unfold SemEnv; tauto. Qed.
Lemma sem_env_closed C sv tv : SemEnv C sv tv -> closed_terms tv.
Proof. unfold SemEnv; tauto. Qed.
Lemma sem_env_depth C sv tv : SemEnv C sv tv ->
  cdepth C = depth4 0 (length sv) 0 (length tv).
Proof. intros [[Hs Ht] [Es [Et _]]]. unfold cdepth,fs,ft,flag; now rewrite Hs,Ht,Es,Et. Qed.
Lemma sem_close_stage_wf_univ C sv tv s :
  SemEnv C sv tv -> StageWf C s ->
  close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s))).
Proof.
  intros [[Hs Ht] [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Universe s Hs Es Hw).
Qed.
Lemma sem_close_stage_wf_atom C sv tv s :
  SemEnv C sv tv -> StageWf C s ->
  close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s))).
Proof.
  intros [[Hs Ht] [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Atom s Hs Es Hw).
Qed.

Lemma sem_univ_elim (cl : NativeClosureLaws) C M s :
  HasType C M (univ s) -> SemTyping C M (univ s) ->
  forall sv tv, SemEnv C sv tv ->
  exists m R, close_locals sv tv M = Some m /\ NativeRedTyAt (sem_stage sv s) m R.
Proof.
  intros HT Hsem sv tv Henv.
  pose proof (native_typing_scope _ _ _ HT) as [_ [_ Hs]].
  rewrite (sem_env_depth _ _ _ Henv) in Hs.
  change (stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true) in Hs.
  destruct (Hsem _ _ Henv) as [m [t [r [P [Hm [Ht [HP Hmem]]]]]]].
  pose proof (law_univ cl sv tv s (sem_env_closed _ _ _ Henv) Hs) as E.
  rewrite E in Ht; inversion Ht; subst t.
  destruct (native_redty_at_universe_inv _ _ _ HP) as [_ H].
  destruct (proj1 (H m) Hmem) as [Q HQ].
  exists m,Q; auto.
Qed.

Definition RedDomain rank e (RA : NativePred) :=
  match e with
  | TermDomain A => NativeRedTyAt rank A RA
  | StageDomain d => RA = stage_argument d /\ exists p, stage_argument d p
  end.
Lemma red_domain_arg rank e RA p : RedDomain rank e RA -> RA p -> NativeSemanticArg e p.
Proof.
  destruct e as [d|A]; simpl; intros H Hp.
  - destruct H as [-> _]; exact Hp.
  - exists rank,RA; auto.
Qed.
Lemma red_domain_closed rank e RA p : RedDomain rank e RA -> RA p -> NativeClosed (domain_axis e) p.
Proof. intros H Hp; apply native_semantic_arg_closed; eauto using red_domain_arg. Qed.
Lemma close_domain_axis sv tv d e : close_domain sv tv d = Some e -> domain_axis d = domain_axis e.
Proof.
  destruct d as [d|A]; simpl; intro H.
  - inversion H; reflexivity.
  - destruct (close_locals sv tv A); [|discriminate]. inversion H; reflexivity.
Qed.
Definition codomain_family a B p z :=
  forall U, sub a p 0 B = Some U -> forall rank R, NativeRedTyAt rank U R -> R z.
Lemma interpreted_family a B p U rank R :
  sub a p 0 B = Some U -> NativeRedTyAt rank U R ->
  forall z, R z <-> codomain_family a B p z.
Proof.
  intros HU HR z; split.
  - intros Hz V HV m Q HQ; rewrite HU in HV; inversion HV; subst V.
    assert (Hraw : raw_wf U).
    { apply native_closed_raw. apply (proj1 (native_redty_unfold rank _ _)) in HR.
      exact (proj1 (native_redty_type_head _ _ _ _ HR)). }
    eapply (native_redty_coherence_proven rank m U U R Q HR HQ (conv_refl_native _ Hraw)); exact Hz.
  - intro H; exact (H U HU rank R HR).
Qed.
Lemma family_interpreted a B p U rank R :
  sub a p 0 B = Some U -> NativeRedTyAt rank U R ->
  NativeRedTyAt rank U (codomain_family a B p).
Proof.
  intros HU HR; apply (proj2 (native_redty_unfold rank _ _)).
  eapply nr_ext; [apply (proj1 (native_redty_unfold rank _ _)); exact HR|now apply interpreted_family with (U:=U) (rank:=rank)].
Qed.
Theorem semantic_pi_intro rank d B RA :
  RedDomain rank d RA -> NativeClosed Term (domain_cell Pi d |>> B) ->
  (forall p, RA p -> exists U R, sub (domain_axis d) p 0 B = Some U /\ NativeRedTyAt rank U R) ->
  NativeRedTyAt rank (domain_cell Pi d |>> B) (native_product (domain_axis d) RA (codomain_family (domain_axis d) B)).
Proof.
  intros HD Hcl HB. apply (proj2 (native_redty_unfold rank _ _)).
  destruct d as [d|A]; simpl in *.
  - destruct HD as [-> Hinh]; apply nr_pi_stage; auto.
    + intros p Hp; destruct (HB _ Hp) as [U [R [HU HR]]]; eauto.
    + intros p Hp U HU; destruct (HB _ Hp) as [V [R [HV HR]]].
      rewrite HU in HV; inversion HV; subst V.
      apply (proj1 (native_redty_unfold rank _ _)); now apply family_interpreted with (U:=U) (rank:=rank) (R:=R).
  - apply nr_pi_term; [exact Hcl|apply (proj1 (native_redty_unfold rank _ _)); exact HD| |].
    + intros p Hp; destruct (HB _ Hp) as [U [R [HU HR]]]; eauto.
    + intros p Hp U HU; destruct (HB _ Hp) as [V [R [HV HR]]].
      rewrite HU in HV; inversion HV; subst V.
      apply (proj1 (native_redty_unfold rank _ _)); now apply family_interpreted with (U:=U) (rank:=rank) (R:=R).
Qed.
Theorem semantic_lambda_intro_native rank d B M RA :
  RedDomain rank d RA -> NativeClosed Term (domain_cell Pi d |>> B) ->
  NativeClosed Term (domain_cell Lambda d |>> M) ->
  (forall p, RA p -> exists U R m, sub (domain_axis d) p 0 B = Some U /\
      NativeRedTyAt rank U R /\ sub (domain_axis d) p 0 M = Some m /\ R m) ->
  exists R, NativeRedTyAt rank (domain_cell Pi d |>> B) R /\ R (domain_cell Lambda d |>> M).
Proof.
  intros HD Hpi Hlam HB.
  exists (native_product (domain_axis d) RA (codomain_family (domain_axis d) B)); split.
  - apply semantic_pi_intro; auto.
    intros p Hp; destruct (HB p Hp) as [U [R [m [HU [HR _]]]]]; eauto.
  - apply native_product_lambda; [exact Hlam|eauto using red_domain_closed| |].
    + intros p Hp; destruct (HB p Hp) as [U [R [m [HU [HR _]]]]].
      apply (native_redty_at_good_proven rank U); now apply family_interpreted with (R:=R).
    + intros p Hp; destruct (HB p Hp) as [U [R [m [HU [HR [Hm Hmem]]]]]].
      exists m; split; [exact Hm|apply (interpreted_family _ _ _ _ _ _ HU HR); exact Hmem].
Qed.

Definition rank_join (r s : ord_w2) := Ord (Datatypes.S (Nat.max (ord_tier r) (ord_tier s))) 0.
Lemma rank_join_left r s : ord_le r (rank_join r s).
Proof. unfold rank_join,ord_le; simpl; left; pose proof (Nat.le_max_l (ord_tier r) (ord_tier s)); lia. Qed.
Lemma rank_join_right r s : ord_le s (rank_join r s).
Proof. unfold rank_join,ord_le; simpl; left; pose proof (Nat.le_max_r (ord_tier r) (ord_tier s)); lia. Qed.

Lemma semantic_member_change rank m U R Q t :
  NativeRedTyAt rank U R -> NativeRedTyAt m U Q -> R t -> Q t.
Proof.
  intros HR HQ Hmem.
  assert (Hraw : raw_wf U).
  { apply native_closed_raw; apply (proj1 (native_redty_unfold rank _ _)) in HR.
    exact (proj1 (native_redty_type_head _ _ _ _ HR)). }
  eapply (native_redty_coherence_proven rank m U U R Q HR HQ (conv_refl_native _ Hraw)); exact Hmem.
Qed.

Lemma check_domain_scope_proven C d q : Check C d q -> DomainScope C d.
Proof. intro H; pose proof (proj1 (proj2 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped native_sub_stage_scoped native_sub_term_scoped)) _ _ _ H) as [_ [HD _]]; exact HD. Qed.

Section Rules.
Variable env : NativeEnvLaws.
Variable cl : NativeClosureLaws.

Lemma sem_stage_check C d q :
  StageCheck C d q -> SemCheck C (StageDomain d) q.
Proof.
  intros H sv tv Hen. exists (StageDomain (sem_decl sv d)); split; [reflexivity|].
  destruct q as [s|P]; simpl in *.
  - destruct H as [_ Hinh].
    destruct (stage_close_inhabited C sv d (sem_env_val _ _ _ Hen) Hinh) as [v Hv].
    exists (stage (literal_stage v)),v; auto.
  - destruct H as [s [-> Hsin]].
    exists (stage (literal_stage (sem_stage sv s))); split.
    + apply (sem_close_stage_wf_atom C); [exact Hen|exact (proj1 Hsin)].
    + exists (sem_stage sv s); split; [reflexivity|].
      exact (stage_close_in C sv s d (sem_env_val _ _ _ Hen) Hsin).
Qed.

Lemma sem_term_check C A q :
  HasType C (query_subject A q) (query_type A q) ->
  SemTyping C (query_subject A q) (query_type A q) ->
  SemCheck C (TermDomain A) q.
Proof.
  destruct q as [s|P]; simpl; intros HT Hsem sv tv Hen.
  - destruct (sem_univ_elim cl _ _ _ HT Hsem _ _ Hen) as [a [R [Ha HR]]].
    exists (TermDomain a); split; [simpl; now rewrite Ha|exists R; exact HR].
  - destruct (Hsem _ _ Hen) as [p [a [rank [R [Hp [Ha [HR Hmem]]]]]]].
    exists (TermDomain a); split; [simpl; now rewrite Ha|exists p; split; [exact Hp|exists rank,R; auto]].
Qed.

Lemma sem_head C hd T :
  WfCtx C -> HeadType C hd T -> SemTyping C (Node [] hd) T.
Proof.
  intros Hw HT sv tv Hen.
  destruct hd as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [Hlt ->]].
    destruct Hlt as [Hs [Ht Hlt]].
    specialize (Hlt (fun _=>ord_zero) (local_values sv) (sem_env_val _ _ _ Hen)).
    change (ord_lt (sem_stage sv s) (sem_stage sv t)) in Hlt.
    exists (univ (literal_stage (sem_stage sv s))), (univ (literal_stage (sem_stage sv t))),
      (ord_add (sem_stage sv t) 1), (fun u => exists R, NativeRedTyAt (sem_stage sv t) u R).
    split; [eapply sem_close_stage_wf_univ; eauto|split; [eapply sem_close_stage_wf_univ; eauto|]].
    split.
    + apply native_redty_at_universe_intro, ord_lt_succ_native.
    + exists (fun u => exists R, NativeRedTyAt (sem_stage sv s) u R); now apply native_redty_at_universe_intro.
  - destruct HT as [_ HT]. destruct Hen as [[_ Hfree] _]; rewrite Hfree in HT; discriminate.
  - exact (env_lookup env _ _ _ _ _ Hw Hen HT).
Qed.
Lemma semantic_cumul_env C sv tv A B a b rank m R Q t :
  SemEnv C sv tv -> Cumul C A B ->
  close_locals sv tv A = Some a -> close_locals sv tv B = Some b ->
  NativeRedTyAt rank a R -> NativeRedTyAt m b Q -> R t -> Q t.
Proof.
  intros Hen [HC|[s [u [HC [Hle HD]]]]] Ha Hb HR HQ HM.
  - assert (H : Conv a b) by exact (close_locals_conv sv tv A B a b (sem_env_closed _ _ _ Hen) HC Ha Hb).
    apply (native_redty_coherence_proven _ _ _ _ _ _ HR HQ H); exact HM.
  - destruct Hle as [Hs [Hu Hle]].
    specialize (Hle (fun _=>ord_zero) (local_values sv) (sem_env_val _ _ _ Hen)).
    change (ord_le (sem_stage sv s) (sem_stage sv u)) in Hle.
    pose proof (sem_close_stage_wf_univ _ _ _ _ Hen Hs) as HUs.
    pose proof (sem_close_stage_wf_univ _ _ _ _ Hen Hu) as HUu.
    assert (HC' : Conv a (univ (literal_stage (sem_stage sv s)))) by exact (close_locals_conv sv tv A (univ s) a _ (sem_env_closed _ _ _ Hen) HC Ha HUs).
    assert (HD' : Conv (univ (literal_stage (sem_stage sv u))) b) by exact (close_locals_conv sv tv (univ u) B _ b (sem_env_closed _ _ _ Hen) HD HUu Hb).
    pose proof (native_redty_at_universe_intro (ord_add (sem_stage sv s) 1) (sem_stage sv s) (ord_lt_succ_native _)) as HI.
    pose proof (native_redty_at_universe_intro (ord_add (sem_stage sv u) 1) (sem_stage sv u) (ord_lt_succ_native _)) as HJ.
    destruct (proj1 (native_redty_coherence_proven _ _ _ _ _ _ HR HI HC' t) HM) as [P HP].
    apply (proj1 (native_redty_coherence_proven _ _ _ _ _ _ HJ HQ HD' t)).
    exists P; eapply native_redty_mono_le; eauto.
Qed.
Lemma sem_cumul_rule C M A B s :
  HasType C M A -> SemTyping C M A -> Cumul C A B ->
  HasType C B (univ s) -> SemTyping C B (univ s) -> SemTyping C M B.
Proof.
  intros HM IHM HC HB IHB sv tv Hen.
  destruct (IHM _ _ Hen) as [m [a [rank [R [Hm [Ha [HR Hmem]]]]]]].
  destruct (sem_univ_elim cl _ _ _ HB IHB _ _ Hen) as [b [Q [Hb HQ]]].
  exists m,b,(sem_stage sv s),Q; repeat split; auto.
  eapply semantic_cumul_env; eauto.
Qed.

Lemma sem_elim_rule C d P F B B' :
  HasType C F (domain_cell Pi d |>> B) -> SemTyping C F (domain_cell Pi d |>> B) ->
  Check C d (inr P) -> SemCheck C d (inr P) ->
  sub (domain_axis d) P 0 B = Some B' -> SemTyping C (cell_apply (domain_axis d) P |>> F) B'.
Proof.
  intros HF IHF HP IHP HS sv tv Hen.
  destruct (IHF _ _ Hen) as [f [t [rank [R [Hf [Ht [HR Hmem]]]]]]].
  destruct (law_binder_open cl _ _ _ _ _ _ _ Hen (check_domain_scope_proven _ _ _ HP) Ht) as [e [b [He [Hb ->]]]].
  destruct (IHP _ _ Hen) as [e' [He' [p [Hp Harg]]]].
  rewrite He in He'; inversion He'; subst e'.
  pose proof (close_domain_axis _ _ _ _ He) as Haxis.
  pose proof (native_semantic_arg_closed _ _ Harg) as Hsp.
  assert (HrB : raw_wf b).
  { apply (proj1 (native_redty_unfold rank _ _)) in HR.
    apply native_redty_type_head in HR as [Hcl _].
    exact (proj1 (raw_pi_parts _ _ (native_closed_raw _ Hcl))). }
  destruct (native_sub_exists _ _ _ Hsp HrB) as [b' Hb'].
  pose proof (law_sub_close cl _ _ _ _ _ _ _ _ _ _ Hen HP HF HS Hp Hb) as E.
  rewrite Haxis,Hb' in E.
  destruct (native_semantic_elimination _ _ _ _ _ _ _ HR Hmem Harg Hb') as [Q [HQ Hmem']].
  exists (cell_apply (domain_axis e) p |>> f),b',rank,Q; split.
  - rewrite <- Haxis; eapply law_apply_close; eauto.
  - repeat split; auto.
Qed.
Lemma sem_seal_rule C mode E T s :
  WfCtx C ->
  HasType (project_ctx (Seal mode) C) T (univ s) -> SemTyping (project_ctx (Seal mode) C) T (univ s) ->
  HasType (project_ctx (Seal mode) C) E T -> SemTyping (project_ctx (Seal mode) C) E T ->
  SemTyping C (cell_seal mode |>> E) T.
Proof.
  intros Hw HT IHT HE IHE sv tv Hen.
  pose proof (env_project env C sv tv mode Hw Hen) as Hen'.
  destruct (IHE _ _ Hen') as [e [t [rank [R [He [Ht [HR Hmem]]]]]]].
  pose proof (law_seal_close cl _ _ _ _ _ _ _ Hen HE He) as Hseal.
  pose proof (law_seal_type_close cl _ _ _ _ _ _ _ Hen HT Ht) as Hty.
  exists (cell_seal mode |>> e),t,rank,R; repeat split; auto.
  eapply native_good_seal; [eapply native_redty_at_good_proven; exact HR| |exact Hmem].
  eapply (law_typed_closed cl); [exact Hen|eapply h_seal; eauto|exact Hseal].
Qed.

Lemma sem_body_member C B M s rank sv tv :
  HasType C B (univ s) -> SemTyping C B (univ s) -> SemTyping C M B ->
  SemEnv C sv tv -> ord_le (sem_stage sv s) rank ->
  exists b R m, close_locals sv tv B = Some b /\ NativeRedTyAt rank b R /\
    close_locals sv tv M = Some m /\ R m.
Proof.
  intros HB IHB IHM Hen Hrank.
  destruct (sem_univ_elim cl _ _ _ HB IHB _ _ Hen) as [b [R [Hb HR]]].
  destruct (IHM _ _ Hen) as [m [b' [rank' [R' [Hm [Hb' [HR' Hmem]]]]]]].
  rewrite Hb in Hb'; inversion Hb'; subst b'.
  exists b,R,m; split; [exact Hb|split; [eauto using native_redty_mono_le|split; [exact Hm|]]].
  eapply semantic_member_change; eauto.
Qed.

Lemma sem_lambda_rule C d M B sd sc :
  Check C d (inl sd) -> SemCheck C d (inl sd) ->
  HasType (push_local d C) B (univ sc) -> SemTyping (push_local d C) B (univ sc) ->
  HasType (push_local d C) M B -> SemTyping (push_local d C) M B ->
  SemTyping C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B).
Proof.
  intros HD IHD HB IHB HM IHM sv tv Hen.
  destruct (IHD _ _ Hen) as [e [He Hquery]].
  destruct (law_under_total cl _ _ _ _ _ _ Hen HB) as [b Hb].
  destruct (law_under_total cl _ _ _ _ _ _ Hen HM) as [m Hm].
  pose proof (check_domain_scope_proven _ _ _ HD) as Hscope.
  pose proof (law_binder_close cl _ _ _ _ _ _ _ Pi Hen Hscope He Hb) as Hpiclose.
  pose proof (law_binder_close cl _ _ _ _ _ _ _ Lambda Hen Hscope He Hm) as Hlamclose.
  assert (HT : HasType C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B)) by (eapply h_lam; eauto).
  pose proof (law_type_closed cl _ _ _ _ _ _ Hen HT Hpiclose) as Hpiclosed.
  pose proof (law_typed_closed cl _ _ _ _ _ _ Hen HT Hlamclose) as Hlamclosed.
  destruct d as [d|A]; simpl in He.
  - inversion He; subst e. simpl in Hquery.
    destruct (stage_rank_bound sv d sc) as [rank Hbound].
    assert (Hdom : RedDomain rank (StageDomain (sem_decl sv d)) (stage_argument (sem_decl sv d))) by (simpl; auto).
    assert (Hbody : forall p, stage_argument (sem_decl sv d) p ->
        exists U R u, sub Stage p 0 b = Some U /\ NativeRedTyAt rank U R /\
          sub Stage p 0 m = Some u /\ R u).
    { intros p [v [-> Hv]].
      assert (Hp : stage_argument (sem_decl sv d) (stage (literal_stage v))) by (exists v; auto).
      pose proof (env_push_stage env _ _ _ _ _ _ Hen HD Hp) as Hen'.
      destruct (sem_body_member _ _ _ _ _ _ _ HB IHB IHM Hen' (Hbound v Hv)) as [U [R [u [HU [HR [Hu Hmem]]]]]].
      exists U,R,u; split.
      - rewrite <- (law_extend_stage_close cl _ _ _ _ _ _ _ _ Hen HB Hb); exact HU.
      - split; [exact HR|split; [|exact Hmem]].
        rewrite <- (law_extend_stage_close cl _ _ _ _ _ _ _ _ Hen HM Hm); exact Hu. }
    destruct (semantic_lambda_intro_native rank _ _ _ _ Hdom Hpiclosed Hlamclosed Hbody) as [R [HR Hmem]].
    exists (domain_cell Lambda (StageDomain (sem_decl sv d)) |>> m),
      (domain_cell Pi (StageDomain (sem_decl sv d)) |>> b),rank,R; repeat split; auto.
  - destruct (close_locals sv tv A) as [a|] eqn:HA; [|discriminate].
    inversion He; subst e; simpl in Hquery.
    destruct Hquery as [RA HRA].
    set (rank := rank_join (sem_stage sv sd) (sem_stage sv sc)).
    assert (Hdom : RedDomain rank (TermDomain a) RA) by
      (simpl; eapply native_redty_mono_le; [apply rank_join_left|exact HRA]).
    assert (Hbody : forall p, RA p ->
        exists U R u, sub Term p 0 b = Some U /\ NativeRedTyAt rank U R /\
          sub Term p 0 m = Some u /\ R u).
    { intros p Hp.
      pose proof (red_domain_closed _ _ _ _ Hdom Hp) as Hsp.
      pose proof (env_push_term env _ _ _ _ _ _ _ _ _ Hen HD HA HRA Hp) as Hen'.
      destruct (sem_body_member _ _ _ _ _ _ _ HB IHB IHM Hen' (rank_join_right (sem_stage sv sd) (sem_stage sv sc))) as [U [R [u [HU [HR [Hu Hmem]]]]]].
      exists U,R,u; split.
      - rewrite <- (law_extend_term_close cl _ _ _ _ _ _ _ _ Hen Hsp HB Hb); exact HU.
      - split; [exact HR|split; [|exact Hmem]].
        rewrite <- (law_extend_term_close cl _ _ _ _ _ _ _ _ Hen Hsp HM Hm); exact Hu. }
    destruct (semantic_lambda_intro_native rank _ _ _ _ Hdom Hpiclosed Hlamclosed Hbody) as [R [HR Hmem]].
    exists (domain_cell Lambda (TermDomain a) |>> m),
      (domain_cell Pi (TermDomain a) |>> b),rank,R; repeat split; auto.
Qed.

Lemma sem_pi_rule C d B sd s :
  Check C d (inl sd) -> SemCheck C d (inl sd) -> StageLe C sd s ->
  HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)) ->
  SemTyping (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)) ->
  SemTyping C (domain_cell Pi d |>> B) (univ s).
Proof.
  intros HD IHD Hle HB IHB sv tv Hen.
  destruct (IHD _ _ Hen) as [e [He Hquery]].
  destruct (law_under_total cl _ _ _ _ _ _ Hen HB) as [b Hb].
  pose proof (check_domain_scope_proven _ _ _ HD) as Hscope.
  pose proof (law_binder_close cl _ _ _ _ _ _ _ Pi Hen Hscope He Hb) as Hpiclose.
  assert (HT : HasType C (domain_cell Pi d |>> B) (univ s)) by (eapply h_pi; eauto).
  pose proof (law_typed_closed cl _ _ _ _ _ _ Hen HT Hpiclose) as Hpiclosed.
  pose proof (sem_close_stage_wf_univ _ _ _ _ Hen (proj1 (proj2 Hle))) as HUs.
  assert (Hinterpret : exists R, NativeRedTyAt (sem_stage sv s) (domain_cell Pi e |>> b) R).
  { destruct d as [d|A]; simpl in He.
    - inversion He; subst e; simpl in Hquery.
      assert (Hdom : RedDomain (sem_stage sv s) (StageDomain (sem_decl sv d)) (stage_argument (sem_decl sv d))) by (simpl; auto).
      assert (Hbody : forall p, stage_argument (sem_decl sv d) p ->
          exists U R, sub Stage p 0 b = Some U /\ NativeRedTyAt (sem_stage sv s) U R).
      { intros p [v [-> Hv]].
        assert (Hp : stage_argument (sem_decl sv d) (stage (literal_stage v))) by (exists v; auto).
        pose proof (env_push_stage env _ _ _ _ _ _ Hen HD Hp) as Hen'.
        change (HasType (push_local (StageDomain d) C) B (univ (lift_stage 1 0 s))) in HB.
        change (SemTyping (push_local (StageDomain d) C) B (univ (lift_stage 1 0 s))) in IHB.
        destruct (sem_univ_elim cl _ _ _ HB IHB _ _ Hen') as [U [R [HU HR]]].
        exists U,R; split.
        - rewrite <- (law_extend_stage_close cl _ _ _ _ _ _ _ _ Hen HB Hb); exact HU.
        - change (NativeRedTyAt (closed_stage (v::sv) (lift_stage 1 0 s)) U R) in HR.
          rewrite closed_stage_lift in HR; exact HR. }
      eexists; eapply semantic_pi_intro; eauto.
    - destruct (close_locals sv tv A) as [a|] eqn:HA; [|discriminate].
      inversion He; subst e; simpl in Hquery.
      destruct Hquery as [RA HRA].
      assert (Hdom : RedDomain (sem_stage sv s) (TermDomain a) RA).
      { simpl; eapply native_redty_mono_le; [eapply stage_close_le; eauto using sem_env_val|exact HRA]. }
      assert (Hbody : forall p, RA p ->
          exists U R, sub Term p 0 b = Some U /\ NativeRedTyAt (sem_stage sv s) U R).
      { intros p Hp.
        pose proof (red_domain_closed _ _ _ _ Hdom Hp) as Hsp.
        pose proof (env_push_term env _ _ _ _ _ _ _ _ _ Hen HD HA HRA Hp) as Hen'.
        change (HasType (push_local (TermDomain A) C) B (lift Stage 0 0 (univ s))) in HB.
        change (SemTyping (push_local (TermDomain A) C) B (lift Stage 0 0 (univ s))) in IHB.
        rewrite native_lift_zero in HB,IHB.
        destruct (sem_univ_elim cl _ _ _ HB IHB _ _ Hen') as [U [R [HU HR]]].
        exists U,R; split; [|exact HR].
        rewrite <- (law_extend_term_close cl _ _ _ _ _ _ _ _ Hen Hsp HB Hb); exact HU. }
      eexists; eapply semantic_pi_intro; eauto. }
  exists (domain_cell Pi e |>> b), (univ (literal_stage (sem_stage sv s))),
    (ord_add (sem_stage sv s) 1), (fun t => exists R, NativeRedTyAt (sem_stage sv s) t R).
  repeat split; auto.
  apply native_redty_at_universe_intro, ord_lt_succ_native.
Qed.

Theorem native_fundamental_mutual :
  (forall C, WfCtx C -> True) /\
  (forall C d q, Check C d q -> SemCheck C d q) /\
  (forall C M T, HasType C M T -> SemTyping C M T).
Proof.
  apply typing_ind.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; eapply sem_stage_check; eauto.
  - intros; eapply sem_term_check; eauto.
  - intros; eapply sem_head; eauto.
  - intros; eapply sem_lambda_rule; eauto.
  - intros; eapply sem_pi_rule; eauto.
  - intros; eapply sem_elim_rule; eauto.
  - intros; eapply sem_seal_rule; eauto.
  - intros; eapply sem_cumul_rule; eauto.
Qed.
Theorem native_fundamental C M T : HasType C M T -> SemTyping C M T.
Proof. exact (proj2 (proj2 native_fundamental_mutual) C M T). Qed.
Theorem native_closed_fundamental : NativeClosedFundamental.
Proof.
  intros sf tf M T HT.
  destruct (native_fundamental _ _ _ HT [] [] (env_empty env sf tf)) as [m [t [rank [R [Hm [Ht [HR Hmem]]]]]]].
  change (Some M = Some m) in Hm; inversion Hm; subst m.
  change (Some T = Some t) in Ht; inversion Ht; subst t.
  exists rank,R; auto.
Qed.
End Rules.

