(** Native strong reducibility fundamental lemma. A semantic type may be
    represented by a convertible strongly normalizing type; this avoids
    assuming subject reduction or type validity. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSNInterpretation NativeSNRules
  NativeSNFundamentalDef NativeOpenEnvironment NativeOpenEnvironmentHelpers
  NativeOpenClosure NativeSNSubstitution NativeStrongNormalization NativeStrictReduction
  NativeStageInstantiation NativeStageValuation NativeSemanticEnvDef NativeSemanticEnvironmentBase
  NativeTypingScope NativeTypingScopeTransfer NativeLocalInstantiation NativeReducibility
  NativeCanonicityProgress NativeCanonicityShapes NativePiInversion NativeCoherence
  NativeUniverseCanonicity NativeFundamental.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma sn_sem_stage_check C d q : StageCheck C d q -> SNSemCheck C (StageDomain d) q.
Proof.
  intros H sv tv Hen. exists (StageDomain (sem_decl sv d)); split; [reflexivity|].
  destruct q as [s|P]; simpl in *.
  - destruct H as [_ Hinh].
    destruct (stage_close_inhabited C sv d (open_env_val _ _ _ _ Hen) Hinh) as [v Hv].
    exists (stage (literal_stage v)),v; auto.
  - destruct H as [s [-> Hsin]].
    exists (stage (literal_stage (sem_stage sv s))); split.
    + eapply open_sem_close_stage_wf_atom; [exact Hen|exact (proj1 Hsin)].
    + exists (sem_stage sv s); split; [reflexivity|].
      exact (stage_close_in C sv s d (open_env_val _ _ _ _ Hen) Hsin).
Qed.

Lemma sn_sem_term_check C A q :
  HasType C (query_subject A q) (query_type A q) ->
  SNSemTyping C (query_subject A q) (query_type A q) -> SNSemCheck C (TermDomain A) q.
Proof.
  destruct q as [s|P]; simpl; intros HT Hsem sv tv Hen.
  - destruct (sn_sem_univ_elim _ _ _ HT Hsem _ _ Hen) as [a [R [Ha HR]]].
    exists (TermDomain a); split; [simpl; now rewrite Ha|exists R; exact HR].
  - destruct (Hsem _ _ Hen) as [p [a [V [rank [R [Hp [Ha [HC [HR Hmem]]]]]]]]].
    exists (TermDomain a); split; [simpl; now rewrite Ha|exists p; split; [exact Hp|exists V,rank,R; auto]].
Qed.

Lemma sn_sem_head C hd T :
  WfCtx C -> HeadType C hd T -> SNSemTyping C (Node [] hd) T.
Proof.
  intros Hw HT sv tv Hen.
  destruct hd as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [Hlt ->]]. destruct Hlt as [Hs [Ht Hlt]].
    specialize (Hlt (fun _=>ord_zero) (local_values sv) (open_env_val _ _ _ _ Hen)).
    change (ord_lt (sem_stage sv s) (sem_stage sv t)) in Hlt.
    exists (univ (literal_stage (sem_stage sv s))), (univ (literal_stage (sem_stage sv t))),
      (univ (literal_stage (sem_stage sv t))), (ord_add (sem_stage sv t) 1),
      (fun u => exists R, SNRedTyAt (sem_stage sv t) u R).
    split; [eapply open_sem_close_stage_wf_univ; eauto|split; [eapply open_sem_close_stage_wf_univ; eauto|]].
    split; [apply sn_conv_refl; reflexivity|]. split.
    + apply sn_redty_at_universe, ord_lt_succ_native.
    + exists (fun u => exists R, SNRedTyAt (sem_stage sv s) u R); now apply sn_redty_at_universe.
  - destruct HT as [_ HT]. destruct Hen as [[_ Hfree] _]; rewrite Hfree in HT; discriminate.
  - destruct (open_env_lookup SNRedTyAt _ _ _ _ _ Hw Hen HT) as [p [A [rank [R [Hp [HA [HR Hmem]]]]]]].
    exists p,A,A,rank,R. split; [exact Hp|split; [exact HA|split; [|auto]]].
    apply sn_conv_refl; exact (proj1 (sn_redty_at_type_sn _ _ _ HR)).
Qed.

Lemma sn_semantic_cumul_env C sv tv A B a b V rank m R Q t :
  OpenSemEnv SNRedTyAt C sv tv -> Cumul C A B ->
  close_locals sv tv A = Some a -> close_locals sv tv B = Some b ->
  Conv a V -> SNRedTyAt rank V R -> SNRedTyAt m b Q -> R t -> Q t.
Proof.
  intros Hen [HC|[s [u [HC [Hle HD]]]]] Ha Hb HV HR HQ HM.
  all: pose proof (open_terms_local_images _ (open_env_terms _ _ _ _ Hen)) as Henvimgs.
  - assert (H : Conv a b) by exact (close_locals_conv_local sv tv A B a b Henvimgs HC Ha Hb).
    assert (H' : Conv V b) by (eapply sn_conv_trans; [apply native_conv_sym; exact HV|exact H]).
    apply (sn_redty_coherence _ _ _ _ _ _ HR HQ H'); exact HM.
  - destruct Hle as [Hs [Hu Hle]].
    specialize (Hle (fun _=>ord_zero) (local_values sv) (open_env_val _ _ _ _ Hen)).
    change (ord_le (sem_stage sv s) (sem_stage sv u)) in Hle.
    pose proof (open_sem_close_stage_wf_univ _ _ _ _ _ Hen Hs) as HUs.
    pose proof (open_sem_close_stage_wf_univ _ _ _ _ _ Hen Hu) as HUu.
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

Lemma sn_sem_cumul_rule C M A B s :
  HasType C M A -> SNSemTyping C M A -> Cumul C A B ->
  HasType C B (univ s) -> SNSemTyping C B (univ s) -> SNSemTyping C M B.
Proof.
  intros HM IHM HC HB IHB sv tv Hen.
  destruct (IHM _ _ Hen) as [m [a [V [rank [R [Hm [Ha [HV [HR Hmem]]]]]]]]].
  destruct (sn_sem_univ_elim _ _ _ HB IHB _ _ Hen) as [b [Q [Hb HQ]]].
  exists m,b,b,(sem_stage sv s),Q. split; [exact Hm|split; [exact Hb|split; [|split; [exact HQ|]]]].
  - apply sn_conv_refl; exact (proj1 (sn_redty_at_type_sn _ _ _ HQ)).
  - eapply sn_semantic_cumul_env; eauto.
Qed.

Lemma sn_sem_elim_rule C d P F B B' :
  HasType C F (domain_cell Pi d |>> B) -> SNSemTyping C F (domain_cell Pi d |>> B) ->
  Check C d (inr P) -> SNSemCheck C d (inr P) ->
  sub (domain_axis d) P 0 B = Some B' -> SNSemTyping C (cell_apply (domain_axis d) P |>> F) B'.
Proof.
  intros HF IHF HP IHP HS sv tv Hen.
  destruct (IHF _ _ Hen) as [f [t [V [rank [R [Hf [Ht [HV [HR Hmem]]]]]]]]].
  destruct (open_law_binder_open SNRedTyAt _ _ _ _ _ _ _ Hen (check_domain_scope_proven _ _ _ HP) Ht)
    as [e [b [He [Hb ->]]]].
  destruct (IHP _ _ Hen) as [e' [He' [p [Hp Harg]]]].
  rewrite He in He'; inversion He'; subst e'.
  pose proof (close_domain_axis _ _ _ _ He) as Haxis.
  pose proof (strong_semantic_arg_open _ _ Harg) as Hsp.
  assert (HrB : raw_wf b).
  { apply raw_prepend_tail with (c:=domain_cell Pi e).
    apply open_raw. eapply open_law_type; [exact Hen|exact HF|exact Ht]. }
  destruct (sub_scoped_raw_total (domain_axis e) p b) as [b' [Hb' _]].
  { exists open_depth; exact Hsp. } { exact HrB. }
  pose proof (open_law_sub_close SNRedTyAt _ _ _ _ _ _ _ _ _ _ Hen HP HF HS Hp Hb) as E.
  rewrite Haxis,Hb' in E.
  destruct (strong_semantic_elimination _ _ _ _ _ _ _ _ HV HR Hmem Harg Hb')
    as [W [Q [HC [HQ Hmem']]]].
  exists (cell_apply (domain_axis e) p |>> f),b',W,rank,Q; split.
  - rewrite <- Haxis; eapply open_law_apply_close; eauto.
  - split; [exact E|split; [exact HC|split; [exact HQ|exact Hmem']]].
Qed.

Lemma sn_sem_seal_rule C mode E T s :
  WfCtx C ->
  HasType (project_ctx (Seal mode) C) T (univ s) -> SNSemTyping (project_ctx (Seal mode) C) T (univ s) ->
  HasType (project_ctx (Seal mode) C) E T -> SNSemTyping (project_ctx (Seal mode) C) E T ->
  SNSemTyping C (cell_seal mode |>> E) T.
Proof.
  intros Hw HT IHT HE IHE sv tv Hen.
  pose proof (open_env_project SNRedTyAt C sv tv mode Hw Hen) as Hen'.
  destruct (IHE _ _ Hen') as [e [t [V [rank [R [He [Ht [HV [HR Hmem]]]]]]]]].
  pose proof (open_law_seal_close _ _ _ _ _ _ _ _ Hen HE He) as Hseal.
  pose proof (open_law_seal_type_close _ _ _ _ _ _ _ _ Hen HT Ht) as Hty.
  exists (cell_seal mode |>> e),t,V,rank,R; split; [exact Hseal|split; [exact Hty|split; [exact HV|split; [exact HR|]]]].
  eapply osnc_seal; [exact (sn_redty_candidate _ _ _ HR)| |exact Hmem].
  eapply (open_law_typed SNRedTyAt); [exact Hen|eapply h_seal; eauto|exact Hseal].
Qed.

From VTape Require Import NativeSNIntroduction NativeStrictReductionRegression.

(** Every well-formed context with no free declarations has a semantic
    environment: term binders are interpreted by neutral free variables,
    not necessarily by closed inhabitants of their types. *)
Theorem native_sn_fundamental_mutual :
  (forall C, WfCtx C -> NoFree C -> exists sv tv, OpenSemEnv SNRedTyAt C sv tv) /\
  (forall C d q, Check C d q -> SNSemCheck C d q) /\
  (forall C M T, HasType C M T -> SNSemTyping C M T).
Proof.
  apply typing_ind.
  - intros sf tf _. exists [],[]; apply open_env_empty.
  - intros C d s rs rt Hw IH Hs Ht HC IHC HF.
    destruct d; destruct HF as [HF1 HF2];
      cbn [pad_ctx push_free pad_layer append_free stages terms free_decls] in *; discriminate.
  - intros C d s Hw IHW HC IHC Hnf.
    assert (Hnf' : NoFree C) by (destruct d; exact Hnf).
    destruct (IHW Hnf') as [sv [tv HE]].
    destruct (IHC _ _ HE) as [e [He HQ]].
    destruct d as [d|A].
    + cbn [close_domain] in He. inversion He; subst e.
      destruct HQ as [p [v [-> Hv]]].
      exists (v::sv),tv. eapply open_env_push_stage; [exact HE|exact HC|].
      exists v; auto.
    + cbn [close_domain] in He.
      destruct (close_locals sv tv A) as [a|] eqn:Ha; [|discriminate].
      inversion He; subst e. destruct HQ as [R HR].
      exists sv,(var (FVar d0)::tv).
      eapply open_env_push_term; [exact HE|exact HC|exact Ha|exact HR|apply osnc_free_var; exact (sn_redty_candidate _ _ _ HR)|reflexivity].
  - intros; eapply sn_sem_stage_check; eauto.
  - intros; eapply sn_sem_term_check; eauto.
  - intros; eapply sn_sem_head; eauto.
  - intros; eapply sn_sem_lam_rule; eauto.
  - intros; eapply sn_sem_pi_rule; eauto.
  - intros; eapply sn_sem_elim_rule; eauto.
  - intros; eapply sn_sem_seal_rule; eauto.
  - intros; eapply sn_sem_cumul_rule; eauto.
Qed.

Theorem native_sn_fundamental C M T : HasType C M T -> SNSemTyping C M T.
Proof. exact (proj2 (proj2 native_sn_fundamental_mutual) C M T). Qed.

Theorem native_strong_normalization_nofree C M T :
  NoFree C -> HasType C M T -> ContractSN M.
Proof.
  intros Hnf HT.
  pose proof (typing_context_wf _ _ _ HT) as HW.
  destruct (proj1 native_sn_fundamental_mutual _ HW Hnf) as [sv [tv HE]].
  destruct (native_sn_fundamental _ _ _ HT sv tv HE) as [m [t [V [rank [R [Hm [Ht [HV [HR Hmem]]]]]]]]].
  pose proof (sn_semantic_member _ _ _ _ HR Hmem) as Hsn.
  apply (sn_close_locals_reflect sv tv M m).
  - apply open_terms_local_images; exact (open_env_terms _ _ _ _ HE).
  - exact (proj1 (native_typing_raw_wf _ _ _ HT)).
  - exact Hm.
  - exact Hsn.
Qed.

Theorem native_closed_strong_normalization sf tf M T :
  HasType (emp_ctx sf tf) M T -> ContractSN M.
Proof. apply native_strong_normalization_nofree; split; reflexivity. Qed.

Theorem native_closed_strict_parallel_sn sf tf M T :
  HasType (emp_ctx sf tf) M T ->
  Acc (fun N M => StrictParallel M N) M.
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
