(** Convenience laws for open semantic strong normalization environments. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeFreeTermEnvironment NativeOpenClosure NativeStrongNormalization
  NativeSemanticEnvDef NativeClosureLawsProof NativeLocalInstantiation NativeInstantiationAlgebra
  NativeStageInstantiation NativeSemanticEnvironmentBase NativeTypingScope NativeTypingScopeTransfer NativeCanonicityScope NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma free_env_val I C sv tv : FreeTermEnv I C sv tv ->
  ValidStageVal C (fun _=>ord_zero) (local_values sv).
Proof. unfold FreeTermEnv; tauto. Qed.
Lemma free_env_terms I C sv tv : FreeTermEnv I C sv tv -> Forall OpenTerm tv.
Proof. unfold FreeTermEnv; tauto. Qed.
Lemma free_env_depth_eq I C sv tv : FreeTermEnv I C sv tv ->
  cdepth C = depth4 0 (length sv) (ft C) (length tv).
Proof. intros [Hs [Es [Et _]]]. unfold cdepth,fs; now rewrite Hs,Es,Et. Qed.

Lemma free_sem_close_stage_wf_univ I C sv tv s :
  FreeTermEnv I C sv tv -> StageWf C s ->
  close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s))).
Proof.
  intros [Hs [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Universe s Hs Es Hw).
Qed.
Lemma free_sem_close_stage_wf_atom I C sv tv s :
  FreeTermEnv I C sv tv -> StageWf C s ->
  close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s))).
Proof.
  intros [Hs [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Atom s Hs Es Hw).
Qed.

Lemma free_close_scope_total I C sv tv M :
  FreeTermEnv I C sv tv -> scoped Term (cdepth C) M=true ->
  exists m, close_locals sv tv M=Some m /\ OpenTerm m.
Proof.
  intros HE HM.
  assert (H : scoped Term (depth4 0 (length sv) 1 (length tv)) M=true).
  { eapply scoped_mono_native; [|exact HM]. intro a; rewrite (free_env_depth I C sv tv HE a); destruct a as [[]|[]]; simpl; try lia; apply flag_bound. }
  exact (open_close_at_scoped sv tv 0 0 M (free_env_terms I C sv tv HE) H).
Qed.
Lemma free_close_typed_total I C sv tv M T :
  FreeTermEnv I C sv tv -> HasType C M T ->
  exists m, close_locals sv tv M=Some m /\ OpenTerm m.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [HM _]].
  exact (free_close_scope_total I C sv tv M HE HM).
Qed.
Lemma free_close_type_total I C sv tv M T :
  FreeTermEnv I C sv tv -> HasType C M T ->
  exists t, close_locals sv tv T=Some t /\ OpenTerm t.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [_ HT]].
  exact (free_close_scope_total I C sv tv T HE HT).
Qed.

Lemma free_under_scope_total I C sv tv d M :
  FreeTermEnv I C sv tv -> scoped Term (cdepth (push_local d C)) M=true ->
  exists m, close_under d sv tv M=Some m /\
    scoped Term (depth4 0 (bump Stage (domain_axis d)) 1 (bump Term (domain_axis d))) m=true.
Proof.
  intros Henv HM.
  assert (H : scoped Term (depth4 0 ((bump Stage (domain_axis d)) + length sv) 1
                ((bump Term (domain_axis d)) + length tv)) M = true).
  { eapply scoped_mono_native; [|exact HM].
    intro a; rewrite <- depth_push_local.
    unfold run_action. rewrite (free_env_depth I C sv tv Henv a).
    destruct d as [[lim up ls]|A]; destruct a as [[]|[]]; simpl; try lia; pose proof (flag_bound (free_decls (terms C))); unfold ft in *; lia. }
  rewrite close_under_at.
  exact (open_close_at_scoped sv tv _ _ M (free_env_terms I C sv tv Henv) H).
Qed.
Lemma free_under_typed_scope I C sv tv d M T :
  FreeTermEnv I C sv tv -> HasType (push_local d C) M T ->
  exists m, close_under d sv tv M=Some m /\
    scoped Term (depth4 0 (bump Stage (domain_axis d)) 1 (bump Term (domain_axis d))) m=true.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [HM _]].
  exact (free_under_scope_total I C sv tv d M HE HM).
Qed.

Lemma free_env_stage_scope_full I C sv tv s :
  FreeTermEnv I C sv tv -> stage_scoped (cdepth C) s=true ->
  stage_scoped (depth4 0 (length sv) 0 (length tv)) s=true.
Proof.
  intros HE HM.
  rewrite (stage_scope_term_depth_irrel _ _ _ _ (length tv) 0).
  now apply (free_env_stage_scope I C sv tv s).
Qed.
