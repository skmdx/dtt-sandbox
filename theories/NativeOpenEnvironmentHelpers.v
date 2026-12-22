(** Convenience laws for open semantic strong normalization environments. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeOpenEnvironment NativeOpenClosure NativeStrongNormalization
  NativeSemanticEnvDef NativeClosureLawsProof NativeLocalInstantiation NativeInstantiationAlgebra
  NativeStageInstantiation NativeTypingScope NativeTypingScopeTransfer NativeCanonicityScope NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Lemma open_env_val I C sv tv : OpenSemEnv I C sv tv ->
  ValidStageVal C (fun _=>ord_zero) (local_values sv).
Proof. unfold OpenSemEnv; tauto. Qed.
Lemma open_env_terms I C sv tv : OpenSemEnv I C sv tv -> Forall OpenTerm tv.
Proof. unfold OpenSemEnv; tauto. Qed.
Lemma open_env_depth_eq I C sv tv : OpenSemEnv I C sv tv ->
  cdepth C = depth4 0 (length sv) 0 (length tv).
Proof. intros [[Hs Ht] [Es [Et _]]]. unfold cdepth,fs,ft,flag; now rewrite Hs,Ht,Es,Et. Qed.

Lemma open_sem_close_stage_wf_univ I C sv tv s :
  OpenSemEnv I C sv tv -> StageWf C s ->
  close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s))).
Proof.
  intros [[Hs Ht] [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Universe s Hs Es Hw).
Qed.
Lemma open_sem_close_stage_wf_atom I C sv tv s :
  OpenSemEnv I C sv tv -> StageWf C s ->
  close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s))).
Proof.
  intros [[Hs Ht] [Es _]] Hw.
  exact (close_locals_stage_wf C sv tv Atom s Hs Es Hw).
Qed.

Lemma open_close_scope_total I C sv tv M :
  OpenSemEnv I C sv tv -> scoped Term (cdepth C) M=true ->
  exists m, close_locals sv tv M=Some m /\ OpenTerm m.
Proof.
  intros HE HM.
  assert (H : scoped Term (depth4 0 (length sv) 1 (length tv)) M=true).
  { eapply scoped_mono_native; [|exact HM]. intro a; rewrite (open_env_depth I C sv tv HE a); destruct a as [[]|[]]; simpl; lia. }
  exact (open_close_at_scoped sv tv 0 0 M (open_env_terms I C sv tv HE) H).
Qed.
Lemma open_close_typed_total I C sv tv M T :
  OpenSemEnv I C sv tv -> HasType C M T ->
  exists m, close_locals sv tv M=Some m /\ OpenTerm m.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [HM _]].
  exact (open_close_scope_total I C sv tv M HE HM).
Qed.
Lemma open_close_type_total I C sv tv M T :
  OpenSemEnv I C sv tv -> HasType C M T ->
  exists t, close_locals sv tv T=Some t /\ OpenTerm t.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [_ HT]].
  exact (open_close_scope_total I C sv tv T HE HT).
Qed.

Lemma open_under_scope_total I C sv tv d M :
  OpenSemEnv I C sv tv -> scoped Term (cdepth (push_local d C)) M=true ->
  exists m, close_under d sv tv M=Some m /\
    scoped Term (depth4 0 (bump Stage (domain_axis d)) 1 (bump Term (domain_axis d))) m=true.
Proof.
  intros Henv HM.
  assert (H : scoped Term (depth4 0 ((bump Stage (domain_axis d)) + length sv) 1
                ((bump Term (domain_axis d)) + length tv)) M = true).
  { eapply scoped_mono_native; [|exact HM].
    intro a; rewrite <- depth_push_local.
    unfold run_action. rewrite (open_env_depth I C sv tv Henv a).
    destruct d as [[lim up ls]|A]; destruct a as [[]|[]]; simpl; lia. }
  rewrite close_under_at.
  exact (open_close_at_scoped sv tv _ _ M (open_env_terms I C sv tv Henv) H).
Qed.
Lemma open_under_typed_scope I C sv tv d M T :
  OpenSemEnv I C sv tv -> HasType (push_local d C) M T ->
  exists m, close_under d sv tv M=Some m /\
    scoped Term (depth4 0 (bump Stage (domain_axis d)) 1 (bump Term (domain_axis d))) m=true.
Proof.
  intros HE H. apply native_typing_scope in H as [_ [HM _]].
  exact (open_under_scope_total I C sv tv d M HE HM).
Qed.
