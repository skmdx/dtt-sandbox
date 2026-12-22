(** Semantic typing uses a reducible representative of the instantiated
    type. This avoids assuming subject reduction or type regularity. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSNInterpretation NativeSNRules
  NativeFreeTermEnvironment NativeFreeTermEnvironmentHelpers NativeSemanticEnvDef
  NativeTypingScope NativeTypingScopeTransfer NativeCoherence NativeLocalInstantiation NativeReducibility.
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
