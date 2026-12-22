(** Semantic typing uses a reducible representative of the instantiated
    type. This avoids assuming subject reduction or type regularity. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeSNInterpretation NativeSNRules
  NativeOpenEnvironment NativeOpenEnvironmentHelpers NativeSemanticEnvDef
  NativeTypingScope NativeTypingScopeTransfer NativeCoherence NativeLocalInstantiation NativeReducibility.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition SNSemTyping C M T :=
  forall sv tv, OpenSemEnv SNRedTyAt C sv tv ->
  exists m t V rank R, close_locals sv tv M = Some m /\ close_locals sv tv T = Some t /\
    Conv t V /\ SNRedTyAt rank V R /\ R m.
Definition SNSemQuery sv tv e q :=
  match q with
  | inl s => match e with
    | TermDomain A => exists R, SNRedTyAt (sem_stage sv s) A R
    | StageDomain d => exists p, stage_argument d p
    end
  | inr P => exists p, close_locals sv tv P = Some p /\ StrongSemanticArg e p
  end.
Definition SNSemCheck C d q :=
  forall sv tv, OpenSemEnv SNRedTyAt C sv tv ->
    exists e, close_domain sv tv d = Some e /\ SNSemQuery sv tv e q.

Lemma sn_sem_univ_elim C M s :
  HasType C M (univ s) -> SNSemTyping C M (univ s) ->
  forall sv tv, OpenSemEnv SNRedTyAt C sv tv ->
  exists m R, close_locals sv tv M = Some m /\ SNRedTyAt (sem_stage sv s) m R.
Proof.
  intros HT Hsem sv tv Henv.
  pose proof (native_typing_scope _ _ _ HT) as [_ [_ Hs]].
  rewrite (open_env_depth_eq _ _ _ _ Henv) in Hs.
  change (stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true) in Hs.
  destruct (Hsem _ _ Henv) as [m [t [V [r [P [Hm [Ht [HC [HP Hmem]]]]]]]]].
  pose proof (open_law_univ sv tv s (open_env_terms _ _ _ _ Henv) Hs) as E.
  rewrite E in Ht; inversion Ht; subst t.
  destruct (strong_universe_member r V P (sem_stage sv s) m HP (native_conv_sym _ _ HC) Hmem) as [Q HQ].
  exists m,Q; auto.
Qed.
