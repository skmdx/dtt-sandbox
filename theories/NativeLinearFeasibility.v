(** Finite-state and binary residual foundations for linear integer
    parameter feasibility. *)
From Stdlib Require Import List Arith ZArith Bool Lia.
From VTape Require Import NativeSymbolicDifferenceLogic.
Import ListNotations.
Open Scope Z_scope.

Fixpoint homogeneous_eval (E:nat->Z) o :=
  match o with LOConst _=>0 | LOMeta i=>E i
  | LOAdd u v=>homogeneous_eval E u+homogeneous_eval E v
  | LONeg u=> -homogeneous_eval E u end.
Definition offset_constant o := offset_eval (fun _=>0) o.
Lemma offset_affine_decomposition E o :
  offset_eval E o=homogeneous_eval E o+offset_constant o.
Proof. unfold offset_constant. induction o; simpl in *; lia. Qed.
Lemma homogeneous_add_scale X D o :
  homogeneous_eval (fun i=>2*X i+D i) o=2*homogeneous_eval X o+homogeneous_eval D o.
Proof. induction o; cbn [homogeneous_eval] in *; lia. Qed.
Fixpoint digit_bound o : Z :=
  match o with LOConst _=>0|LOMeta _=>1|LOAdd u v=>digit_bound u+digit_bound v|LONeg u=>digit_bound u end.
Lemma homogeneous_digit_bounded D o :
  (forall i,0<=D i<=1) ->
  -digit_bound o<=homogeneous_eval D o<=digit_bound o.
Proof. intro HD; induction o; simpl; try lia; specialize (HD x); lia. Qed.
Definition residual_step o z D := (z-homogeneous_eval D o)/2.
Lemma residual_step_correct o z X D :
  homogeneous_eval (fun i=>2*X i+D i) o<=z <->
  homogeneous_eval X o<=residual_step o z D.
Proof.
  rewrite homogeneous_add_scale. unfold residual_step.
  pose proof (Z.div_mod (z-homogeneous_eval D o) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (z-homogeneous_eval D o) 2 ltac:(lia)).
  lia.
Qed.
Lemma residual_step_bounded o z D K :
  0<=K -> digit_bound o<=K -> -K<=z<=K -> (forall i,0<=D i<=1) ->
  -K<=residual_step o z D<=K.
Proof.
  intros HK Hb Hz HD. pose proof (homogeneous_digit_bounded D o HD) as H.
  unfold residual_step.
  pose proof (Z.div_mod (z-homogeneous_eval D o) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (z-homogeneous_eval D o) 2 ltac:(lia)).
  lia.
Qed.

Close Scope Z_scope.
Section FiniteReachability.
  Context {State:Type}.
  Variable accept:State->bool.
  Variable next:State->list State.
  Variable states:list State.
  Hypothesis next_closed : forall s t, In s states -> In t (next s) -> In t states.
  Inductive Reach : State -> Prop :=
  | accept_now s : accept s=true -> Reach s
  | accept_later s t : In t (next s) -> Reach t -> Reach s.

  Fixpoint reachb n s :=
    match n with 0=>accept s | S k=>accept s || existsb (reachb k) (next s) end.

  Lemma reachb_sound n s : reachb n s=true -> Reach s.
  Proof.
    revert s; induction n; intros s H; simpl in H; [constructor;exact H|].
    apply orb_true_iff in H as [H|H]; [constructor;exact H|].
    apply existsb_exists in H as [t [Ht Hb]]; eauto using accept_later.
  Qed.
  Lemma reachb_monotone n m s : n<=m -> reachb n s=true -> reachb m s=true.
  Proof.
    revert m s; induction n; intros m s Hle Hb.
    - destruct m; simpl in *; auto. now rewrite Hb.
    - destruct m; [lia|]. simpl in Hb |- *.
      apply orb_true_iff in Hb as [H|H]; [now rewrite H|].
      apply existsb_exists in H as [t [Ht Htb]].
      apply orb_true_iff; right; apply existsb_exists; exists t; split; auto.
      apply IHn with (m:=m); [lia|exact Htb].
  Qed.

  Lemma filter_length_monotone {A} (l:list A) (f g:A->bool) :
    (forall x,In x l -> f x=true -> g x=true) ->
    length (filter f l)<=length (filter g l).
  Proof.
    induction l as [|x l IH]; intro H; simpl; [lia|].
    assert (Htail : length (filter f l)<=length (filter g l)) by (apply IH; intros y Hy Fy; exact (H y (or_intror Hy) Fy)).
    destruct (f x) eqn:E,(g x) eqn:F; simpl; try lia.
    specialize (H x (or_introl eq_refl) E); congruence.
  Qed.
  Lemma filter_equal_count_pointwise {A} (l:list A) (f g:A->bool) :
    (forall x,In x l -> f x=true -> g x=true) ->
    length (filter f l)=length (filter g l) ->
    forall x, In x l -> f x=g x.
  Proof.
    induction l as [|x l IH]; intros H E y Hin; [contradiction|].
    assert (Htail : forall z,In z l -> f z=true -> g z=true) by (intros z Hz Fz; exact (H z (or_intror Hz) Fz)).
    pose proof (filter_length_monotone l f g Htail) as Hlen.
    simpl in E; destruct (f x) eqn:F,(g x) eqn:G; simpl in E; try lia.
    - destruct Hin as [<-|Hin]; [congruence|eapply IH;eauto].
    - specialize (H x (or_introl eq_refl) F); congruence.
    - destruct Hin as [<-|Hin]; [congruence|eapply IH;eauto].
  Qed.

  Lemma monotone_from_succ f :
    (forall n, f n<=f (S n)) -> forall n m,n<=m -> f n<=f m.
  Proof. intros H n m Hle; induction Hle; auto; eapply Nat.le_trans; eauto. Qed.
  Lemma bounded_monotone_plateau (f:nat->nat) N :
    (forall n,f n<=N) -> (forall n,f n<=f(S n)) ->
    exists n,n<=N /\ f n=f(S n).
  Proof.
    revert f; induction N as [|N IH]; intros f Hbound Hmono.
    - exists 0; split; [lia|pose proof (Hbound 0); pose proof (Hbound 1); lia].
    - destruct (Nat.eq_dec (f 0) (f 1)) as [E|E]; [exists 0; auto with arith|].
      assert (Hpos : forall n, 1<=f(S n)).
      { intro n. pose proof (monotone_from_succ f Hmono 1 (S n) ltac:(lia)).
        pose proof (Hmono 0); lia. }
      destruct (IH (fun n=>f(S n)-1)) as [n [Hn Heq]].
      + intros n; specialize (Hbound (S n)); lia.
      + intro n; specialize (Hmono (S n)); lia.
      + simpl in Heq. exists (S n); split; [lia|].
        pose proof (Hpos n); pose proof (Hpos (S n)); lia.
  Qed.
  Definition count_reached n := length (filter (reachb n) states).
  Lemma count_reached_bound n : count_reached n<=length states.
  Proof. unfold count_reached. clear next_closed; induction states; simpl; [lia|destruct (reachb n a); simpl; lia]. Qed.
  Lemma count_reached_mono n : count_reached n<=count_reached(S n).
  Proof. apply filter_length_monotone; intros x Hx H; exact (reachb_monotone n (S n) x (Nat.le_succ_diag_r n) H). Qed.
  Lemma reachb_plateau_complete n :
    (forall s,In s states -> reachb n s=reachb(S n)s) ->
    forall s, Reach s -> In s states -> reachb n s=true.
  Proof.
    intro Hfix; induction 1; intro Hs.
    - rewrite (Hfix s Hs); simpl; now rewrite H.
    - rewrite (Hfix s Hs); simpl; apply orb_true_iff; right; apply existsb_exists.
      exists t; split; [exact H|]. apply IHReach; eauto.
  Qed.
  Theorem finite_reachability_correct s : In s states ->
    reachb (length states) s=true <-> Reach s.
  Proof.
    intro Hs; split; [apply reachb_sound|].
    intro HR. destruct (bounded_monotone_plateau count_reached (length states) count_reached_bound count_reached_mono)
      as [n [Hn E]].
    eapply reachb_monotone; [exact Hn|].
    apply reachb_plateau_complete; [|exact HR|exact Hs].
    eapply filter_equal_count_pointwise; [|exact E].
    intros x Hx H; exact (reachb_monotone n (S n) x (Nat.le_succ_diag_r n) H).
  Qed.
  Definition finite_reachability_dec s (Hs:In s states) : {Reach s}+{~Reach s}.
  Proof.
    destruct (reachb (length states) s) eqn:E.
    - left. apply (proj1 (finite_reachability_correct s Hs)); exact E.
    - right. intro H; apply (proj2 (finite_reachability_correct s Hs)) in H; congruence.
  Defined.
End FiniteReachability.
