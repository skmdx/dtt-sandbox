(** * Scope monotonicity and reflexivity of the parallel relation. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition depth_le (x y : Depth) : Prop := forall a, x a <= y a.
Lemma action_mono f x y : depth_le x y -> depth_le (run_action f x) (run_action f y).
Proof. intros H a. unfold run_action. specialize (H a). destruct (keep f a); simpl; lia. Qed.
Lemma ref_scoped_mono a x y v : depth_le x y -> ref_scoped a x v = true -> ref_scoped a y v = true.
Proof. destruct v; cbn [ref_scoped].
- rewrite !Nat.leb_le. intros H E. specialize (H (Free a)); lia.
- rewrite !Nat.ltb_lt. intros H E. specialize (H (Local a)); lia.
Qed.
Lemma stage_scoped_mono x y s : depth_le x y -> stage_scoped x s = true -> stage_scoped y s = true.
Proof. destruct s as [[k|v] off]; cbn [stage_scoped base]; intros H E; [reflexivity|eapply ref_scoped_mono; eauto]. Qed.
Lemma coord_scoped_mono a x y h : depth_le x y -> coord_scoped a x h = true -> coord_scoped a y h = true.
Proof. destruct a,h; try destruct u; cbn [coord_scoped]; intros H E; try discriminate; eauto using stage_scoped_mono,ref_scoped_mono. Qed.
Lemma scoped_mono_native t : forall a x y, depth_le x y -> scoped a x t = true -> scoped a y t = true.
Proof. induction t as [hd|c m Hargs IHm] using tape_ind; intros a x y Hxy H.
- simpl in *. eapply coord_scoped_mono; eauto.
- destruct a; [destruct m; discriminate|]. rewrite scoped_prepend in H |- *.
  apply andb_true_iff in H as [H Hm]. apply andb_true_iff in H as [Ha Hxs].
  apply andb_true_iff; split.
  + apply andb_true_iff; split; [exact Ha|]. apply forallb_forall; intros u Hu.
    eapply Forall_forall in Hargs; [|exact Hu]. apply Hargs with (x := x); auto.
    eapply forallb_forall; eauto.
  + apply IHm with (x := run_action (shape_action (shape c)) x).
    * apply action_mono; exact Hxy.
    * exact Hm.
Qed.
Definition free_small (x : Depth) : Prop := forall a, x (Free a) <= 1.
Lemma free_small_action sh x : free_small x -> free_small (run_action (shape_action sh) x).
Proof. intros H a. specialize (H a). destruct sh as [m|b r|b],a; unfold run_action,shape_action; simpl.
- destruct m as [[s t]|]; simpl; lia.
- destruct m as [[s t]|]; simpl; [destruct t|]; simpl; lia.
- simpl; lia.
- simpl; lia.
- simpl; lia.
- simpl; lia.
Qed.
Lemma scoped_to_raw t x : free_small x -> scoped Term x t = true -> raw_wf t.
Proof. intros H E. exists (x (Local Stage)), (x (Local Term)). eapply scoped_mono_native; [ |exact E]. intros [[]|[]]; cbn [depth4]; auto using H. Qed.
Lemma forall2_self {A} (R : A -> A -> Prop) xs : Forall (fun x => R x x) xs -> Forall2 R xs xs.
Proof. induction 1; constructor; auto. Qed.
Lemma scoped_reflexive_native t : forall a x, free_small x -> scoped a x t = true -> Step t t.
Proof. induction t as [hd|c m Hargs IHm] using tape_ind; intros a x Hfree H.
- apply step_leaf.
- destruct a; [destruct m; discriminate|]. rewrite scoped_prepend in H.
  apply andb_true_iff in H as [H Hm]. apply andb_true_iff in H as [Ha Hxs].
  destruct c as [sh xs]; cbn in *.
  eapply (step_cell sh xs xs m m (mkCell sh xs |>> m)); [exact Ha| | | |left; reflexivity].
  + split.
    * eapply scoped_to_raw; [apply free_small_action; exact Hfree|exact Hm].
    * split.
      -- apply Forall_forall. intros u Hu. exists (x (Local Stage)), (x (Local Term)).
         eapply scoped_mono_native; [|eapply forallb_forall; eauto]. intros [[]|[]]; cbn [depth4]; auto using Hfree.
      -- intros Hseal. destruct sh as [mode|b r|b]; try discriminate. exists (x (Local Stage)).
         eapply scoped_mono_native; [|exact Hm]. intros [[]|[]]; unfold run_action,shape_action,depth4; simpl in *.
         all: specialize (Hfree Stage) as HS; specialize (Hfree Term) as HT; destruct mode as [[s t]|]; try destruct s,t; simpl; lia.
  + apply forall2_self. apply Forall_forall; intros u Hu. eapply Forall_forall in Hargs; [|exact Hu]. apply Hargs with (a:=argument_sort sh) (x:=x); auto. eapply forallb_forall; eauto.
  + apply IHm with (a:=Term) (x:=run_action (shape_action sh) x); auto using free_small_action.
Qed.
Lemma raw_wf_reflexive_native t : raw_wf t -> Step t t.
Proof. intros [m [n H]]. apply (scoped_reflexive_native t Term (depth4 1 m 1 n)); [intros []; apply Nat.le_refl|exact H]. Qed.

(** Head-shape invariants for parallel reduction and cumulativity. *)
From Stdlib Require Import List Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition pi_axis (M : tm) : option Axis :=
  match M with
  | Node (c :: _) _ =>
      match shape c with Positive b Pi => Some (binder_axis b) | _ => None end
  | _ => None
  end.
Lemma pi_axis_prepend c M :
  pi_axis (c |>> M) =
  match shape c with Positive b Pi => Some (binder_axis b) | _ => None end.
Proof. destruct M; reflexivity. Qed.

Lemma pi_axis_domain d B :
  pi_axis (domain_cell Pi d |>> B) = Some (domain_axis d).
Proof. rewrite pi_axis_prepend. destruct d; reflexivity. Qed.

Lemma step_pi_axis M N a :
  Step M N -> pi_axis M = Some a -> pi_axis N = Some a.
Proof.
  intros H; destruct H as [hd | sh xs ys M M' out Ha Hs Hxs Hm Hr].
  - discriminate.
  - rewrite pi_axis_prepend. simpl.
    destruct sh as [mode | b r | axis]; try discriminate.
    destruct r; try discriminate. intros E.
    destruct Hr as [-> | [[H _] | H]].
    + rewrite pi_axis_prepend. exact E.
    + discriminate.
    + destruct H as [a' [p [p' [b' [H _]]]]]. discriminate.
Qed.

Lemma steps_pi_axis M N a :
  Steps M N -> pi_axis M = Some a -> pi_axis N = Some a.
Proof. induction 1; eauto using step_pi_axis. Qed.

Lemma step_universe s M : Step (univ s) M -> M = univ s.
Proof.
  intros H. remember (univ s) as U eqn:E.
  destruct H.
  - reflexivity.
  - destruct m; discriminate.
Qed.

Lemma steps_universe s M : Steps (univ s) M -> M = univ s.
Proof.
  intros H. remember (univ s) as U eqn:E.
  induction H; [reflexivity|].
  subst t. apply step_universe in H. subst u. now apply IHSteps.
Qed.

Lemma conv_pi_univ M s a :
  pi_axis M = Some a -> ~ Conv M (univ s).
Proof.
  intros HP [_ [_ [w [_ [HM HU]]]]].
  apply steps_universe in HU. subst w.
  pose proof (steps_pi_axis _ _ _ HM HP). discriminate.
Qed.

Lemma conv_pi_axes M N a b :
  pi_axis M = Some a -> pi_axis N = Some b -> Conv M N -> a = b.
Proof.
  intros HA HB [_ [_ [w [_ [HM HN]]]]].
  pose proof (steps_pi_axis _ _ _ HM HA).
  pose proof (steps_pi_axis _ _ _ HN HB). congruence.
Qed.

Definition reduces_pi (M : tm) (a : Axis) : Prop :=
  exists N, Steps M N /\ pi_axis N = Some a.

Lemma steps_append M N P : Steps M N -> Steps N P -> Steps M P.
Proof. induction 1; eauto using steps_next. Qed.

Definition reduces_universe (M : tm) : Prop :=
  exists s, Steps M (univ s).

Lemma scoped_structural t :
  forall a x, scoped a x t = true -> structuralb t = true.
Proof.
  induction t as [hd|c m Hall IH] using tape_ind; intros a x Hs.
  - reflexivity.
  - destruct a.
    + destruct m; discriminate.
    + rewrite scoped_prepend, !andb_true_iff in Hs.
      destruct Hs as [[Ha Hargs] Hm].
      rewrite structuralb_prepend, !andb_true_iff.
      repeat split; auto.
      rewrite forallb_forall in Hargs |- *.
      intros u Hu. rewrite Forall_forall in Hall.
      eapply Hall; eauto.
      all: try solve [eapply IH; eauto].
Qed.

Lemma raw_wf_structural t : raw_wf t -> structuralb t = true.
Proof. intros [m [n H]]. eapply scoped_structural; eauto. Qed.

Section CumulativeShapes.
  (** The existing native confluence theorem is sufficient; it is
      parameterized here so this file imports only the native kernel. *)
  Hypothesis confluent_raw : forall t u v, raw_wf t -> Steps t u -> Steps t v ->
    exists w, Steps u w /\ Steps v w.

  Lemma conv_preserves_reduces_pi M N a :
    Conv M N -> reduces_pi M a -> reduces_pi N a.
  Proof.
    intros [HM [_ [w [_ [HMW HNW]]]]] [p [Hp Hpa]].
    destruct (confluent_raw _ _ _ HM HMW Hp) as [q [Hw Hq]].
    exists q; split; [eapply steps_append; eauto|].
    eauto using steps_pi_axis.
  Qed.

  Lemma no_conv_pi_universe M a s :
    reduces_pi M a -> ~ Conv M (univ s).
  Proof.
    intros HP HC.
    destruct (conv_preserves_reduces_pi _ _ _ HC HP) as [p [Hp Ha]].
    apply steps_universe in Hp; subst p; discriminate.
  Qed.

  Lemma cumul_preserves_reduces_pi C M N a :
    Cumul C M N -> reduces_pi M a -> reduces_pi N a.
  Proof.
    intros [HC | [s [t [HC [_ _]]]]] HP.
    - eauto using conv_preserves_reduces_pi.
    - exfalso. exact (no_conv_pi_universe M a s HP HC).
  Qed.

  Lemma cumul_pi_axes C M N a b :
    pi_axis M = Some a -> pi_axis N = Some b -> Cumul C M N -> a = b.
  Proof.
    intros HM HN HC.
    destruct (cumul_preserves_reduces_pi C M N a HC) as [p [Hp Ha]].
    { exists M; split; [constructor|exact HM]. }
    pose proof (steps_pi_axis _ _ _ Hp HN). congruence.
  Qed.

  Lemma conv_preserves_reduces_universe M N :
    Conv M N -> reduces_universe M -> reduces_universe N.
  Proof.
    intros [HM [_ [w [_ [HMW HNW]]]]] [s Hs].
    destruct (confluent_raw _ _ _ HM HMW Hs) as [q [Hw Hq]].
    apply steps_universe in Hq; subst q.
    exists s. eauto using steps_append.
  Qed.

  Lemma cumul_preserves_reduces_universe C M N :
    Cumul C M N -> reduces_universe M -> reduces_universe N.
  Proof.
    intros [HC | [s [t [_ [_ HC]]]]] HM.
    - eauto using conv_preserves_reduces_universe.
    - eapply conv_preserves_reduces_universe; [exact HC|].
      exists t; constructor.
  Qed.

  Lemma reduces_pi_universe_disjoint M a :
    raw_wf M -> reduces_pi M a -> reduces_universe M -> False.
  Proof.
    intros HM [p [Hp Ha]] [s Hs].
    destruct (confluent_raw _ _ _ HM Hp Hs) as [q [Hpq Hsq]].
    apply steps_universe in Hsq; subst q.
    pose proof (steps_pi_axis _ _ _ Hpq Ha). discriminate.
  Qed.

  Lemma reduces_pi_axis_unique M a b :
    raw_wf M -> reduces_pi M a -> reduces_pi M b -> a = b.
  Proof.
    intros HM [p [Hp Ha]] [q [Hq Hb]].
    destruct (confluent_raw _ _ _ HM Hp Hq) as [r [Hpr Hqr]].
    pose proof (steps_pi_axis _ _ _ Hpr Ha).
    pose proof (steps_pi_axis _ _ _ Hqr Hb). congruence.
  Qed.

End CumulativeShapes.

Lemma cumul_raw_wf C M N : Cumul C M N -> raw_wf M /\ raw_wf N.
Proof.
  intros [[HM [HN _]] | [s [t [[HM _] [_ [_ [HN _]]]]]]]; auto.
Qed.

Lemma syntactic_pi_reduces_pi d B :
  reduces_pi (domain_cell Pi d |>> B) (domain_axis d).
Proof. eexists; split; [constructor|apply pi_axis_domain]. Qed.

Lemma syntactic_universe_reduces_universe s : reduces_universe (univ s).
Proof. exists s; constructor. Qed.
