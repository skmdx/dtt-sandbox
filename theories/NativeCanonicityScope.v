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
