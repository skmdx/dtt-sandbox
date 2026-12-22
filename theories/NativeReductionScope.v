(** Direct scope preservation of native parallel reduction. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeScopeOperations.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Lemma seal_action_depth_le mode x :
 depth_le (run_action (shape_action (Seal mode)) x) x.
Proof.
 intros [[]|[]]; destruct mode as [[s t]|]; try destruct s,t;
 unfold run_action,shape_action; simpl; lia.
Qed.
Lemma binder_action_add_depth b r x :
 depth_le (run_action (shape_action (Positive b r)) x) (add_depth (binder_axis b) 1 x).
Proof.
 intros [[]|[]]; destruct b; unfold run_action,shape_action,add_depth; simpl; lia.
Qed.
Lemma negative_action_depth_eq a x :
 forall b, run_action (shape_action (Negative a)) x b=x b.
Proof. intros b; apply negative_scope_identity. Qed.
Lemma scoped_peel_native a m : forall b x,
 scoped Term x m=true -> peel a m=Some b ->
 scoped Term (add_depth a 1 x) b=true.
Proof.
 induction m as [h|c m Hargs IH] using tape_ind; intros b x Hs Hp; [discriminate|].
 rewrite scoped_prepend in Hs; apply andb_true_iff in Hs as [_ HM].
 rewrite peel_prepend in Hp. destruct (shape c) as [mode|bin r|ax] eqn:E; try discriminate.
 - specialize (IH b _ HM Hp).
   eapply scoped_mono_native; [|exact IH].
   intro i. unfold add_depth. pose proof (seal_action_depth_le mode x i) as Hle.
   destruct (scope_axis_eqb i (Local a)); lia.
 - destruct r; try discriminate.
   destruct (axis_eqb a (binder_axis bin)) eqn:Ea; try discriminate.
   inversion Hp; subst b.
   assert (Eaxis : a=binder_axis bin) by (destruct a,bin; try discriminate; reflexivity).
   subst a. eapply scoped_mono_native; [|exact HM].
   apply binder_action_add_depth.
Qed.

Lemma sub_scope_zero a p x :
 scoped a x p=true -> SubScopeSpec a p (0,0) x.
Proof.
 intros HP; destruct a.
 - cbn [SubScopeSpec fst]. exists (x (Local Stage)); split; [lia|].
   apply (scoped_stage_term_depth_irrel p (x (Free Stage)) (x (Local Stage)) (x (Free Term)) (x (Local Term))).
   eapply scoped_mono_native; [|exact HP]. intros [[]|[]]; reflexivity || lia.
 - cbn [SubScopeSpec fst snd]. exists (x (Local Stage)),(x (Local Term)); repeat split; try lia.
   eapply scoped_mono_native; [|exact HP]. intros [[]|[]]; reflexivity || lia.
Qed.
Lemma native_sub_scope_zero a p b out x :
 scoped a x p=true -> scoped Term (add_depth a 1 x) b=true ->
 sub a p 0 b=Some out -> scoped Term x out=true.
Proof.
 intros HP HB Hsub.
 destruct (native_scope_sub_at b a p (0,0) Term x (sub_scope_zero _ _ _ HP) HB) as [u [Hu Hs]].
 destruct a; [change (sub Stage p 0 b=Some u) in Hu|change (sub Term p 0 b=Some u) in Hu]; rewrite Hsub in Hu; inversion Hu; subst; exact Hs.
Qed.
Lemma scoped_args_step_preserve xs ys :
 Forall2 (fun u v => forall a x, scoped a x u=true -> scoped a x v=true) xs ys ->
 forall a x, forallb (scoped a x) xs=true -> forallb (scoped a x) ys=true.
Proof.
 intros H; induction H; intros a d E; simpl in *; [reflexivity|].
 apply andb_true_iff in E as [Ex Erest]. rewrite (H _ _ Ex),(IHForall2 _ _ Erest); reflexivity.
Qed.
Lemma scoped_step_length xs ys : Forall2 Step xs ys -> length xs=length ys.
Proof. induction 1; simpl; congruence. Qed.

Theorem native_step_scope_direct M N : Step M N ->
 forall a x, scoped a x M=true -> scoped a x N=true.
Proof.
 induction 1 as [hd|sh xs ys M N out Ha Hside Hargs IHargs HM IHM Hr] using Step_ind_full;
 intros a x Hs; [exact Hs|].
 destruct a; [destruct M; discriminate|].
 rewrite scoped_prepend in Hs. apply andb_true_iff in Hs as [H Hm].
 apply andb_true_iff in H as [_ Hxs].
 pose proof (scoped_args_step_preserve _ _ IHargs _ _ Hxs) as Hys.
 pose proof (IHM _ _ Hm) as HN.
 destruct Hr as [->|[[Hseal ->]|[a [p [p' [b [Esh [Exs [Eys [Hpeel0 [Hpeel Hsub]]]]]]]]]]].
 - rewrite scoped_prepend. cbn [shape args] in *.
   rewrite <- (scoped_step_length _ _ Hargs),Ha,Hys,HN; reflexivity.
 - destruct sh as [mode|bin r|ax]; try discriminate.
   eapply scoped_mono_native; [apply seal_action_depth_le|exact HN].
 - subst sh xs ys. cbn [shape args forallb argument_sort] in Hys,HN.
   assert (Hp : scoped a x p'=true).
   { destruct a; simpl in Hys; now rewrite andb_true_r in Hys. }
   assert (HN' : scoped Term x N=true).
   { eapply scoped_mono_native; [|exact HN]. intro i; rewrite negative_action_depth_eq; lia. }
   assert (Hb : scoped Term (add_depth a 1 x) b=true) by (eapply scoped_peel_native; eauto).
   exact (native_sub_scope_zero a p' b out x Hp Hb Hsub).
Qed.
