(** * Native scope preservation for lifts and substitutions. This module
    works directly on algebraic cells, without the numerical encoding. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Definition add_depth a k (x : Depth) : Depth :=
 fun b => if scope_axis_eqb b (Local a) then x b + k else x b.
Lemma add_depth_mono a k x : depth_le x (add_depth a k x).
Proof. intros b; unfold add_depth; destruct (scope_axis_eqb b (Local a)); lia. Qed.
Lemma add_depth_action a k sh x :
 keep (shape_action sh) (Local a)=true ->
 depth_le (add_depth a k (run_action (shape_action sh) x))
          (run_action (shape_action sh) (add_depth a k x)).
Proof.
 intros H b. unfold add_depth. destruct b as [[]|[]],a; cbn [scope_axis_eqb axis_eqb];
 try (rewrite ?run_action; lia);
 unfold run_action; rewrite ?H; simpl; lia.
Qed.
Lemma ref_lift_scoped_native a k z x v :
 ref_scoped a x v=true ->
 ref_scoped a (add_depth a k x) (lift_ref k z v)=true.
Proof.
 destruct v as [f|i],a; cbn [ref_scoped lift_ref add_depth scope_axis_eqb axis_eqb]; try tauto.
 all: destruct (z <=? i); cbn [ref_scoped add_depth scope_axis_eqb axis_eqb];
      intros H; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma ref_scope_other a b k x v :
 a<>b -> ref_scoped b x v=true -> ref_scoped b (add_depth a k x) v=true.
Proof.
 destruct v; unfold add_depth,ref_scoped; destruct a,b; cbn [scope_axis_eqb axis_eqb];
 intros H E; try contradiction; exact E.
Qed.
Lemma lift_stage_scope_native k z x s :
 stage_scoped x s=true -> stage_scoped (add_depth Stage k x) (lift_stage k z s)=true.
Proof. destruct s as [[n|v] off]; cbn [stage_scoped base lift_stage]; auto using ref_lift_scoped_native. Qed.
Lemma lift_stage_scope_other k x s :
 stage_scoped x s=true -> stage_scoped (add_depth Term k x) s=true.
Proof. destruct s as [[n|v] off]; cbn [stage_scoped base]; intros H; [reflexivity|eapply ref_scope_other; [discriminate|exact H]]. Qed.
Lemma lift_coord_scope_native a b k z x h :
 coord_scoped b x h=true ->
 coord_scoped b (add_depth a k x) (lift_coord a k z h)=true.
Proof.
 destruct a,b,h; try destruct u; cbn [coord_scoped lift_coord]; intros H; try discriminate;
 eauto using lift_stage_scope_native,lift_stage_scope_other,ref_lift_scoped_native.
Qed.

Lemma native_scope_lift t :
 forall a b k z x, scoped b x t=true ->
 scoped b (add_depth a k x) (lift a k z t)=true.
Proof.
 induction t as [hd|c m Hargs IH] using tape_ind; intros a b k z x H.
 - change (coord_scoped b (add_depth a k x) (lift_coord a k z hd)=true). apply lift_coord_scope_native; exact H.
 - destruct b; [destruct m; discriminate|].
   rewrite scoped_prepend in H.
   apply andb_true_iff in H as [H Hm]; apply andb_true_iff in H as [Ha Hxs].
   rewrite lift_prepend_native,scoped_prepend. cbn [with_args shape args].
   rewrite map_length,Ha. cbn [andb]. apply andb_true_iff; split.
   + apply forallb_forall; intros u Hu. apply in_map_iff in Hu as [v [<- Hv]].
     apply Forall_forall with (x:=v) in Hargs; [|exact Hv].
     apply Hargs. eapply forallb_forall; eauto.
   + destruct (keep (shape_action (shape c)) (Local a)) eqn:E.
     * eapply scoped_mono_native; [apply add_depth_action; exact E|apply IH; exact Hm].
     * eapply scoped_mono_native; [apply action_mono,add_depth_mono|exact Hm].
Qed.

Lemma native_lift_stage_scope_direct t a s m u n k z :
 scoped a (depth4 s m u n) t=true ->
 scoped a (depth4 s (m+k) u n) (lift Stage k z t)=true.
Proof.
 intro H. eapply scoped_mono_native; [|eapply native_scope_lift; exact H].
 intros [[]|[]]; reflexivity || lia.
Qed.
Lemma native_lift_term_scope_direct t a s m u n k z :
 scoped a (depth4 s m u n) t=true ->
 scoped a (depth4 s m u (n+k)) (lift Term k z t)=true.
Proof.
 intro H. eapply scoped_mono_native; [|eapply native_scope_lift; exact H].
 intros [[]|[]]; reflexivity || lia.
Qed.

Definition SubScopeSpec a p (k : LocalDepth) (x : Depth) : Prop :=
 match a with
 | Stage => exists m, x (Local Stage)=m+fst k /\
              scoped Stage (depth4 (x (Free Stage)) m 0 0) p=true
 | Term => exists m n, x (Local Stage)=m+fst k /\ x (Local Term)=n+snd k /\
              scoped Term (depth4 (x (Free Stage)) m (x (Free Term)) n) p=true
 end.

Lemma sub_scope_cutoff a p k x :
 SubScopeSpec a p k x -> selected_depth a k <= x (Local a).
Proof. destruct a; intros [m H]; [cbn [selected_depth] in *; lia|destruct H as [n [Hs [Ht Hp]]]; cbn [selected_depth] in *; lia]. Qed.

Lemma sub_scope_image a p k x :
 SubScopeSpec a p k x -> scoped a x (lift_image a p k)=true.
Proof.
 destruct a.
 - intros [m [Hm Hp]]. cbn [lift_image].
   eapply scoped_mono_native; [|eapply native_lift_stage_scope_direct; exact Hp].
   intros [[]|[]]; cbn [depth4]; lia.
 - intros [m [n [Hm [Hn Hp]]]]. cbn [lift_image].
   eapply scoped_mono_native; [|eapply native_lift_stage_scope_direct; eapply native_lift_term_scope_direct; exact Hp].
   intros [[]|[]]; cbn [depth4]; lia.
Qed.

Lemma sub_scope_active a p sh k x k' :
 SubScopeSpec a p k x -> advance_sub a sh k=Some k' ->
 SubScopeSpec a p k' (run_action (shape_action sh) x).
Proof.
 destruct a,k as [ks kt],sh as [mode|b r|b]; cbn [SubScopeSpec fst snd advance_sub shape_action keep increment] in *.
 all: try (destruct mode as [[s t]|]; try destruct s,t; cbn [seal_mask] in *; try discriminate).
 all: try destruct b.
 all: intros H E; inversion E; subst k'; clear E.
 all: unfold run_action,shape_action; simpl; rewrite ?Nat.add_0_r.
 all: try solve [destruct H as [m [Hm Hp]]; exists m; split; [lia|exact Hp]].
 all: destruct H as [m [n [Hm [Hn Hp]]]]; exists m,n; repeat split; try lia; exact Hp.
Qed.

Lemma scoped_stage_atom_shape t x :
 scoped Stage x t=true -> exists s, t=stage s /\ stage_scoped x s=true.
Proof. destruct t as [cs [[|] s|v]]; destruct cs; try discriminate. intros H; exists s; auto. Qed.

Lemma sub_leaf_scope_native a p k b x hd :
 SubScopeSpec a p k x ->
 coord_scoped b (add_depth a 1 x) hd=true ->
 exists u, sub_leaf a p k hd=Some u /\ scoped b x u=true.
Proof.
 intros Hspec Hscope.
 pose proof (sub_scope_cutoff _ _ _ _ Hspec) as Hk.
 pose proof (sub_scope_image _ _ _ _ Hspec) as Himage.
 destruct a,b,hd as [[] [[n|[f|i]] off]|[f|i]];
 cbn [coord_scoped stage_scoped ref_scoped add_depth scope_axis_eqb axis_eqb base] in Hscope; try discriminate;
 try solve [eexists; split; [reflexivity|exact Hscope]].
 all: cbn [sub_leaf local_index].
 all: destruct (i <? selected_depth _ k) eqn:El.
 all: try solve [eexists; split; [reflexivity|cbn [scoped coord_scoped stage_scoped ref_scoped base]; apply Nat.ltb_lt; apply Nat.ltb_lt in El; lia]].
 all: destruct (i =? selected_depth _ k) eqn:Eeq.
 all: try solve [eexists; split; [reflexivity|cbn [scoped coord_scoped stage_scoped ref_scoped base set_local_index]; apply Nat.ltb_lt in Hscope; apply Nat.ltb_ge in El; apply Nat.eqb_neq in Eeq; apply Nat.ltb_lt; lia]].
 all: try solve [exists (lift_image Term p k); split; [destruct (lift_image Term p k); reflexivity|exact Himage]].
 all: destruct (scoped_stage_atom_shape _ _ Himage) as [s [Es Hs]]; rewrite Es; destruct s as [base off']; eexists; split; [reflexivity|exact Hs].
Qed.

Lemma add_depth_action_reverse a k sh x :
 keep (shape_action sh) (Local a)=true ->
 depth_le (run_action (shape_action sh) (add_depth a k x))
          (add_depth a k (run_action (shape_action sh) x)).
Proof.
 intros H b. unfold add_depth. destruct b as [[]|[]],a; cbn [scope_axis_eqb axis_eqb];
 try (rewrite ?run_action; lia);
 unfold run_action; rewrite ?H; simpl; lia.
Qed.
Lemma add_depth_action_drop a k sh x :
 keep (shape_action sh) (Local a)=false ->
 depth_le (run_action (shape_action sh) (add_depth a k x))
          (run_action (shape_action sh) x).
Proof.
 intros H b. unfold add_depth. destruct b as [[]|[]],a; cbn [scope_axis_eqb axis_eqb];
 try (rewrite ?run_action; lia);
 unfold run_action; rewrite ?H; simpl; lia.
Qed.

Theorem native_scope_sub_edit t :
 forall a p k b x, SubScopeSpec a p k x ->
 scoped b (add_depth a 1 x) t=true ->
 exists U, edit (advance_sub a) (sub_leaf a p) k t=Some U /\ scoped b x U=true.
Proof.
 induction t as [hd|c m Hargs IH] using tape_ind; intros a p k b x Hspec Ht.
 - apply sub_leaf_scope_native; auto.
 - destruct b; [destruct m; discriminate|].
   rewrite scoped_prepend in Ht. apply andb_true_iff in Ht as [H Hm].
   apply andb_true_iff in H as [Ha Hxs].
   assert (Eargs : exists ys, map_opt (edit (advance_sub a) (sub_leaf a p) k) (args c)=Some ys /\
      length ys=length (args c) /\ forallb (scoped (argument_sort (shape c)) x) ys=true).
   { clear Ha. induction Hargs as [|u us Hu Hus IHus]; simpl in Hxs; [exists []; auto|].
     apply andb_true_iff in Hxs as [Hu' Hus'].
     destruct (Hu _ _ _ _ _ Hspec Hu') as [v [Ev Hv]].
     destruct (IHus Hus') as [vs [Evs [El Hvs]]].
     exists (v::vs); cbn [map_opt bind_opt length forallb].
     rewrite Ev,Evs,El,Hv,Hvs; auto. }
   destruct Eargs as [ys [Eys [El Hys]]].
   rewrite edit_prepend,Eys. cbn [bind_opt].
   destruct (advance_sub a (shape c) k) as [k'|] eqn:Eadv.
   + assert (Hkeep : keep (shape_action (shape c)) (Local a)=true).
     { unfold advance_sub in Eadv; destruct (keep (shape_action (shape c)) (Local a)); [reflexivity|discriminate]. }
     assert (Hm' : scoped Term (add_depth a 1 (run_action (shape_action (shape c)) x)) m=true).
     { eapply scoped_mono_native; [apply add_depth_action_reverse; exact Hkeep|exact Hm]. }
     destruct (IH a p k' Term (run_action (shape_action (shape c)) x)
       (sub_scope_active _ _ _ _ _ _ Hspec Eadv) Hm') as [n [En Hn]].
     exists (with_args ys c|>>n); rewrite En; split; [reflexivity|].
     rewrite scoped_prepend; cbn [with_args args shape]. now rewrite El,Ha,Hys,Hn.
   + assert (Hkeep : keep (shape_action (shape c)) (Local a)=false).
     { unfold advance_sub in Eadv; destruct (keep (shape_action (shape c)) (Local a)); [discriminate|reflexivity]. }
     exists (with_args ys c|>>m); split; [reflexivity|].
     rewrite scoped_prepend; cbn [with_args args shape]. rewrite El,Ha,Hys; simpl.
     eapply scoped_mono_native; [apply add_depth_action_drop; exact Hkeep|exact Hm].
Qed.

From VTape Require Import NativeCanonicityShapes.
Theorem native_scope_sub_at t a p k b x :
 SubScopeSpec a p k x -> scoped b (add_depth a 1 x) t=true ->
 exists U, sub_at a p (fst k) (snd k) t=Some U /\ scoped b x U=true.
Proof.
 intros Hspec Ht. destruct (native_scope_sub_edit t a p k b x Hspec Ht) as [U [EU HU]].
 exists U; split; [|exact HU]. unfold sub_at,sub_at_raw,checked.
 destruct k as [k l]; cbn [fst snd] in *. rewrite EU; cbn [bind_opt].
 rewrite (scoped_structural _ _ _ HU); reflexivity.
Qed.
Lemma scoped_stage_term_depth_irrel t fs ls ft lt :
 scoped Stage (depth4 fs ls ft lt) t=true -> scoped Stage (depth4 fs ls 0 0) t=true.
Proof.
 destruct t as [cs [[|] [[k|[f|i]] off]|v]]; destruct cs; try discriminate; exact (fun H=>H).
Qed.
Lemma native_sub_stage_scope_direct p t v s m u n :
 scoped Stage (depth4 s m u n) p=true ->
 scoped Term (depth4 s (S m) u n) t=true ->
 sub Stage p 0 t=Some v -> scoped Term (depth4 s m u n) v=true.
Proof.
 intros Hp Ht E.
 assert (HS : SubScopeSpec Stage p (0,0) (depth4 s m u n)).
 { cbn [SubScopeSpec fst depth4]. exists m; split; [lia|exact (scoped_stage_term_depth_irrel p s m u n Hp)]. }
 assert (HT : scoped Term (add_depth Stage 1 (depth4 s m u n)) t=true).
 { eapply scoped_mono_native; [|exact Ht]. intros [[]|[]]; cbn [add_depth depth4 scope_axis_eqb axis_eqb]; lia. }
 destruct (native_scope_sub_at t Stage p (0,0) Term _ HS HT) as [U [EU HU]].
 change (sub Stage p 0 t=Some U) in EU. rewrite E in EU; inversion EU; subst; exact HU.
Qed.
Lemma native_sub_term_scope_direct p t v s m u n :
 scoped Term (depth4 s m u n) p=true ->
 scoped Term (depth4 s m u (S n)) t=true ->
 sub Term p 0 t=Some v -> scoped Term (depth4 s m u n) v=true.
Proof.
 intros Hp Ht E.
 assert (HS : SubScopeSpec Term p (0,0) (depth4 s m u n)).
 { cbn [SubScopeSpec fst snd depth4]. exists m,n; repeat split; auto; lia. }
 assert (HT : scoped Term (add_depth Term 1 (depth4 s m u n)) t=true).
 { eapply scoped_mono_native; [|exact Ht]. intros [[]|[]]; cbn [add_depth depth4 scope_axis_eqb axis_eqb]; lia. }
 destruct (native_scope_sub_at t Term p (0,0) Term _ HS HT) as [U [EU HU]].
 change (sub Term p 0 t=Some U) in EU. rewrite E in EU; inversion EU; subst; exact HU.
Qed.

Lemma native_raw_sub_direct a p k M U :
 (exists m n, scoped a (depth4 1 m 1 n) p=true) -> raw_wf M ->
 sub a p k M=Some U -> raw_wf U.
Proof.
 intros [mp [np Hp]] [m [n HM]] E.
 destruct a.
 - set (x:=depth4 1 (mp+m+k) 1 n).
   assert (HS:SubScopeSpec Stage p (k,0) x).
   { exists (mp+m); split; [reflexivity|].
     apply (scoped_stage_term_depth_irrel p 1 (mp+m) 1 np).
     eapply scoped_mono_native; [|exact Hp]; intros [[]|[]]; cbn [depth4]; lia. }
   assert (HT:scoped Term (add_depth Stage 1 x) M=true).
   { eapply scoped_mono_native; [|exact HM]; intros [[]|[]]; unfold x,add_depth,depth4; cbn; lia. }
   destruct (native_scope_sub_at M Stage p (k,0) Term x HS HT) as [V [EV HV]].
   change (sub Stage p k M=Some V) in EV; rewrite E in EV; inversion EV; subst.
   exists (mp+m+k),n; exact HV.
 - set (x:=depth4 1 (mp+m) 1 (np+n+k)).
   assert (HS:SubScopeSpec Term p (0,k) x).
   { exists (mp+m),(np+n); unfold x; cbn [depth4 fst snd]; repeat split; try lia.
     eapply scoped_mono_native; [|exact Hp]; intros [[]|[]]; cbn [depth4]; lia. }
   assert (HT:scoped Term (add_depth Term 1 x) M=true).
   { eapply scoped_mono_native; [|exact HM]; intros [[]|[]]; unfold x,add_depth,depth4; cbn; lia. }
   destruct (native_scope_sub_at M Term p (0,k) Term x HS HT) as [V [EV HV]].
   change (sub Term p k M=Some V) in EV; rewrite E in EV; inversion EV; subst.
   exists (mp+m),(np+n+k); exact HV.
Qed.
