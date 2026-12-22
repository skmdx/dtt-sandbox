(** Native comprehension law: remove an unused new local slot after lifting. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma comprehension_sub_leaf_lift a p k hd :
 sub_leaf a p k (lift_coord a 1 (selected_depth a k) hd)=Some (Node [] hd).
Proof.
 destruct a, k as [ks kt], hd as [u [[n|[x|i]] off]|[x|i]];
   try reflexivity;
   unfold lift_coord,lift_stage,lift_ref,sub_leaf,local_index,selected_depth; cbn [fst snd base offset set_local_index].
 all: match goal with |- context [if ?c <=? ?j then _ else _] => destruct (c <=? j) eqn:E end.
 all: try (apply Nat.leb_le in E; assert (Hlt : (i+1 <? ks)=false) by (apply Nat.ltb_ge; lia);
          assert (Heq : (i+1 =? ks)=false) by (apply Nat.eqb_neq; lia);
          rewrite Hlt,Heq; replace (i+1-1) with i by lia; reflexivity).
 all: try (apply Nat.leb_le in E; assert (Hlt : (i+1 <? kt)=false) by (apply Nat.ltb_ge; lia);
          assert (Heq : (i+1 =? kt)=false) by (apply Nat.eqb_neq; lia);
          rewrite Hlt,Heq; replace (i+1-1) with i by lia; reflexivity).
 all: apply Nat.leb_gt in E; apply Nat.ltb_lt in E; rewrite E; reflexivity.
Qed.

Definition advance_depth (sh : Shape) (k : LocalDepth) : LocalDepth :=
 let d := run_action (shape_action sh) (depth4 0 (fst k) 0 (snd k)) in
 (d (Local Stage),d (Local Term)).
Lemma comprehension_advance_selected a sh k :
 keep (shape_action sh) (Local a)=true ->
 selected_depth a (advance_depth sh k) =
 selected_depth a k + increment (shape_action sh) (Local a).
Proof.
 destruct a, k as [ks kt]; unfold advance_depth,selected_depth,run_action; cbn [fst snd depth4].
 all: intros H; rewrite H; simpl; lia.
Qed.
Lemma comprehension_map_opt_map {A B} (g : A -> B) (f : B -> option A) xs :
 Forall (fun x => f (g x)=Some x) xs -> map_opt f (map g xs)=Some xs.
Proof. induction 1; simpl; [reflexivity|now rewrite H,IHForall]. Qed.
Lemma comprehension_with_args_self (c : Cell tm) : with_args (args c) c=c.
Proof. destruct c; reflexivity. Qed.

Theorem native_sub_edit_lift_cancel M :
 forall a p k,
 edit (advance_sub a) (sub_leaf a p) k (lift a 1 (selected_depth a k) M)=Some M.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intros a p k.
 - change (sub_leaf a p k (lift_coord a 1 (selected_depth a k) hd)=Some (Node [] hd)).
   apply comprehension_sub_leaf_lift.
 - rewrite lift_prepend_native,edit_prepend.
   assert (Hargs : map_opt (edit (advance_sub a) (sub_leaf a p) k)
       (map (lift a 1 (selected_depth a k)) (args c))=Some (args c)).
   { apply comprehension_map_opt_map. eapply Forall_impl; [|exact IHargs].
     intros x H; apply H. }
   cbn [shape args with_args] in *.
   rewrite Hargs; cbn [bind_opt].
   assert (EC : with_args (args c) (with_args (map (lift a 1 (selected_depth a k)) (args c)) c)=c) by (destruct c; reflexivity).
   rewrite EC.
   unfold advance_sub at 1.
   destruct (keep (shape_action (shape c)) (Local a)) eqn:E; [|reflexivity].
   change (option_map (prepend c)
     (edit (advance_sub a) (sub_leaf a p) (advance_depth (shape c) k)
        (lift a 1 (selected_depth a k + increment (shape_action (shape c)) (Local a)) M)) = Some (c |>> M)).
   rewrite <- comprehension_advance_selected by exact E.
   rewrite IH; reflexivity.
Qed.
Theorem native_sub_lift_cancel_direct a p k M :
 structuralb M=true -> sub a p k (lift a 1 k M)=Some M.
Proof.
 intro H. unfold sub,sub_at,sub_at_raw.
 destruct a; cbn [axis_eqb].
 - change (checked (edit (advance_sub Stage) (sub_leaf Stage p) (k,0)
   (lift Stage 1 (selected_depth Stage (k,0)) M))=Some M).
   rewrite native_sub_edit_lift_cancel; unfold checked; simpl; now rewrite H.
 - change (checked (edit (advance_sub Term) (sub_leaf Term p) (0,k)
   (lift Term 1 (selected_depth Term (0,k)) M))=Some M).
   rewrite native_sub_edit_lift_cancel; unfold checked; simpl; now rewrite H.
Qed.

Lemma comprehension_sub_leaf_scope a b p k hd x :
 coord_scoped b x hd=true -> x (Local a)<=selected_depth a k ->
 sub_leaf a p k hd=Some (Node [] hd).
Proof.
 destruct a,b,k as [ks kt], hd as [u [[n|[z|i]] off]|[z|i]];
   try reflexivity;
   try destruct u; cbn [coord_scoped stage_scoped ref_scoped base selected_depth fst snd] in *;
   try discriminate;
   intros Hs Hk; try reflexivity;
   unfold sub_leaf,local_index,selected_depth; cbn [fst snd].
 all: apply Nat.ltb_lt in Hs.
 all: match goal with |- context [?j <? ?k'] =>
    assert (E : (j <? k')=true) by (apply Nat.ltb_lt; lia); rewrite E; reflexivity end.
Qed.
Lemma comprehension_scoped_stage_cell c M x :
 scoped Stage x (c |>> M)=false.
Proof. unfold scoped at 1; rewrite tape_para_prepend; reflexivity. Qed.
Lemma comprehension_map_opt_id {A} (f : A -> option A) xs :
 Forall (fun x => f x=Some x) xs -> map_opt f xs=Some xs.
Proof. induction 1; simpl; [reflexivity|now rewrite H,IHForall]. Qed.
Theorem native_sub_edit_scope_identity M :
 forall a b p k x,
 scoped b x M=true -> x (Local a)<=selected_depth a k ->
 edit (advance_sub a) (sub_leaf a p) k M=Some M.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intros a b p k x HS Hk.
 - change (coord_scoped b x hd=true) in HS.
   change (sub_leaf a p k hd=Some (Node [] hd)).
   eapply comprehension_sub_leaf_scope; eauto.
 - destruct b; [rewrite comprehension_scoped_stage_cell in HS; discriminate|].
   rewrite scoped_prepend in HS.
   apply andb_true_iff in HS as [HH HM].
   apply andb_true_iff in HH as [Ha Hargs].
   assert (Eargs : map_opt (edit (advance_sub a) (sub_leaf a p) k) (args c)=Some (args c)).
   { apply comprehension_map_opt_id,Forall_forall. intros u Hu.
     apply Forall_forall with (x:=u) in IHargs; [|exact Hu].
     apply forallb_forall with (x:=u) in Hargs; [|exact Hu].
     eapply IHargs; eauto. }
   rewrite edit_prepend,Eargs; cbn [bind_opt]; rewrite comprehension_with_args_self.
   unfold advance_sub at 1.
   destruct (keep (shape_action (shape c)) (Local a)) eqn:E; [|reflexivity].
   change (option_map (prepend c)
      (edit (advance_sub a) (sub_leaf a p) (advance_depth (shape c) k) M)=Some(c |>> M)).
   rewrite (IH a Term p (advance_depth (shape c) k) (run_action (shape_action (shape c)) x)); [reflexivity|exact HM|].
   rewrite comprehension_advance_selected by exact E. unfold run_action; rewrite E; simpl; lia.
Qed.
Theorem native_sub_scope_identity_direct a p k b x M :
 scoped b x M=true -> structuralb M=true -> x (Local a)<=k ->
 sub a p k M=Some M.
Proof.
 intros HS HB Hk; unfold sub,sub_at,sub_at_raw.
 destruct a; cbn [axis_eqb];
 rewrite native_sub_edit_scope_identity with (b:=b) (x:=x); auto;
 unfold checked; simpl; now rewrite HB.
Qed.

Lemma comprehension_scoped_structural M :
 forall b x, scoped b x M=true -> structuralb M=true.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intros b x HS; [reflexivity|].
 destruct b; [rewrite comprehension_scoped_stage_cell in HS; discriminate|].
 rewrite scoped_prepend in HS.
 apply andb_true_iff in HS as [Hc HM].
 apply andb_true_iff in Hc as [Ha Hargs].
 rewrite structuralb_prepend,Ha; cbn.
 apply andb_true_iff; split.
 - apply forallb_forall. intros u Hu.
   eapply Forall_forall in IHargs; [|exact Hu].
   apply forallb_forall with (x:=u) in Hargs; [|exact Hu].
   eapply IHargs; exact Hargs.
 - eapply IH; exact HM.
Qed.
Corollary native_sub_scoped_identity a p k b x M :
 scoped b x M=true -> x (Local a)<=k -> sub a p k M=Some M.
Proof. intros HS Hk; eapply native_sub_scope_identity_direct; eauto using comprehension_scoped_structural. Qed.

From VTape Require Import NativeBoundary NativeMembership.
(** Sort-indexed assignments at the boundary. The Stage component cannot
    contain a term image of sort Term by construction. *)
Definition AssignmentImage := ElementAt.
Definition Assignment := forall a : Axis, Ref -> AssignmentImage a.
Definition image_as_tm a : AssignmentImage a -> tm :=
 match a as b return AssignmentImage b -> tm with
 | Stage => stage | Term => fun M => M
 end.
Definition assignment_boundary (rho : Assignment) : Boundary :=
 fun a v => InsertImage (image_as_tm a (rho a v)).
Definition assignment_apply (rho : Assignment) (M : tm) :=
 boundary_apply (assignment_boundary rho) M.
Definition assignment_identity : Assignment :=
 fun a => match a as b return Ref -> AssignmentImage b with
 | Stage => fun v => mkStage (StageVar v) 0
 | Term => var
 end.

Definition extend_ref {A} (rho : Ref -> A) (u : A) (v : Ref) : A :=
 match v with FVar x=>rho (FVar x) | BVar 0=>u | BVar (S i)=>rho (BVar i) end.
Definition weaken_ref (v:Ref) := match v with FVar x=>FVar x | BVar i=>BVar (S i) end.
Definition assignment_extend (a : Axis) : Assignment -> AssignmentImage a -> Assignment :=
 match a as b return Assignment -> AssignmentImage b -> Assignment with
 | Stage => fun rho u b =>
   match b as c return Ref -> AssignmentImage c with
   | Stage => extend_ref (rho Stage) u
   | Term => rho Term
   end
 | Term => fun rho u b =>
   match b as c return Ref -> AssignmentImage c with
   | Stage => rho Stage
   | Term => extend_ref (rho Term) u
   end
 end.
Definition assignment_forget (a:Axis) (rho : Assignment) : Assignment :=
 fun b v => rho b (if axis_eqb a b then weaken_ref v else v).
Definition assignment_newest a (rho:Assignment) : AssignmentImage a := rho a (BVar 0).
Definition assignment_eq (rho sigma:Assignment) : Prop :=
 forall a v, rho a v = sigma a v.

Theorem assignment_forget_extend a rho u :
 assignment_eq (assignment_forget a (assignment_extend a rho u)) rho.
Proof. intros b [x|i]; destruct a,b; reflexivity. Qed.
Theorem assignment_newest_extend a rho u :
 assignment_newest a (assignment_extend a rho u)=u.
Proof. destruct a; reflexivity. Qed.
Theorem assignment_extend_split a rho :
 assignment_eq (assignment_extend a (assignment_forget a rho) (assignment_newest a rho)) rho.
Proof. intros b [x|[|i]]; destruct a,b; reflexivity. Qed.
Theorem assignment_split_unique a rho sigma :
 assignment_eq (assignment_forget a rho) (assignment_forget a sigma) ->
 assignment_newest a rho=assignment_newest a sigma ->
 assignment_eq rho sigma.
Proof.
 intros H E b v.
 pose proof (assignment_extend_split a rho b v) as Hr.
 pose proof (assignment_extend_split a sigma b v) as Hs.
 rewrite <- Hr, <- Hs, E.
 destruct a,b,v as [x|[|i]]; cbn [assignment_extend extend_ref]; auto.
Qed.
Lemma edit_leaf_ext {S} (adv:Shape->S->option S) (f g:S->Coord->option tm) M :
 (forall k h, f k h=g k h) ->
 forall k, edit adv f k M=edit adv g k M.
Proof.
 intro E; induction M as [hd|c M IHargs IH] using tape_ind; intro k.
 - exact (E k hd).
 - rewrite !edit_prepend.
   assert (Hargs: map_opt (edit adv f k) (args c)=map_opt (edit adv g k) (args c)).
   { induction IHargs; simpl; [reflexivity|now rewrite H, IHIHargs]. }
   rewrite Hargs. destruct (map_opt (edit adv g k) (args c)); simpl; auto.
   destruct (adv (shape c) k); simpl; auto. now rewrite IH.
Qed.
Theorem assignment_apply_pointwise rho sigma M :
 assignment_eq rho sigma -> assignment_apply rho M=assignment_apply sigma M.
Proof.
 intro E; unfold assignment_apply,boundary_apply,boundary_raw.
 f_equal. apply edit_leaf_ext. intros k h.
 unfold boundary_leaf,assignment_boundary.
 destruct (coord_ref h) as [[a v]|]; try reflexivity.
 destruct (entrance k a v) as [u|]; try reflexivity.
 now rewrite E.
Qed.

Lemma assignment_identity_lift_image a v p :
 lift_image a (image_as_tm a (assignment_identity a v)) (path_depth p) =
 image_as_tm a (assignment_identity a (at_occurrence p a v)).
Proof.
 destruct a,v; reflexivity.
Qed.
Lemma assignment_identity_splice h a v :
 coord_ref h=Some (a,v) ->
 splice h (image_as_tm a (assignment_identity a v))=Some (Node [] h).
Proof.
 destruct h as [u [[n|v'] off]|v']; cbn [coord_ref base]; try discriminate;
 intro E; inversion E; subst; clear E.
 - destruct u; reflexivity.
 - reflexivity.
Qed.
Lemma assignment_identity_leaf p h :
 boundary_leaf (assignment_boundary assignment_identity) p h=Some (Node [] h).
Proof.
 unfold boundary_leaf,assignment_boundary.
 destruct (coord_ref h) as [[a v]|] eqn:E; [|reflexivity].
 destruct (entrance p a v) as [w|] eqn:H; [|reflexivity].
 rewrite assignment_identity_lift_image,(entrance_inverts _ _ _ _ H).
 now apply assignment_identity_splice.
Qed.
Lemma comprehension_edit_identity {S} (adv:Shape->S->option S) M :
 forall k, edit adv (fun _ h=>Some (Node [] h)) k M=Some M.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intro k; [reflexivity|].
 rewrite edit_prepend.
 assert (E : map_opt (edit adv (fun _ h=>Some (Node [] h)) k) (args c)=Some (args c)).
 { apply comprehension_map_opt_id, Forall_forall. intros u Hu.
   eapply Forall_forall in IHargs; eauto. }
 rewrite E; cbn [bind_opt]; rewrite comprehension_with_args_self.
 destruct (adv (shape c) k); [now rewrite IH|reflexivity].
Qed.
Theorem assignment_apply_identity M :
 structuralb M=true -> assignment_apply assignment_identity M=Some M.
Proof.
 intro H; unfold assignment_apply,boundary_apply,boundary_raw.
 rewrite (edit_leaf_ext _ _ (fun _ h=>Some (Node [] h))) by apply assignment_identity_leaf.
 rewrite comprehension_edit_identity. unfold checked; simpl; now rewrite H.
Qed.

Lemma assignment_identity_splice_rename h a v w :
 coord_ref h=Some (a,v) ->
 splice h (image_as_tm a (assignment_identity a w))=
 Some (Node [] (coord_rename h w)).
Proof.
 destruct h as [u [[n|v'] off]|v']; cbn [coord_ref base]; try discriminate;
 intro E; inversion E; subst; clear E.
 - destruct u; reflexivity.
 - reflexivity.
Qed.
Lemma comprehension_coord_rename_self h a v :
 coord_ref h=Some (a,v) -> coord_rename h v=h.
Proof.
 destruct h as [u [[n|v'] off]|v']; cbn [coord_ref base]; try discriminate;
 intro E; inversion E; subst; reflexivity.
Qed.
Lemma boundary_local_blocked_leaf a f p h :
 keep p (Local a)=false ->
 boundary_leaf (local_change a f) p h=Some (Node [] h).
Proof.
 intro H; unfold boundary_leaf,local_change.
 destruct (coord_ref h) as [[b v]|]; try reflexivity.
 destruct v as [x|i]; unfold entrance; cbn.
 - destruct (keep p (Free b)); reflexivity.
 - destruct a,b; cbn [axis_eqb] in *; try rewrite H;
   destruct (keep p (Local Stage)),(keep p (Local Term)),
     (increment p (Local Stage) <=? i),(increment p (Local Term) <=? i); reflexivity.
Qed.
Lemma boundary_local_blocked_raw support a f M :
 forall p, keep p (Local a)=false ->
 boundary_raw support (local_change a f) p M=Some M.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intros p H.
 - apply boundary_local_blocked_leaf; exact H.
 - unfold boundary_raw at 1; rewrite edit_prepend.
   assert (E : map_opt (edit (boundary_advance support) (boundary_leaf (local_change a f)) p) (args c)=Some (args c)).
   { apply comprehension_map_opt_id,Forall_forall. intros u Hu.
     apply Forall_forall with (x:=u) in IHargs; [exact (IHargs p H)|exact Hu]. }
   rewrite E; cbn [bind_opt]; rewrite comprehension_with_args_self.
   unfold boundary_advance at 1.
   destruct (existsb (keep (compose_action (shape_action (shape c)) p)) support); [|reflexivity].
   change (option_map (prepend c) (boundary_raw support (local_change a f) (compose_action (shape_action (shape c)) p) M)=Some (c |>> M)).
   rewrite IH; [reflexivity|]. cbn [compose_action keep]; rewrite H; apply andb_false_r.
Qed.
Lemma boundary_all_axes_kept a p :
 keep p (Local a)=true -> existsb (keep p) all_axes=true.
Proof.
 destruct a; cbn [all_axes existsb]; intro H; rewrite H; destruct (keep p (Free Stage)),(keep p (Local Stage)),(keep p (Free Term)); reflexivity.
Qed.
Lemma boundary_local_support_exact a f M :
 forall p, boundary_raw all_axes (local_change a f) p M=boundary_raw [Local a] (local_change a f) p M.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intro p; [reflexivity|].
 unfold boundary_raw at 1 2; rewrite !edit_prepend.
 assert (E : map_opt (edit (boundary_advance all_axes) (boundary_leaf (local_change a f)) p) (args c)
 =map_opt (edit (boundary_advance [Local a]) (boundary_leaf (local_change a f)) p) (args c)).
 { apply map_opt_agree,Forall_forall. intros u Hu. apply Forall_forall with (x:=u) in IHargs; [exact (IHargs p)|exact Hu]. }
 rewrite E. destruct (map_opt (edit (boundary_advance [Local a]) (boundary_leaf (local_change a f)) p) (args c)) as [ys|]; cbn [bind_opt]; [|reflexivity].
 set (q:=compose_action (shape_action (shape c)) p).
 assert (EA : boundary_advance all_axes (shape c) p = if existsb (keep q) all_axes then Some q else None) by reflexivity.
 assert (EL : boundary_advance [Local a] (shape c) p = if keep q (Local a) then Some q else None).
 { unfold boundary_advance; fold q; cbn [existsb]; now rewrite orb_false_r. }
 rewrite EA,EL.
 destruct (keep q (Local a)) eqn:K.
 - rewrite (boundary_all_axes_kept a q K). cbn [option_map].
   change (option_map (prepend (with_args ys c)) (boundary_raw all_axes (local_change a f) q M) =
      option_map (prepend (with_args ys c)) (boundary_raw [Local a] (local_change a f) q M)).
   now rewrite IH.
 - destruct (existsb (keep q) all_axes); [|reflexivity].
   change (option_map (prepend (with_args ys c)) (boundary_raw all_axes (local_change a f) q M)=Some (with_args ys c |>> M)).
   rewrite boundary_local_blocked_raw by exact K; reflexivity.
Qed.

Lemma assignment_extend_identity_leaf a u p h :
 boundary_leaf (assignment_boundary (assignment_extend a assignment_identity u)) p h =
 boundary_leaf (local_change a (sub_change (image_as_tm a u))) p h.
Proof.
 unfold boundary_leaf,assignment_boundary,local_change.
 destruct (coord_ref h) as [[b v]|] eqn:E; [|reflexivity].
 destruct (entrance p b v) as [w|] eqn:H; [|reflexivity].
 pose proof (entrance_inverts _ _ _ _ H) as HV.
 destruct a,b,w as [x|[|i]]; cbn [assignment_extend extend_ref axis_eqb sub_change]; try reflexivity;
 rewrite assignment_identity_lift_image, (assignment_identity_splice_rename _ _ _ _ E);
 try reflexivity; rewrite HV; now rewrite (comprehension_coord_rename_self _ _ _ E).
Qed.
Theorem assignment_extend_identity_sub a u M :
 assignment_apply (assignment_extend a assignment_identity u) M =
 sub a (image_as_tm a u) 0 M.
Proof.
 unfold assignment_apply,boundary_apply.
 assert (E: boundary_raw all_axes (assignment_boundary (assignment_extend a assignment_identity u)) identity_action M
  = boundary_raw all_axes (local_change a (sub_change (image_as_tm a u))) identity_action M).
 { unfold boundary_raw at 1 2. apply edit_leaf_ext. intros k h; apply assignment_extend_identity_leaf. }
 rewrite E,boundary_local_support_exact. unfold sub,sub_at.
 destruct a; cbn [axis_eqb].
 all: f_equal.
 all: unfold boundary_raw,sub_at_raw.
 all: eapply edit_simulation with (R:=sub_path _);
   eauto using sub_boundary_advance,boundary_sub_leaf.
 all: split; reflexivity.
Qed.
Lemma assignment_forget_identity_leaf a p h :
 boundary_leaf (assignment_boundary (assignment_forget a assignment_identity)) p h =
 boundary_leaf (local_change a (fun i=>RenameRef (BVar (i+1)))) p h.
Proof.
 unfold boundary_leaf,assignment_boundary,local_change,assignment_forget.
 destruct (coord_ref h) as [[b v]|] eqn:E; [|reflexivity].
 destruct (entrance p b v) as [w|] eqn:H; [|reflexivity].
 pose proof (entrance_inverts _ _ _ _ H) as HV.
 destruct a,b,w as [x|i]; cbn [axis_eqb weaken_ref];
 rewrite assignment_identity_lift_image, (assignment_identity_splice_rename _ _ _ _ E);
 try (replace (i+1) with (S i) by lia; reflexivity);
 rewrite HV; now rewrite (comprehension_coord_rename_self _ _ _ E).
Qed.
Lemma comprehension_lift_structural M :
 forall a n k, structuralb M=true -> structuralb (lift a n k M)=true.
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intros a n k H.
 - reflexivity.
 - rewrite structuralb_prepend in H; apply andb_true_iff in H as [Hc HM].
   apply andb_true_iff in Hc as [Ha Hargs].
   rewrite lift_prepend_native,structuralb_prepend; cbn [args shape with_args].
   rewrite length_map,Ha,forallb_map_para. simpl.
   apply andb_true_iff; split.
   + apply forallb_forall; intros u Hu. apply Forall_forall with (x:=u) in IHargs; [|exact Hu].
     apply forallb_forall with (x:=u) in Hargs; [|exact Hu].
     apply IHargs; exact Hargs.
   + change (structuralb (if keep (shape_action (shape c)) (Local a) then lift a n (k+increment (shape_action (shape c)) (Local a)) M else M)=true).
     destruct (keep (shape_action (shape c)) (Local a)); [apply IH|]; exact HM.
Qed.
Theorem assignment_forget_identity_lift a M :
 structuralb M=true ->
 assignment_apply (assignment_forget a assignment_identity) M=Some (lift a 1 0 M).
Proof.
 intro H; unfold assignment_apply,boundary_apply.
 assert (E: boundary_raw all_axes (assignment_boundary (assignment_forget a assignment_identity)) identity_action M
  = boundary_raw all_axes (local_change a (fun i=>RenameRef (BVar (i+1)))) identity_action M).
 { unfold boundary_raw at 1 2. apply edit_leaf_ext. intros k h; apply assignment_forget_identity_leaf. }
 rewrite E,boundary_local_support_exact.
 assert (EL: boundary_raw [Local a] (local_change a (fun i=>RenameRef (BVar (i+1)))) identity_action M=Some (lift a 1 0 M)).
 { rewrite <- lift_edit_exact. unfold boundary_raw.
   eapply edit_simulation with (R:=local_path a);
    eauto using local_boundary_advance,boundary_lift_leaf. split; reflexivity. }
 rewrite EL. unfold checked; simpl.
 now rewrite (comprehension_lift_structural M a 1 0 H).
Qed.

Theorem assignment_section_after_projection a u M :
 structuralb M=true ->
 bind_opt (assignment_apply (assignment_forget a assignment_identity) M)
          (assignment_apply (assignment_extend a assignment_identity u))=Some M.
Proof.
 intro H; rewrite assignment_forget_identity_lift by exact H.
 cbn [bind_opt]. rewrite assignment_extend_identity_sub.
 now apply native_sub_lift_cancel_direct.
Qed.

From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
(** General assignment extension/projection naturality, with no composition axiom. *)
Definition path_ref_lift (a : Axis) (p : ScopeAction ScopeAxis) b v :=
 if axis_eqb a b && keep p (Local a)
 then lift_ref 1 (increment p (Local a)) v else v.
Definition projected_ref a b v := if axis_eqb a b then weaken_ref v else v.



Lemma entrance_lift_same_axis a p v :
 entrance p a (if keep p (Local a) then lift_ref 1 (increment p (Local a)) v else v) =
 option_map weaken_ref (entrance p a v).
Proof.
 destruct v as [x|i].
 - unfold lift_ref,entrance; destruct (keep p (Local a)),(keep p (Free a)); reflexivity.
 - unfold entrance. destruct (keep p (Local a)) eqn:E; cbn [andb lift_ref].
   + destruct (increment p (Local a) <=? i) eqn:K; cbn; try rewrite E; cbn [andb].
     * apply Nat.leb_le in K.
       assert (K': (increment p (Local a) <=? i+1)=true) by (apply Nat.leb_le; lia).
       rewrite K'; f_equal; f_equal; lia.
     * rewrite K; reflexivity.
   + reflexivity.
Qed.
Lemma path_ref_lift_entrance a p b v :
 entrance p b (path_ref_lift a p b v) =
 option_map (projected_ref a b) (entrance p b v).
Proof.
 unfold path_ref_lift,projected_ref.
 destruct a,b; cbn [axis_eqb andb];
 try apply entrance_lift_same_axis;
 destruct (entrance p _ v); reflexivity.
Qed.
Lemma path_ref_lift_absent a p b v :
 entrance p b v=None -> path_ref_lift a p b v=v.
Proof.
 unfold path_ref_lift.
 destruct a,b; cbn [axis_eqb andb]; try (intros; reflexivity).
 all: destruct v as [x|i]; [destruct (keep p (Local _)); reflexivity|].
 all: unfold entrance; destruct (keep p (Local _)); cbn [andb lift_ref]; try (intros; reflexivity).
 all: destruct (increment p (Local _) <=? i); try discriminate; reflexivity.
Qed.
Definition path_coord_lift a p h :=
 if keep p (Local a) then lift_coord a 1 (increment p (Local a)) h else h.
Lemma path_coord_lift_ref a p h :
 path_coord_lift a p h =
 match coord_ref h with
 | Some (b,v) => coord_rename h (path_ref_lift a p b v)
 | None => h end.
Proof.
 destruct a,h as [u [[n|v] off]|v];
 unfold path_coord_lift,path_ref_lift,coord_ref,coord_rename,lift_coord,lift_stage; cbn [axis_eqb andb base offset];
 destruct (keep p (Local Stage)),(keep p (Local Term)); reflexivity.
Qed.
Lemma comprehension_coord_ref_rename h a v w :
 coord_ref h=Some (a,v) -> coord_ref (coord_rename h w)=Some(a,w).
Proof. destruct h as [u [[n|t] off]|t]; cbn [coord_ref base]; intro H; inversion H; reflexivity. Qed.
Lemma comprehension_splice_rename h a v w M :
 coord_ref h=Some(a,v) -> splice (coord_rename h w) M=splice h M.
Proof.
 destruct h as [u [[n|t] off]|t]; cbn [coord_ref base]; intro H; inversion H; subst;
 destruct M as [cs [u' s|t']]; try destruct u,u'; reflexivity.
Qed.
Lemma assignment_forget_general_leaf a rho p h :
 boundary_leaf (assignment_boundary (assignment_forget a rho)) p h =
 boundary_leaf (assignment_boundary rho) p (path_coord_lift a p h).
Proof.
 rewrite path_coord_lift_ref.
 destruct (coord_ref h) as [[b v]|] eqn:E; [|].
 2: unfold boundary_leaf; now rewrite E.
 unfold boundary_leaf.
 rewrite E, (comprehension_coord_ref_rename _ _ _ _ E),path_ref_lift_entrance.
 destruct (entrance p b v) as [w|] eqn:H; cbn [option_map assignment_boundary assignment_forget projected_ref].
 - symmetry; now apply (comprehension_splice_rename _ _ _ _ _ E).
 - rewrite (path_ref_lift_absent a p b v H),(comprehension_coord_rename_self _ _ _ E); reflexivity.
Qed.

Definition path_term_lift a (p:ScopeAction ScopeAxis) M :=
 if keep p (Local a) then lift a 1 (increment p (Local a)) M else M.

Lemma path_term_lift_prepend a p c M :
 path_term_lift a p (c |>> M) =
 with_args (map (path_term_lift a p) (args c)) c |>>
 path_term_lift a (compose_action (shape_action (shape c)) p) M.
Proof.
 unfold path_term_lift.
 destruct (keep p (Local a)) eqn:E.
 - rewrite lift_prepend_native.
   assert (EA : keep (compose_action (shape_action (shape c)) p) (Local a) =
       keep (shape_action (shape c)) (Local a)).
   { cbn [compose_action keep]; rewrite E,andb_true_r; reflexivity. }
   rewrite EA.
   destruct (keep (shape_action (shape c)) (Local a)) eqn:K; [|reflexivity].
   assert (EI : increment (compose_action (shape_action (shape c)) p) (Local a) =
      increment p (Local a) + increment (shape_action (shape c)) (Local a)).
   { cbn [compose_action increment]; rewrite K; cbn [bit]; lia. }
   now rewrite EI.
 - assert (EA : keep (compose_action (shape_action (shape c)) p) (Local a)=false).
   { cbn [compose_action keep]; now rewrite E,andb_false_r. }
   rewrite EA,map_id,comprehension_with_args_self; reflexivity.
Qed.
Lemma path_term_lift_leaf a p h :
 path_term_lift a p (Node [] h)=Node [] (path_coord_lift a p h).
Proof. unfold path_term_lift,path_coord_lift; destruct (keep p (Local a)); reflexivity. Qed.
Theorem assignment_forget_general_raw a rho M :
 forall p,
 boundary_raw all_axes (assignment_boundary (assignment_forget a rho)) p M =
 boundary_raw all_axes (assignment_boundary rho) p (path_term_lift a p M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intro p.
 - rewrite path_term_lift_leaf; apply assignment_forget_general_leaf.
 - rewrite path_term_lift_prepend.
   unfold boundary_raw at 1 2; rewrite !edit_prepend.
   cbn [args shape with_args].
   rewrite map_opt_map.
   assert (EA : map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary (assignment_forget a rho))) p) (args c) =
          map_opt (fun u => edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p (path_term_lift a p u)) (args c)).
   { apply map_opt_agree,Forall_forall. intros u Hu.
     apply Forall_forall with (x:=u) in Hargs; [exact (Hargs p)|exact Hu]. }
   rewrite EA.
   destruct (map_opt (fun u => edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p (path_term_lift a p u)) (args c)) as [ys|]; [|reflexivity].
   cbn [bind_opt].
   assert (EC : with_args ys (with_args (map (path_term_lift a p) (args c)) c) = with_args ys c) by (destruct c; reflexivity).
   rewrite EC.
   set (q:=compose_action (shape_action (shape c)) p).
   assert (Eadv : boundary_advance all_axes (shape c) p = if existsb (keep q) all_axes then Some q else None) by reflexivity.
   rewrite Eadv.
   destruct (existsb (keep q) all_axes) eqn:K.
   + change (option_map (prepend (with_args ys c)) (boundary_raw all_axes (assignment_boundary (assignment_forget a rho)) q M) =
             option_map (prepend (with_args ys c)) (boundary_raw all_axes (assignment_boundary rho) q (path_term_lift a q M))).
     now rewrite IH.
   + unfold path_term_lift at 1.
     destruct (keep q (Local a)) eqn:E; [|reflexivity].
     rewrite (boundary_all_axes_kept a q E) in K; discriminate.
Qed.
Theorem assignment_forget_apply_natural a rho M :
 assignment_apply (assignment_forget a rho) M = assignment_apply rho (lift a 1 0 M).
Proof.
 unfold assignment_apply,boundary_apply.
 rewrite assignment_forget_general_raw.
 reflexivity.
Qed.
Theorem assignment_extend_apply_beta a rho u M :
 assignment_apply (assignment_extend a rho u) (lift a 1 0 M)=assignment_apply rho M.
Proof.
 rewrite <- assignment_forget_apply_natural.
 apply assignment_apply_pointwise,assignment_forget_extend.
Qed.
