From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary NativeComprehension.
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

