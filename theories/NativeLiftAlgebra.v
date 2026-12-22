(** Direct commutation of native local lifts (all axes and cutoffs). *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma lift_ref_comm_native m n c k v :
 c<=k -> lift_ref m c (lift_ref n k v)=lift_ref n (k+m) (lift_ref m c v).
Proof.
 destruct v as [x|i]; [reflexivity|].
 intro Hck. unfold lift_ref.
 destruct (k<=?i) eqn:Eki, (c<=?i) eqn:Eci; cbn.
 - apply Nat.leb_le in Eki,Eci.
   assert (Ec : (c<=?i+n)=true) by (apply Nat.leb_le; lia).
   assert (Ek : (k+m<=?i+m)=true) by (apply Nat.leb_le; lia).
   rewrite Ec,Ek; f_equal; lia.
 - apply Nat.leb_le in Eki; apply Nat.leb_gt in Eci; lia.
 - apply Nat.leb_gt in Eki; apply Nat.leb_le in Eci.
   assert (Ek : (k+m<=?i+m)=false) by (apply Nat.leb_gt; lia).
   now rewrite Ek.
 - apply Nat.leb_gt in Eki,Eci.
   assert (Ec : (c<=?i)=false) by (apply Nat.leb_gt; lia).
   assert (Ek : (k+m<=?i)=false) by (apply Nat.leb_gt; lia).
   now rewrite Ek.
Qed.
Lemma lift_coord_comm_same a m n c k hd :
 c<=k -> lift_coord a m c (lift_coord a n k hd)=
 lift_coord a n (k+m) (lift_coord a m c hd).
Proof.
 intro H; destruct a,hd as [u [[i|v] off]|v]; try reflexivity.
 - unfold lift_coord,lift_stage; cbn [base offset]; now rewrite lift_ref_comm_native.
 - cbn [lift_coord]; now rewrite lift_ref_comm_native.
Qed.
Theorem native_lift_comm_same M :
 forall a m n c k, c<=k ->
 lift a m c (lift a n k M)=lift a n (k+m) (lift a m c M).
Proof.
 induction M as [hd|cell M Iargs IH] using tape_ind; intros a m n c k Hck.
 - change (Node [] (lift_coord a m c (lift_coord a n k hd)) =
        Node [] (lift_coord a n (k+m) (lift_coord a m c hd))).
   now rewrite lift_coord_comm_same.
 - rewrite !lift_prepend_native. cbn [shape args with_args]. rewrite !map_map.
   assert (EA : map (fun u=>lift a m c (lift a n k u)) (args cell)=map (fun u=>lift a n (k+m) (lift a m c u)) (args cell)).
   { apply map_ext_in; intros u Hu. apply Forall_forall with (x:=u) in Iargs; auto. }
   rewrite EA; f_equal.
   destruct (keep (shape_action (shape cell)) (Local a)) eqn:E; [|reflexivity].
   replace (k+m+increment (shape_action (shape cell)) (Local a)) with ((k+increment (shape_action (shape cell)) (Local a))+m) by lia.
   apply IH; lia.
Qed.

Lemma lift_coord_comm_distinct a b m n c k hd :
 a<>b -> lift_coord a m c (lift_coord b n k hd)=
 lift_coord b n k (lift_coord a m c hd).
Proof. destruct a,b; try contradiction; destruct hd; reflexivity. Qed.
Theorem native_lift_comm_distinct M :
 forall a b m n c k, a<>b ->
 lift a m c (lift b n k M)=lift b n k (lift a m c M).
Proof.
 induction M as [hd|cell M Iargs IH] using tape_ind; intros a b m n c k Hab.
 - change (Node [] (lift_coord a m c (lift_coord b n k hd)) =
        Node [] (lift_coord b n k (lift_coord a m c hd))).
   now rewrite lift_coord_comm_distinct.
 - rewrite !lift_prepend_native. cbn [shape args with_args]. rewrite !map_map.
   assert (EA : map (fun u=>lift a m c (lift b n k u)) (args cell)=map (fun u=>lift b n k (lift a m c u)) (args cell)).
   { apply map_ext_in; intros u Hu. apply Forall_forall with (x:=u) in Iargs; auto. }
   rewrite EA; f_equal.
   destruct (keep (shape_action (shape cell)) (Local a)),(keep (shape_action (shape cell)) (Local b));
     try reflexivity; now apply IH.
Qed.

