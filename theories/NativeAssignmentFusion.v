(** Operational fusion of grade-safe assignments. The edit walker may
    skip a continuation once no entrance references remain. For proofs,
    the equivalent always-traverse presentation makes seal paths explicit. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary NativeGradeScopedAssignment NativeComprehension NativeMembership NativeLiftAlgebra NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition fusion_advance sh (p : ScopeAction ScopeAxis) := Some (compose_action (shape_action sh) p).
Definition fusion_edit rho p M := edit fusion_advance (boundary_leaf (assignment_boundary rho)) p M.
Lemma fusion_edit_prepend rho p c M :
 fusion_edit rho p (c |>> M)=
 bind_opt (map_opt (fusion_edit rho p) (args c)) (fun xs =>
 option_map (prepend (with_args xs c)) (fusion_edit rho (compose_action (shape_action (shape c)) p) M)).
Proof. unfold fusion_edit; rewrite edit_prepend; reflexivity. Qed.
Lemma fusion_edit_blocked M : forall rho p,
 (forall g, keep p g=false) -> fusion_edit rho p M=Some M.
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros rho p H.
 - unfold fusion_edit; cbn [edit tape_para].
   unfold boundary_leaf; destruct (coord_ref h) as [[a v]|]; [|reflexivity].
   unfold entrance; destruct v; rewrite H; reflexivity.
 - rewrite fusion_edit_prepend.
   assert (E: map_opt (fusion_edit rho p) (args c)=Some (args c)).
   { apply comprehension_map_opt_id,Forall_forall. rewrite Forall_forall in Iargs; eauto. }
   rewrite E; cbn [bind_opt]; rewrite comprehension_with_args_self.
   cbn [bind_opt]; rewrite IH; [reflexivity|].
   intro g; cbn [compose_action keep]; rewrite H,andb_false_r; reflexivity.
Qed.
Lemma fusion_edit_exact M : forall rho p,
 fusion_edit rho p M=boundary_raw all_axes (assignment_boundary rho) p M.
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros rho p; [reflexivity|].
 rewrite fusion_edit_prepend. unfold boundary_raw at 1; rewrite edit_prepend.
 assert (E:map_opt (fusion_edit rho p) (args c)=
   map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p) (args c)).
 { apply map_opt_agree,Forall_forall. rewrite Forall_forall in Iargs; eauto. }
 rewrite E; destruct (map_opt (edit (boundary_advance all_axes) (boundary_leaf (assignment_boundary rho)) p) (args c)); cbn [bind_opt]; [|reflexivity].
 unfold boundary_advance.
 destruct (existsb (keep (compose_action (shape_action (shape c)) p)) all_axes) eqn:K.
 - rewrite IH; reflexivity.
 - rewrite fusion_edit_blocked; [reflexivity|now apply grade_path_blocked].
Qed.

Definition fusion_path_eq (p q : ScopeAction ScopeAxis) :=
 (forall g, keep p g=keep q g) /\ (forall g, increment p g=increment q g).
Lemma fusion_compose_congr p q r :
 fusion_path_eq p q -> fusion_path_eq (compose_action r p) (compose_action r q).
Proof. intros [K I]; split; intro g; cbn [compose_action keep increment]; now rewrite ?K,?I. Qed.
Lemma fusion_assoc f g h :
 fusion_path_eq (compose_action f (compose_action g h)) (compose_action (compose_action f g) h).
Proof.
 split; intro b; cbn [compose_action keep increment].
 - now rewrite andb_assoc.
 - destruct (keep f b),(keep g b); cbn [bit andb]; simpl; lia.
Qed.
Lemma fusion_compose_identity p : fusion_path_eq (compose_action identity_action p) p.
Proof. split; intro b; cbn [compose_action keep increment identity_action bit]; lia || reflexivity. Qed.
Lemma fusion_edit_path_eq rho M p q :
 fusion_path_eq p q -> fusion_edit rho p M=fusion_edit rho q M.
Proof.
 unfold fusion_edit.
 eapply edit_simulation with (R:=fusion_path_eq).
 - intros sh s t H; cbn [fusion_advance opt_related]; now apply fusion_compose_congr.
 - intros s t h [K I]. unfold boundary_leaf,entrance,path_depth,at_occurrence.
   destruct (coord_ref h) as [[a v]|]; [|reflexivity].
   destruct v; now rewrite K,?I.
Qed.

(** Composing cutoff-preserving lifts at the newly inserted boundary. *)
Lemma fusion_ref_lift_add m n k v :
 lift_ref m (k+n) (lift_ref n k v)=lift_ref (n+m) k v.
Proof.
 destruct v as [x|i]; [reflexivity|].
 unfold lift_ref; destruct (k<=?i)%nat eqn:E;
 [apply Nat.leb_le in E|apply Nat.leb_gt in E].
 - assert (H:(k+n<=?i+n)%nat=true) by (apply Nat.leb_le; lia).
   rewrite H; f_equal; lia.
 - assert (H:(k+n<=?i)%nat=false) by (apply Nat.leb_gt; lia).
   now rewrite H.
Qed.
Lemma fusion_coord_lift_add a m n k h :
 lift_coord a m (k+n) (lift_coord a n k h)=lift_coord a (n+m) k h.
Proof. destruct a,h as [u [[i|v] off]|v]; try reflexivity;
 unfold lift_coord,lift_stage; cbn [base offset]; now rewrite fusion_ref_lift_add.
Qed.
Lemma fusion_lift_add M : forall a m n k,
 lift a m (k+n) (lift a n k M)=lift a (n+m) k M.
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros a m n k.
 - change (Node [] (lift_coord a m (k+n) (lift_coord a n k h))=Node [] (lift_coord a (n+m) k h)).
   now rewrite fusion_coord_lift_add.
 - rewrite !lift_prepend_native; cbn [with_args args shape]; rewrite map_map.
   assert (E:map (fun u=>lift a m (k+n) (lift a n k u)) (args c)=map (lift a (n+m) k) (args c)).
   { apply map_ext_in; intros x Hx; rewrite Forall_forall in Iargs; auto. }
   rewrite E; f_equal.
   destruct (keep (shape_action (shape c)) (Local a)); [|reflexivity].
   replace (k+n+increment (shape_action (shape c)) (Local a)) with ((k+increment (shape_action (shape c)) (Local a))+n) by lia.
   apply IH.
Qed.

Definition fusion_amount (p q : ScopeAction ScopeAxis) a :=
 bit (keep q (Local a))*increment p (Local a).
Definition fusion_shift (p q : ScopeAction ScopeAxis) M :=
 lift Stage (fusion_amount p q Stage) (increment q (Local Stage))
    (lift Term (fusion_amount p q Term) (increment q (Local Term)) M).
Definition fusion_shift_coord p q h :=
 lift_coord Stage (fusion_amount p q Stage) (increment q (Local Stage))
      (lift_coord Term (fusion_amount p q Term) (increment q (Local Term)) h).
Definition fusion_shift_ref p q a v :=
 lift_ref (fusion_amount p q a) (increment q (Local a)) v.

Lemma fusion_shift_leaf p q h :
 fusion_shift p q (Node [] h)=Node [] (fusion_shift_coord p q h).
Proof. reflexivity. Qed.
Lemma fusion_shift_ref_coord p q h a v :
 coord_ref h=Some (a,v) ->
 coord_ref (fusion_shift_coord p q h)=Some (a,fusion_shift_ref p q a v).
Proof.
 destruct h as [u [[i|w] off]|w]; cbn [coord_ref base]; intro H; inversion H; subst; reflexivity.
Qed.
Lemma fusion_shift_const p q h :
 coord_ref h=None -> fusion_shift_coord p q h=h.
Proof. destruct h as [u [[i|w] off]|w]; cbn [coord_ref base]; intro H; try discriminate; reflexivity. Qed.

Lemma fusion_shift_prepend p q c M :
 fusion_shift p q (c |>> M)=
 with_args (map (fusion_shift p q) (args c)) c |>>
 fusion_shift p (compose_action (shape_action (shape c)) q) M.
Proof.
 unfold fusion_shift. rewrite !lift_prepend_native; cbn [with_args args shape]; rewrite map_map.
 f_equal.
 unfold fusion_amount; cbn [compose_action keep increment].
 destruct (keep (shape_action (shape c)) (Local Stage)) eqn:Ks,
   (keep (shape_action (shape c)) (Local Term)) eqn:Kt; cbn [bit andb].
 all: rewrite ?Nat.mul_1_l,?Nat.mul_0_l,?Nat.add_0_r.
 all: try rewrite (boundary_lift_zero Stage); try rewrite (boundary_lift_zero Term).
 all: repeat match goal with |- context [increment ?q ?a + increment (shape_action ?sh) ?a] =>
      replace (increment q a+increment (shape_action sh) a) with (increment (shape_action sh) a+increment q a) by lia end.
 all: reflexivity.
Qed.

Lemma fusion_shift_lift_image p q a (u:AssignmentImage a) :
 fusion_shift p q (lift_image a (image_as_tm a u) (path_depth q))=
 lift_image a (image_as_tm a u) (path_depth (compose_action q p)).
Proof.
 destruct a.
 - unfold fusion_shift,lift_image,path_depth; cbn [image_as_tm fst snd compose_action increment].
   assert (E:lift Term (fusion_amount p q Term) (increment q (Local Term))
              (lift Stage (increment q (Local Stage)) 0 (stage u)) =
              lift Stage (increment q (Local Stage)) 0 (stage u)) by reflexivity.
   rewrite E. apply (fusion_lift_add (stage u) Stage (fusion_amount p q Stage) (increment q (Local Stage)) 0).
 - unfold fusion_shift,lift_image,path_depth; cbn [image_as_tm fst snd compose_action increment].
   rewrite (native_lift_comm_distinct _ Term Stage) by discriminate.
   pose proof (fusion_lift_add u Term (fusion_amount p q Term) (increment q (Local Term)) 0) as E; cbn [Nat.add] in E; rewrite E.
   pose proof (fusion_lift_add (lift Term (increment q (Local Term)+fusion_amount p q Term) 0 u) Stage (fusion_amount p q Stage) (increment q (Local Stage)) 0) as E'; cbn [Nat.add] in E'; rewrite E'.
   reflexivity.
Qed.

Lemma fusion_shift_ref_absent p q a v :
 entrance q a v=None -> fusion_shift_ref p q a v=v.
Proof.
 destruct v as [x|i]; [reflexivity|].
 unfold entrance,fusion_shift_ref,fusion_amount,lift_ref.
 destruct (keep q (Local a)) eqn:K; cbn [andb bit].
 - destruct (increment q (Local a)<=?i)%nat; try discriminate; reflexivity.
 - cbn [Nat.mul]. destruct (increment q (Local a)<=?i)%nat; [now rewrite Nat.add_0_r|reflexivity].
Qed.
Lemma fusion_shift_coord_absent p q h a v :
 coord_ref h=Some (a,v) -> entrance q a v=None -> fusion_shift_coord p q h=h.
Proof.
 destruct h as [u [[i|w] off]|w]; cbn [coord_ref base]; intros E H;
 inversion E; subst;
 unfold fusion_shift_coord; cbn [lift_coord]; unfold lift_stage; cbn [base offset].
 - fold (fusion_shift_ref p q Stage v); now rewrite fusion_shift_ref_absent by exact H.
 - fold (fusion_shift_ref p q Term v); now rewrite fusion_shift_ref_absent by exact H.
Qed.
Lemma fusion_entrance_absent p q a v :
 entrance q a v=None -> entrance (compose_action q p) a (fusion_shift_ref p q a v)=None.
Proof.
 intro H; rewrite fusion_shift_ref_absent by exact H.
 destruct v as [x|i]; unfold entrance in *; cbn [compose_action keep increment].
 - destruct (keep q (Free a)); [discriminate|reflexivity].
 - destruct (keep q (Local a)) eqn:K; cbn [andb bit] in *; [|reflexivity].
   destruct (increment q (Local a)<=?i)%nat eqn:E; try discriminate.
   destruct (keep p (Local a)); [|reflexivity].
   apply Nat.leb_gt in E.
   assert (F:(increment q (Local a)+1*increment p (Local a)<=?i)%nat=false) by (apply Nat.leb_gt; lia).
   now rewrite F.
Qed.
Lemma fusion_entrance_kept p q a v w :
 entrance q a v=Some w -> keep p (reference_grade a w)=true ->
 entrance (compose_action q p) a (fusion_shift_ref p q a v)=Some w.
Proof.
 destruct v as [x|i]; unfold entrance.
 - destruct (keep q (Free a)) eqn:K; try discriminate. intros E H; inversion E; subst.
   cbn [fusion_shift_ref lift_ref reference_grade compose_action keep].
   cbn [reference_grade] in H; now rewrite K,H.
 - destruct (keep q (Local a)) eqn:K; cbn [andb]; try discriminate.
   destruct (increment q (Local a)<=?i)%nat eqn:E; try discriminate.
   intros H G; inversion H; subst. cbn [reference_grade] in G.
   unfold fusion_shift_ref, fusion_amount; cbn [lift_ref compose_action keep increment].
   rewrite E,K,G; cbn [bit andb].
   assert (F:(increment q (Local a)+1*increment p (Local a)<=?i+1*increment p (Local a))%nat=true) by (apply Nat.leb_le; apply Nat.leb_le in E; lia).
   rewrite F. f_equal; f_equal; lia.
Qed.

Lemma fusion_entrance_keep_principal p q g x a v w :
 grade_path_ok p -> grade_path_ok q -> keep p g=true ->
 ref_scoped a (run_action q (grade_depth g x)) v=true ->
 entrance q a v=Some w -> keep p (reference_grade a w)=true.
Proof.
 intros HP HQ Hg Hv He. destruct (grade_entrance_sound _ _ _ _ _ HQ Hv He) as [Hw _].
 destruct (grade_depth_below _ _ _ _ Hw) as [Hle _].
 destruct HP as [HP _]; eapply HP; eauto.
Qed.
Lemma fusion_splice_term v M : splice (TermCoord v) M=Some M.
Proof. destruct M; reflexivity. Qed.
Lemma fusion_shift_splice p q h a v (u:AssignmentImage a) :
 coord_ref h=Some (a,v) ->
 option_map (fusion_shift p q) (splice h (lift_image a (image_as_tm a u) (path_depth q))) =
 splice (fusion_shift_coord p q h)
        (lift_image a (image_as_tm a u) (path_depth (compose_action q p))).
Proof.
 intro H. rewrite <- fusion_shift_lift_image.
 destruct h as [use [[n|w] off]|w]; cbn [coord_ref base] in H; inversion H; subst.
 - destruct use,u as [[n|[x|i]] k]; reflexivity.
 - unfold fusion_shift_coord; cbn [lift_coord]; rewrite !fusion_splice_term; reflexivity.
Qed.

Lemma fusion_leaf_natural sigma p q g x h b :
 grade_path_ok p -> grade_path_ok q -> keep p g=true ->
 coord_scoped b (run_action q (grade_depth g x)) h=true ->
 boundary_leaf (assignment_boundary sigma) (compose_action q p) (fusion_shift_coord p q h) =
 option_map (fusion_shift p q) (boundary_leaf (assignment_boundary sigma) q h).
Proof.
 intros HP HQ Hg Hs.
 destruct (coord_ref h) as [[a v]|] eqn:E.
 - pose proof (fusion_shift_ref_coord p q h a v E) as ER.
   unfold boundary_leaf. rewrite E,ER.
   destruct (entrance q a v) as [w|] eqn:Hw.
   + pose proof (coord_reference_scoped _ _ _ _ _ E Hs) as HV.
     pose proof (fusion_entrance_keep_principal _ _ _ _ _ _ _ HP HQ Hg HV Hw) as HK.
     rewrite (fusion_entrance_kept _ _ _ _ _ Hw HK); cbn [assignment_boundary].
     symmetry; now apply fusion_shift_splice with (v:=v).
   + rewrite (fusion_entrance_absent _ _ _ _ Hw), (fusion_shift_coord_absent _ _ _ _ _ E Hw).
     cbn [option_map]. rewrite fusion_shift_leaf, (fusion_shift_coord_absent _ _ _ _ _ E Hw); reflexivity.
 - rewrite (fusion_shift_const _ _ _ E). unfold boundary_leaf; rewrite E.
   cbn [option_map]; rewrite fusion_shift_leaf,fusion_shift_const by exact E; reflexivity.
Qed.

Theorem fusion_shift_natural M : forall sigma p q g x b,
 grade_path_ok p -> grade_path_ok q -> keep p g=true ->
 scoped b (run_action q (grade_depth g x)) M=true ->
 fusion_edit sigma (compose_action q p) (fusion_shift p q M) =
 option_map (fusion_shift p q) (fusion_edit sigma q M).
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros sigma p q g x b HP HQ Hg HS.
 - rewrite fusion_shift_leaf. exact (fusion_leaf_natural _ _ _ _ _ _ _ HP HQ Hg HS).
 - destruct b; [rewrite comprehension_scoped_stage_cell in HS; discriminate|].
   rewrite scoped_prepend in HS; apply andb_true_iff in HS as [Hc HM]; apply andb_true_iff in Hc as [Ha Hxs].
   rewrite fusion_shift_prepend,!fusion_edit_prepend. cbn [with_args shape args].
   assert (Eargs:map_opt (fusion_edit sigma (compose_action q p)) (map (fusion_shift p q) (args c)) =
       option_map (map (fusion_shift p q)) (map_opt (fusion_edit sigma q) (args c))).
   { clear Ha. induction Iargs as [|u us Hu Hus IHus]; [reflexivity|].
     cbn [forallb] in Hxs. apply andb_true_iff in Hxs as [Hx Hxs].
     cbn [map map_opt]; rewrite (Hu _ _ _ _ _ _ HP HQ Hg Hx), (IHus Hxs).
     now destruct (fusion_edit sigma q u), (map_opt (fusion_edit sigma q) us). }
   rewrite Eargs; destruct (map_opt (fusion_edit sigma q) (args c)) as [xs|]; cbn [option_map bind_opt]; [|reflexivity].
   set (q':=compose_action (shape_action (shape c)) q).
   assert (HQ':grade_path_ok q') by (unfold q'; apply grade_path_compose; auto using grade_shape_path).
   apply grade_path_scope_compose in HM.
   rewrite (fusion_edit_path_eq sigma _ _ (compose_action q' p)) by apply fusion_assoc.
   rewrite (IH sigma p q' g x Term HP HQ' Hg HM).
   destruct (fusion_edit sigma q' M) as [U|]; cbn [option_map]; [|reflexivity].
   rewrite fusion_shift_prepend; reflexivity.
Qed.

Lemma fusion_shift_identity p a (u:AssignmentImage a) :
 fusion_shift p identity_action (image_as_tm a u)=lift_image a (image_as_tm a u) (path_depth p).
Proof.
 unfold fusion_shift,fusion_amount,lift_image,path_depth; cbn [identity_action keep increment bit fst snd].
 rewrite !Nat.mul_1_l. destruct a; reflexivity.
Qed.
Lemma assignment_apply_fusion_raw rho M U :
 assignment_apply rho M=Some U ->
 fusion_edit rho identity_action M=Some U.
Proof.
 unfold assignment_apply,boundary_apply,checked. rewrite <- fusion_edit_exact.
 destruct (fusion_edit rho identity_action M) as [N|]; cbn [bind_opt]; [|discriminate].
 destruct (structuralb N); congruence.
Qed.
Lemma fusion_image_natural rho sigma p x y z a w :
 grade_path_ok p -> GradeScopedAssignment x y rho -> GradeScopedAssignment y z sigma ->
 ref_scoped a x w=true -> keep p (reference_grade a w)=true ->
 fusion_edit sigma p (lift_image a (image_as_tm a (rho a w)) (path_depth p))=
 Some (lift_image a (image_as_tm a (assignment_compose rho sigma a w)) (path_depth p)).
Proof.
 intros HP HR HS Hx Hkeep.
 pose proof (HR _ _ Hx) as H.
 assert (H':scoped a (run_action identity_action (grade_depth (reference_grade a w) y))
                    (image_as_tm a (rho a w))=true).
 { eapply scoped_mono_native; [|exact H]; intro b; rewrite run_identity; lia. }
 pose proof (fusion_shift_natural _ sigma p identity_action _ _ _ HP grade_identity_path Hkeep H') as E.
 rewrite (fusion_edit_path_eq sigma _ _ p) in E by apply fusion_compose_identity.
 rewrite !fusion_shift_identity in E.
 destruct (grade_assignment_compose_image _ _ _ _ _ HR HS _ _ Hx) as [EC _].
 apply assignment_apply_fusion_raw in EC. rewrite EC in E; cbn [option_map] in E.
 rewrite fusion_shift_identity in E; exact E.
Qed.

Lemma fusion_stage_offset_splice sigma p h t v :
 coord_ref h=Some (Stage,v) ->
 bind_opt (splice h (stage t)) (fusion_edit sigma p) =
 bind_opt (fusion_edit sigma p (stage t)) (splice h).
Proof.
 destruct h as [use [[n|w] off]|w]; cbn [coord_ref base]; intro E; inversion E; subst.
 destruct use,t as [[n|w] k]; cbn [splice splice_coord stage base offset option_map bind_opt fusion_edit edit tape_para].
 all: unfold boundary_leaf; cbn [coord_ref base].
 all: try reflexivity.
 all: destruct (entrance p Stage w) as [u|]; [|reflexivity].
 all: cbn [assignment_boundary image_as_tm lift_image path_depth fst].
 all: destruct (sigma Stage u) as [s k']; destruct s as [l|s]; cbn [lift stage tape_para splice splice_coord lift_coord lift_stage offset base option_map bind_opt].
 all: replace (k' + (k + off)) with (k' + k + off) by lia; reflexivity.
Qed.

Lemma fusion_leaf_compose rho sigma p x y z h b :
 grade_path_ok p -> GradeScopedAssignment x y rho -> GradeScopedAssignment y z sigma ->
 coord_scoped b (run_action p x) h=true ->
 bind_opt (boundary_leaf (assignment_boundary rho) p h) (fusion_edit sigma p)=
 boundary_leaf (assignment_boundary (assignment_compose rho sigma)) p h.
Proof.
 intros HP HR HS Hh.
 unfold boundary_leaf at 1 2.
 destruct (coord_ref h) as [[a v]|] eqn:E; [|cbn [bind_opt fusion_edit edit tape_para]; unfold boundary_leaf; now rewrite E].
 destruct (entrance p a v) as [w|] eqn:Hw; [|cbn [bind_opt fusion_edit edit tape_para]; unfold boundary_leaf; now rewrite E,Hw].
 pose proof (coord_reference_scoped _ _ _ _ _ E Hh) as Hv.
 destruct (grade_entrance_sound _ _ _ _ _ HP Hv Hw) as [Hlive Hkeep].
 pose proof (fusion_image_natural rho sigma p x y z a w HP HR HS Hlive Hkeep) as EN.
 cbn [assignment_boundary].
 destruct a.
 - change (bind_opt (splice h (stage (lift_stage (increment p (Local Stage)) 0 (rho Stage w)))) (fusion_edit sigma p) =
    splice h (stage (lift_stage (increment p (Local Stage)) 0 (assignment_compose rho sigma Stage w)))).
   rewrite fusion_stage_offset_splice with (v:=v) by exact E.
   exact (f_equal (fun x=>bind_opt x (splice h)) EN).
 - destruct h as [use [[n|r] off]|r]; cbn [coord_ref base] in E; inversion E; subst.
   rewrite !fusion_splice_term; exact EN.
Qed.

Theorem fusion_edit_compose M : forall rho sigma p x y z b,
 grade_path_ok p -> GradeScopedAssignment x y rho -> GradeScopedAssignment y z sigma ->
 scoped b (run_action p x) M=true ->
 bind_opt (fusion_edit rho p M) (fusion_edit sigma p)=fusion_edit (assignment_compose rho sigma) p M.
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros rho sigma p x y z b HP HR HS HM.
 - exact (fusion_leaf_compose _ _ _ _ _ _ _ _ HP HR HS HM).
 - destruct b; [rewrite comprehension_scoped_stage_cell in HM; discriminate|].
   rewrite scoped_prepend in HM. apply andb_true_iff in HM as [Hc Hm]; apply andb_true_iff in Hc as [Ha Hxs].
   rewrite !fusion_edit_prepend.
   assert (Eargs: bind_opt (map_opt (fusion_edit rho p) (args c)) (map_opt (fusion_edit sigma p)) =
     map_opt (fusion_edit (assignment_compose rho sigma) p) (args c)).
   { apply map_opt_composition,Forall_forall. rewrite Forall_forall in Iargs.
     intros u Hu; apply forallb_forall with (x:=u) in Hxs; [|exact Hu].
     eapply Iargs; eauto. }
   rewrite <- Eargs.
   destruct (map_opt (fusion_edit rho p) (args c)) as [xs|]; cbn [bind_opt]; [|reflexivity].
   set (q:=compose_action (shape_action (shape c)) p).
   assert (HQ:grade_path_ok q) by (unfold q; apply grade_path_compose; auto using grade_shape_path).
   apply grade_path_scope_compose in Hm.
   pose proof (IH rho sigma q x y z Term HQ HR HS Hm) as E.
   destruct (fusion_edit rho q M) as [N|] eqn:EN; cbn [option_map bind_opt] in *.
   + rewrite fusion_edit_prepend; cbn [with_args args shape]; fold q.
     rewrite <- E; cbn [bind_opt].
     destruct (map_opt (fusion_edit sigma p) xs); destruct c; reflexivity.
   + rewrite <- E; now destruct (map_opt (fusion_edit sigma p) xs).
Qed.

Theorem grade_assignment_fusion x y z rho sigma b M :
 GradeScopedAssignment x y rho -> GradeScopedAssignment y z sigma -> scoped b x M=true ->
 bind_opt (assignment_apply rho M) (assignment_apply sigma)=
 assignment_apply (assignment_compose rho sigma) M.
Proof.
 intros HR HS Hm.
 assert (Hm':scoped b (run_action identity_action x) M=true).
 { eapply scoped_mono_native; [|exact Hm]; intro g; rewrite run_identity; lia. }
 pose proof (fusion_edit_compose M rho sigma identity_action x y z b grade_identity_path HR HS Hm') as E.
 destruct (grade_assignment_preserves_scope rho x y b M HR Hm) as [N [EN HN]].
 destruct (grade_assignment_preserves_scope sigma y z b N HS HN) as [U [EU HU]].
 destruct (grade_assignment_preserves_scope (assignment_compose rho sigma) x z b M
     (grade_assignment_compose_closed _ _ _ _ _ HR HS) Hm) as [V [EV HV]].
 rewrite EN; cbn [bind_opt]; rewrite EU,EV.
 apply assignment_apply_fusion_raw in EN,EU,EV.
 rewrite EN in E; cbn [bind_opt] in E. rewrite EU,EV in E; exact E.
Qed.

(** Grade-safe weakening and section assignments. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeMembership NativeComprehension NativeGradeScopedAssignment NativeTypingScope NativeCanonicityShapes.
Import Algebraic.
Definition identity_ref_grade (a:Axis) (v:Ref) := reference_grade a v.

Lemma reference_element_scoped a v x :
 ref_scoped a x v=true ->
 scoped a (grade_depth (reference_grade a v) x) (image_as_tm a (reference_element a v))=true.
Proof. exact (grade_scoped_identity x a v). Qed.
Lemma grade_weak_ref a b v x :
 ref_scoped b x v=true ->
 ref_scoped b (add_depth a 1 x) (if axis_eqb a b then weaken_ref v else v)=true.
Proof.
 destruct a,b,v; cbn [ref_scoped add_depth scope_axis_eqb axis_eqb weaken_ref];
 try tauto; intros H; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.
Lemma grade_weak_ref_grade a b v :
 reference_grade b (if axis_eqb a b then weaken_ref v else v)=reference_grade b v.
Proof. destruct a,b,v; reflexivity. Qed.
Theorem grade_assignment_weakening x a :
 GradeScopedAssignment x (add_depth a 1 x) (assignment_forget a assignment_identity).
Proof.
 intros b v H.
 unfold assignment_forget.
 rewrite <- (grade_weak_ref_grade a b v).
 apply reference_element_scoped; now apply grade_weak_ref.
Qed.
Theorem grade_assignment_forget x y a rho :
 GradeScopedAssignment (add_depth a 1 x) y rho ->
 GradeScopedAssignment x y (assignment_forget a rho).
Proof.
 intros H b v E. unfold assignment_forget.
 rewrite <- (grade_weak_ref_grade a b v).
 apply H; now apply grade_weak_ref.
Qed.
Lemma stage_grade_principal x (s:StageExpr) :
 scoped Stage x (stage s)=true ->
 scoped Stage (grade_depth (Local Stage) x) (stage s)=true.
Proof. destruct s as [[n|[v|i]] k]; intro H; exact H. Qed.
Lemma local_image_grade a x (u:AssignmentImage a) :
 scoped a x (image_as_tm a u)=true ->
 scoped a (grade_depth (Local a) x) (image_as_tm a u)=true.
Proof.
 destruct a.
 - apply stage_grade_principal.
 - intro H; eapply scoped_mono_native; [|exact H].
   intro b; destruct b as [[]|[]]; reflexivity.
Qed.
Theorem grade_assignment_extend x y a rho (u:AssignmentImage a) :
 GradeScopedAssignment x y rho ->
 scoped a (grade_depth (Local a) y) (image_as_tm a u)=true ->
 GradeScopedAssignment (add_depth a 1 x) y (assignment_extend a rho u).
Proof.
 intros H Hu b v E; destruct a,b,v as [v|[|i]];
 cbn [assignment_extend extend_ref reference_grade add_depth scope_axis_eqb axis_eqb ref_scoped] in *;
 try exact Hu;
 try (apply H; exact E).
 all: apply H; cbn [ref_scoped]; apply Nat.ltb_lt in E; apply Nat.ltb_lt; lia.
Qed.
Theorem grade_assignment_section x a (u:AssignmentImage a) :
 scoped a x (image_as_tm a u)=true ->
 GradeScopedAssignment (add_depth a 1 x) x (assignment_extend a assignment_identity u).
Proof. intro H; apply grade_assignment_extend; auto using grade_scoped_identity,local_image_grade. Qed.

(** Useful exchange: reindexing by an arbitrary grade-safe assignment and
    then lifting equals one composed assignment. The dual section exchange
    is the analogous checked substitution. *)
Theorem grade_assignment_lift_exchange x y rho a b M :
 GradeScopedAssignment x y rho -> scoped b x M=true ->
 assignment_apply (assignment_compose rho (assignment_forget a assignment_identity)) M =
 option_map (lift a 1 0) (assignment_apply rho M).
Proof.
 intros HR HM.
 rewrite <- (grade_assignment_fusion x y (add_depth a 1 y) rho
    (assignment_forget a assignment_identity) b M HR (grade_assignment_weakening y a) HM).
 destruct (grade_assignment_preserves_scope rho x y b M HR HM) as [U [E HU]].
 rewrite E; cbn [option_map bind_opt].
 apply assignment_forget_identity_lift; eapply comprehension_scoped_structural; exact HU.
Qed.
Theorem grade_assignment_sub_exchange x y rho a (u:AssignmentImage a) b M :
 GradeScopedAssignment x (add_depth a 1 y) rho ->
 scoped a y (image_as_tm a u)=true -> scoped b x M=true ->
 assignment_apply (assignment_compose rho (assignment_extend a assignment_identity u)) M =
 bind_opt (assignment_apply rho M) (sub a (image_as_tm a u) 0).
Proof.
 intros HR HU HM.
 rewrite <- (grade_assignment_fusion x (add_depth a 1 y) y rho
    (assignment_extend a assignment_identity u) b M HR (grade_assignment_section y a u HU) HM).
 destruct (assignment_apply rho M); cbn [bind_opt]; [apply assignment_extend_identity_sub|reflexivity].
Qed.

(** Exact assignment presentation of arbitrary simultaneous stage/term
    cutoffs. The inserted image is first lifted by the entrance cutoffs. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary NativeComprehension NativeGradeScopedAssignment NativeMembership NativeLiftAlgebra NativeTypingScope.
Import ListNotations Algebraic.
Definition cut_ref {A} (variable:Ref->A) (u:A) (k:nat) (v:Ref) : A :=
 match v with
 | FVar _=>variable v
 | BVar i=>if i <? k then variable v else if i =? k then u else variable (BVar (i-1))
 end.
Definition cutoff_image a (u:AssignmentImage a) ds dt : AssignmentImage a :=
 match a as b return AssignmentImage b -> AssignmentImage b with
 | Stage=>fun s=>lift_stage ds 0 s
 | Term=>fun t=>lift_image Term t (ds,dt)
 end u.
Definition cutoff_assignment a (u:AssignmentImage a) ds dt : Assignment :=
 match a as b return AssignmentImage b -> Assignment with
 | Stage=>fun s b=>match b as c return Ref->AssignmentImage c with
   | Stage=>cut_ref (reference_element Stage) (cutoff_image Stage s ds dt) ds
   | Term=>reference_element Term end
 | Term=>fun t b=>match b as c return Ref->AssignmentImage c with
   | Stage=>reference_element Stage
   | Term=>cut_ref (reference_element Term) (cutoff_image Term t ds dt) dt end
 end u.
Lemma cutoff_image_exact a (u:AssignmentImage a) ds dt :
 image_as_tm a (cutoff_image a u ds dt)=lift_image a (image_as_tm a u) (ds,dt).
Proof. destruct a; reflexivity. Qed.
Lemma cutoff_ref_lift_add_same m n k v :
 lift_ref m k (lift_ref n k v)=lift_ref (n+m) k v.
Proof. destruct v as [x|i]; [reflexivity|]. unfold lift_ref.
 destruct (k<=?i)%nat eqn:E; [apply Nat.leb_le in E|now rewrite E].
 assert (H:(k<=?i+n)%nat=true) by (apply Nat.leb_le; lia).
 rewrite H; f_equal; lia.
Qed.
Lemma cutoff_coord_lift_add_same a m n k h :
 lift_coord a m k (lift_coord a n k h)=lift_coord a (n+m) k h.
Proof. destruct a,h as [use [[i|v] off]|v]; try reflexivity;
 unfold lift_coord,lift_stage; cbn [base offset]; now rewrite cutoff_ref_lift_add_same.
Qed.
Lemma cutoff_lift_add_same M : forall a m n k,
 lift a m k (lift a n k M)=lift a (n+m) k M.
Proof.
 induction M as [h|c M Iargs IH] using tape_ind; intros a m n k.
 - change (Node [] (lift_coord a m k (lift_coord a n k h))=Node [] (lift_coord a (n+m) k h)).
   now rewrite cutoff_coord_lift_add_same.
 - rewrite !lift_prepend_native; cbn [with_args args shape]; rewrite map_map.
   assert (E:map (fun u=>lift a m k (lift a n k u)) (args c)=map (lift a (n+m) k) (args c)).
   { apply map_ext_in; intros x Hx; rewrite Forall_forall in Iargs; auto. }
   rewrite E; f_equal.
   destruct (keep (shape_action (shape c)) (Local a)); [apply IH|reflexivity].
Qed.
Lemma cutoff_lift_image_add a (u:AssignmentImage a) ds dt p :
 grade_path_ok p -> keep p (Local a)=true ->
 lift_image a (image_as_tm a (cutoff_image a u ds dt)) (path_depth p)=
 lift_image a (image_as_tm a u) (path_depth (compose_action p (initial_cut ds dt))).
Proof.
 intros [Hdown _] HK; rewrite cutoff_image_exact.
 destruct a.
 - unfold lift_image,path_depth; cbn [fst compose_action increment initial_cut].
   rewrite cutoff_lift_add_same,HK; cbn [bit]; f_equal; lia.
 - assert (Hs:keep p (Local Stage)=true) by exact (Hdown (Local Stage) (Local Term) eq_refl HK).
   unfold lift_image,path_depth; cbn [fst snd compose_action increment initial_cut].
   rewrite HK,Hs; cbn [bit].
   rewrite (native_lift_comm_distinct _ Term Stage) by discriminate.
   rewrite !cutoff_lift_add_same.
   replace (ds+increment p (Local Stage)) with (increment p (Local Stage)+1*ds) by lia.
   replace (dt+increment p (Local Term)) with (increment p (Local Term)+1*dt) by lia.
   reflexivity.
Qed.
Lemma cutoff_keep p ds dt g :
 keep (compose_action p (initial_cut ds dt)) g=keep p g.
Proof. cbn [compose_action keep initial_cut]; now rewrite andb_true_r. Qed.
Lemma cutoff_increment p ds dt a :
 keep p (Local a)=true ->
 increment (compose_action p (initial_cut ds dt)) (Local a)=
 increment p (Local a)+(if axis_eqb a Stage then ds else dt).
Proof. intro H; destruct a; cbn [compose_action increment initial_cut axis_eqb]; rewrite H; cbn [bit]; lia. Qed.
Lemma cutoff_grade_image_other a b (u:AssignmentImage a) ds dt v :
 a<>b -> cutoff_assignment a u ds dt b v=reference_element b v.
Proof. destruct a,b; intros; try contradiction; reflexivity. Qed.
Lemma cutoff_grade_image_free a b (u:AssignmentImage a) ds dt x :
 cutoff_assignment a u ds dt b (FVar x)=reference_element b (FVar x).
Proof. destruct a,b; reflexivity. Qed.
Lemma cutoff_grade_image_bound a (u:AssignmentImage a) ds dt i :
 cutoff_assignment a u ds dt a (BVar i) =
 cut_ref (reference_element a) (cutoff_image a u ds dt) (if axis_eqb a Stage then ds else dt) (BVar i).
Proof. destruct a; reflexivity. Qed.

Lemma cutoff_identity_splice p h a v w :
 coord_ref h=Some (a,v) -> entrance p a v=Some w ->
 splice h (lift_image a (image_as_tm a (reference_element a w)) (path_depth p))=Some (Node nil h).
Proof.
 intros E H.
 change (splice h (lift_image a (image_as_tm a (assignment_identity a w)) (path_depth p))=Some (Node nil h)).
 rewrite assignment_identity_lift_image,(entrance_inverts _ _ _ _ H).
 now apply assignment_identity_splice.
Qed.
Lemma cutoff_rename_splice p h a v i :
 coord_ref h=Some (a,v) ->
 splice h (lift_image a (image_as_tm a (reference_element a (BVar i))) (path_depth p))=
 Some (Node nil (coord_rename h (BVar (i+increment p (Local a))))).
Proof.
 intro H; change (splice h (lift_image a (image_as_tm a (assignment_identity a (BVar i))) (path_depth p))=Some (Node nil (coord_rename h (BVar (i+increment p (Local a)))))).
 rewrite assignment_identity_lift_image; now apply assignment_identity_splice_rename with (v:=v).
Qed.

Lemma cutoff_boundary_leaf a (u:AssignmentImage a) ds dt p h :
 grade_path_ok p ->
 boundary_leaf (assignment_boundary (cutoff_assignment a u ds dt)) p h =
 boundary_leaf (local_change a (sub_change (image_as_tm a u))) (compose_action p (initial_cut ds dt)) h.
Proof.
 intro HP; unfold boundary_leaf.
 destruct (coord_ref h) as [[b v]|] eqn:E; [|reflexivity].
 destruct v as [x|i].
 - cbn [entrance]; rewrite cutoff_keep.
   destruct (keep p (Free b)) eqn:K; [|reflexivity].
   cbn [assignment_boundary local_change]; rewrite cutoff_grade_image_free.
   eapply cutoff_identity_splice; [exact E|cbn [entrance]; now rewrite K].
 - destruct (axis_eqb a b) eqn:AB.
   + assert (EQ:a=b) by (destruct a,b; try discriminate; reflexivity); subst b.
     set (k:=if axis_eqb a Stage then ds else dt).
     destruct (keep p (Local a)) eqn:K.
     * cbn [entrance]; rewrite cutoff_keep,K,(cutoff_increment p ds dt a K); fold k; cbn [andb].
       destruct (increment p (Local a)<=?i)%nat eqn:L.
       -- cbn [assignment_boundary]; rewrite cutoff_grade_image_bound; fold k; cbn [cut_ref].
          apply Nat.leb_le in L.
          destruct (i-increment p (Local a) <? k)%nat eqn:W.
          ++ apply Nat.ltb_lt in W.
             assert (F:(increment p (Local a)+k<=?i)%nat=false) by (apply Nat.leb_gt; lia).
             rewrite F. eapply cutoff_identity_splice; [exact E|].
             cbn [entrance]; rewrite K; cbn [andb]; assert (L':(increment p (Local a)<=?i)%nat=true) by (apply Nat.leb_le; exact L); now rewrite L'.
          ++ apply Nat.ltb_ge in W.
             assert (F:(increment p (Local a)+k<=?i)%nat=true) by (apply Nat.leb_le; lia).
             rewrite F.
             destruct (i-increment p (Local a)=? k)%nat eqn:Z.
             ** apply Nat.eqb_eq in Z. replace (i-(increment p (Local a)+k)) with 0 by lia.
                cbn [local_change sub_change]; rewrite AB; rewrite cutoff_lift_image_add by assumption; reflexivity.
             ** apply Nat.eqb_neq in Z.
                destruct (i-(increment p (Local a)+k)) as [|j] eqn:D; [lia|].
                cbn [local_change sub_change at_occurrence]; rewrite AB.
                rewrite cutoff_rename_splice with (v:=BVar i) by exact E.
                cbn [at_occurrence]; rewrite (cutoff_increment p ds dt a K); fold k; replace (i-increment p (Local a)-1+increment p (Local a)) with (j+(increment p (Local a)+k)) by lia; reflexivity.
       -- apply Nat.leb_gt in L.
          assert (F:(increment p (Local a)+k<=?i)%nat=false) by (apply Nat.leb_gt; lia).
          now rewrite F.
     * cbn [entrance]; now rewrite cutoff_keep,K.
   + assert (NE:a<>b) by (intros ->; destruct b; discriminate).
     cbn [entrance]; rewrite cutoff_keep.
     destruct (keep p (Local b)) eqn:K; cbn [andb]; [|reflexivity].
     destruct (increment (compose_action p (initial_cut ds dt)) (Local b)<=?i)%nat;
       cbn [local_change]; rewrite ?AB;
       destruct (increment p (Local b)<=?i)%nat eqn:L; [|reflexivity| |reflexivity];
       cbn [assignment_boundary]; rewrite cutoff_grade_image_other by exact NE;
       eapply cutoff_identity_splice; [exact E|cbn [entrance]; now rewrite K; cbn [andb]; rewrite L|
                                      exact E|cbn [entrance]; now rewrite K; cbn [andb]; rewrite L].
Qed.

Lemma cutoff_leaf_path_eq rho p q h :
 fusion_path_eq p q -> boundary_leaf rho p h=boundary_leaf rho q h.
Proof.
 intros [K I]; unfold boundary_leaf,entrance,path_depth,at_occurrence.
 destruct (coord_ref h) as [[a v]|]; [|reflexivity].
 destruct v; now rewrite K,?I.
Qed.
Lemma cutoff_path_trans p q r :
 fusion_path_eq p q -> fusion_path_eq q r -> fusion_path_eq p r.
Proof. intros [K I] [K' I']; split; intro b; [now rewrite K,K'|now rewrite I,I']. Qed.
Definition cutoff_path ds dt (p q:ScopeAction ScopeAxis) :=
 grade_path_ok p /\ fusion_path_eq q (compose_action p (initial_cut ds dt)).
Lemma cutoff_advance_path ds dt sh p q :
 cutoff_path ds dt p q ->
 opt_related (cutoff_path ds dt) (boundary_advance all_axes sh p) (boundary_advance all_axes sh q).
Proof.
 intros [HP E]. destruct E as [K I].
 assert (H:forall g, keep (compose_action (shape_action sh) p) g=
                    keep (compose_action (shape_action sh) q) g).
 { intro g; cbn [compose_action keep]; rewrite K,cutoff_keep; reflexivity. }
 unfold boundary_advance,all_axes; cbn [existsb]; rewrite !H.
 destruct (keep (compose_action (shape_action sh) q) (Free Stage) ||
  (keep (compose_action (shape_action sh) q) (Local Stage) ||
   (keep (compose_action (shape_action sh) q) (Free Term) ||
    (keep (compose_action (shape_action sh) q) (Local Term) || false)))); cbn [opt_related]; [|constructor].
 split; [apply grade_path_compose; auto using grade_shape_path|].
 eapply cutoff_path_trans with (q:=compose_action (shape_action sh) (compose_action p (initial_cut ds dt))); [apply fusion_compose_congr; split; assumption|apply fusion_assoc].
Qed.
Lemma cutoff_initial_path ds dt : cutoff_path ds dt identity_action (initial_cut ds dt).
Proof.
 split; [apply grade_identity_path|].
 destruct (fusion_compose_identity (initial_cut ds dt)) as [K I]; split; intros; symmetry; auto.
Qed.
Theorem cutoff_assignment_raw_exact a (u:AssignmentImage a) ds dt M :
 boundary_raw all_axes (assignment_boundary (cutoff_assignment a u ds dt)) identity_action M =
 boundary_sub_raw a (image_as_tm a u) ds dt M.
Proof.
 unfold boundary_sub_raw. rewrite <- boundary_local_support_exact.
 unfold boundary_raw.
 eapply edit_simulation with (R:=cutoff_path ds dt).
 - apply cutoff_advance_path.
 - intros p q h [HP E]; rewrite cutoff_boundary_leaf by exact HP.
   symmetry; now apply cutoff_leaf_path_eq.
 - apply cutoff_initial_path.
Qed.
Theorem cutoff_assignment_exact a (u:AssignmentImage a) ds dt M :
 assignment_apply (cutoff_assignment a u ds dt) M=sub_at a (image_as_tm a u) ds dt M.
Proof.
 unfold assignment_apply,boundary_apply; rewrite cutoff_assignment_raw_exact,boundary_sub_exact; reflexivity.
Qed.

Theorem grade_cutoff_assignment y a (u:AssignmentImage a) ds dt :
 (if axis_eqb a Stage then ds else dt)<=y (Local a) ->
 scoped a y (image_as_tm a (cutoff_image a u ds dt))=true ->
 GradeScopedAssignment (add_depth a 1 y) y (cutoff_assignment a u ds dt).
Proof.
 intros Hk Hu b v Hv.
 destruct v as [x|i].
 - rewrite cutoff_grade_image_free. apply reference_element_scoped.
   destruct a,b; exact Hv.
 - destruct (axis_eqb a b) eqn:K.
   + assert (a=b) by (destruct a,b; try discriminate; reflexivity); subst b.
     rewrite cutoff_grade_image_bound.
     set (k:=if axis_eqb a Stage then ds else dt) in *.
     cbn [cut_ref].
     assert (Hb:(i < y (Local a)+1)%nat).
     { apply Nat.ltb_lt. destruct a; exact Hv. }
     destruct (i <? k)%nat eqn:E.
     * apply reference_element_scoped. cbn [ref_scoped]; apply Nat.ltb_lt. apply Nat.ltb_lt in E; lia.
     * destruct (i =? k)%nat eqn:F.
       -- apply local_image_grade; exact Hu.
       -- cbn [reference_grade]; apply (reference_element_scoped a (BVar (i-1)) y). cbn [ref_scoped]; apply Nat.ltb_lt.
          apply Nat.ltb_ge in E; apply Nat.eqb_neq in F; lia.
   + assert (a<>b) by (intros ->; destruct b; discriminate).
     rewrite cutoff_grade_image_other by exact H. apply reference_element_scoped.
     destruct a,b; try contradiction; exact Hv.
Qed.

Lemma assignment_ref_at_identity a v :
 entrance identity_action a v=Some v.
Proof. destruct v; cbn [entrance identity_action keep increment andb]; now rewrite ?Nat.sub_0_r. Qed.
Lemma assignment_apply_reference rho a v :
 structuralb (image_as_tm a (rho a v))=true ->
 assignment_apply rho (image_as_tm a (reference_element a v))=
 Some (image_as_tm a (rho a v)).
Proof.
 intro HS. unfold assignment_apply,boundary_apply. rewrite <- fusion_edit_exact.
 assert (E:fusion_edit rho identity_action (image_as_tm a (reference_element a v))=
   Some (image_as_tm a (rho a v))).
 { destruct a.
   - change (boundary_leaf (assignment_boundary rho) identity_action
       (StageCoord Atom (mkStage (StageVar v) 0))=Some (stage (rho Stage v))).
     unfold boundary_leaf; cbn [coord_ref base]; rewrite assignment_ref_at_identity.
     cbn [assignment_boundary image_as_tm]; unfold lift_image,path_depth; cbn [identity_action increment fst].
     rewrite boundary_lift_zero. destruct (rho Stage v); cbn [image_as_tm splice stage splice_coord base offset option_map]; now rewrite Nat.add_0_r.
   - change (boundary_leaf (assignment_boundary rho) identity_action
       (TermCoord v)=Some (rho Term v)).
     unfold boundary_leaf; cbn [coord_ref base]; rewrite assignment_ref_at_identity.
     cbn [assignment_boundary image_as_tm]; unfold lift_image,path_depth; cbn [identity_action increment fst snd].
     rewrite !boundary_lift_zero. apply fusion_splice_term. }
 rewrite E; unfold checked; cbn [bind_opt]; now rewrite HS.
Qed.
Lemma assignment_compose_image_exact rho sigma a v (w:AssignmentImage a) :
 assignment_apply sigma (image_as_tm a (rho a v))=Some (image_as_tm a w) ->
 assignment_compose rho sigma a v=w.
Proof. intro H; destruct a; cbn [assignment_compose] in *; rewrite H; reflexivity. Qed.
Lemma image_as_tm_inj a (u v:AssignmentImage a) :
 image_as_tm a u=image_as_tm a v -> u=v.
Proof. destruct a; cbn [image_as_tm]; intro H; [unfold stage in H; now inversion H|exact H]. Qed.
Lemma assignment_composition_image_agree rho sigma rho' sigma' :
 (forall a v, exists u:AssignmentImage a,
   assignment_apply sigma (image_as_tm a (rho a v))=Some (image_as_tm a u) /\
   assignment_apply sigma' (image_as_tm a (rho' a v))=Some (image_as_tm a u)) ->
 assignment_eq (assignment_compose rho sigma) (assignment_compose rho' sigma').
Proof.
 intros H a v; destruct (H a v) as [u [E F]].
 rewrite (assignment_compose_image_exact _ _ _ _ _ E),(assignment_compose_image_exact _ _ _ _ _ F); reflexivity.
Qed.
Lemma cutoff_image_structural a (u:AssignmentImage a) ds dt :
 structuralb (image_as_tm a u)=true ->
 structuralb (image_as_tm a (cutoff_image a u ds dt))=true.
Proof. intro H; rewrite cutoff_image_exact. destruct a; cbn [lift_image fst snd]; auto using comprehension_lift_structural. Qed.
Lemma cutoff_assignment_structural a (u:AssignmentImage a) ds dt :
 structuralb (image_as_tm a u)=true -> forall b v,
 structuralb (image_as_tm b (cutoff_assignment a u ds dt b v))=true.
Proof.
 intros H b v; destruct a,b,v; cbn [cutoff_assignment cut_ref]; try reflexivity.
 destruct (i <? dt), (i =? dt); try reflexivity; now apply cutoff_image_structural.
Qed.
Lemma section_assignment_structural a (u:AssignmentImage a) :
 structuralb (image_as_tm a u)=true -> forall b v,
 structuralb (image_as_tm b (assignment_extend a assignment_identity u b v))=true.
Proof. intros H b v; destruct a,b,v as [x|[|i]]; try reflexivity; exact H. Qed.
Lemma cutoff_image_one_more a b (u:AssignmentImage a) ds dt :
 image_as_tm a (cutoff_image a u (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term))) =
 lift b 1 0 (image_as_tm a (cutoff_image a u ds dt)).
Proof.
 rewrite !cutoff_image_exact. destruct a,b; cbn [lift_image bit axis_eqb fst snd].
 - rewrite ?Nat.add_0_r. symmetry; now apply cutoff_lift_add_same.
 - rewrite ?Nat.add_0_r. reflexivity.
 - rewrite ?Nat.add_0_r. symmetry; now apply cutoff_lift_add_same.
 - rewrite ?Nat.add_0_r. rewrite (native_lift_comm_distinct _ Term Stage) by discriminate.
   symmetry; now rewrite cutoff_lift_add_same.
Qed.
Lemma cutoff_section_cancel_image a b (u:AssignmentImage a) (r:AssignmentImage b) ds dt :
 structuralb (image_as_tm a u)=true ->
 assignment_apply (assignment_extend b assignment_identity r)
    (image_as_tm a (cutoff_image a u (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term))))=
 Some (image_as_tm a (cutoff_image a u ds dt)).
Proof.
 intro H; rewrite cutoff_image_one_more,assignment_extend_identity_sub.
 apply native_sub_lift_cancel_direct; now apply cutoff_image_structural.
Qed.

Lemma assignment_compose_reference rho sigma a v w :
 rho a v=reference_element a w ->
 structuralb (image_as_tm a (sigma a w))=true ->
 assignment_compose rho sigma a v=sigma a w.
Proof.
 intros E H; eapply assignment_compose_image_exact; rewrite E; now apply assignment_apply_reference.
Qed.

Lemma cutoff_beta_newest a b (p:AssignmentImage a) (q Q:AssignmentImage b) ds dt :
 structuralb (image_as_tm b Q)=true ->
 assignment_apply (cutoff_assignment a p ds dt) (image_as_tm b q)=Some (image_as_tm b Q) ->
 assignment_compose (assignment_extend b assignment_identity q) (cutoff_assignment a p ds dt) b (BVar 0) =
 assignment_compose (cutoff_assignment a p (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term)))
    (assignment_extend b assignment_identity Q) b (BVar 0).
Proof.
 intros HQ E. transitivity Q.
 - eapply assignment_compose_image_exact. destruct b; exact E.
 - symmetry. erewrite assignment_compose_reference with (w:=BVar 0).
   + destruct b; reflexivity.
   + destruct a,b; cbn [cutoff_assignment cut_ref axis_eqb bit]; try reflexivity;
       try (replace (0 <? ds+1)%nat with true by (symmetry; apply Nat.ltb_lt; lia));
       try (replace (0 <? dt+1)%nat with true by (symmetry; apply Nat.ltb_lt; lia)); reflexivity.
   + now apply section_assignment_structural.
Qed.
Lemma cutoff_beta_same_bound a (p q Q:AssignmentImage a) ds dt i :
 structuralb (image_as_tm a p)=true -> structuralb (image_as_tm a Q)=true ->
 assignment_compose (assignment_extend a assignment_identity q) (cutoff_assignment a p ds dt) a (BVar (S i)) =
 assignment_compose (cutoff_assignment a p (ds+bit (axis_eqb a Stage)) (dt+bit (axis_eqb a Term)))
    (assignment_extend a assignment_identity Q) a (BVar (S i)).
Proof.
 intros Hp HQ.
 rewrite assignment_compose_reference with (w:=BVar i) by (first [destruct a; reflexivity|now apply cutoff_assignment_structural]).
 rewrite cutoff_grade_image_bound; cbn [cut_ref].
 set (k:=if axis_eqb a Stage then ds else dt).
 assert (Ek:(if axis_eqb a Stage then ds+bit (axis_eqb a Stage) else dt+bit (axis_eqb a Term))=S k) by (destruct a; cbn [k bit axis_eqb]; lia).
 assert (ER:cutoff_assignment a p (ds+bit (axis_eqb a Stage)) (dt+bit (axis_eqb a Term)) a (BVar (S i))=
    if i <? k then reference_element a (BVar (S i))
    else if i =? k then cutoff_image a p (ds+bit (axis_eqb a Stage)) (dt+bit (axis_eqb a Term))
    else reference_element a (BVar i)).
 { rewrite cutoff_grade_image_bound,Ek; cbn [cut_ref].
   replace (S i <? S k)%nat with (i <? k)%nat by reflexivity.
   replace (S i =? S k)%nat with (i =? k)%nat by reflexivity.
   replace (S i-1)%nat with i by lia; reflexivity. }
 destruct (i <? k)%nat eqn:E.
 - rewrite assignment_compose_reference with (w:=BVar (S i)) by (first [rewrite ER; reflexivity|now apply section_assignment_structural]).
   destruct a; reflexivity.
 - destruct (i =? k)%nat eqn:F.
   + symmetry; apply assignment_compose_image_exact. rewrite ER; now apply cutoff_section_cancel_image.
   + rewrite assignment_compose_reference with (w:=BVar i) by (first [rewrite ER; reflexivity|now apply section_assignment_structural]).
     apply Nat.ltb_ge in E; apply Nat.eqb_neq in F; destruct i; [lia|replace (S i-1)%nat with i by lia; destruct a; reflexivity].
Qed.
Lemma cutoff_beta_other_bound a b (p:AssignmentImage a) (q Q:AssignmentImage b) ds dt i :
 a<>b -> structuralb (image_as_tm a p)=true -> structuralb (image_as_tm b Q)=true ->
 assignment_compose (assignment_extend b assignment_identity q) (cutoff_assignment a p ds dt) a (BVar i) =
 assignment_compose (cutoff_assignment a p (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term)))
    (assignment_extend b assignment_identity Q) a (BVar i).
Proof.
 intros NE Hp HQ.
 rewrite assignment_compose_reference with (w:=BVar i) by (first [destruct a,b; try contradiction; reflexivity|now apply cutoff_assignment_structural]).
 rewrite cutoff_grade_image_bound; cbn [cut_ref].
 set (k:=if axis_eqb a Stage then ds else dt).
 assert (Ek:(if axis_eqb a Stage then ds+bit (axis_eqb b Stage) else dt+bit (axis_eqb b Term))=k) by (destruct a,b; try contradiction; cbn [k bit axis_eqb]; lia).
 assert (ER:cutoff_assignment a p (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term)) a (BVar i)=
    if i <? k then reference_element a (BVar i)
    else if i =? k then cutoff_image a p (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term))
    else reference_element a (BVar (i-1))) by (rewrite cutoff_grade_image_bound,Ek; reflexivity).
 destruct (i <? k)%nat eqn:E.
 - rewrite assignment_compose_reference with (w:=BVar i) by (first [rewrite ER; reflexivity|now apply section_assignment_structural]).
   destruct a,b; try contradiction; reflexivity.
 - destruct (i =? k)%nat eqn:F.
   + symmetry; apply assignment_compose_image_exact. rewrite ER; now apply cutoff_section_cancel_image.
   + rewrite assignment_compose_reference with (w:=BVar (i-1)) by (first [rewrite ER; reflexivity|now apply section_assignment_structural]).
     destruct a,b; try contradiction; reflexivity.
Qed.

(** The β square of the two elementary assignments, already on images. *)
Theorem cutoff_beta_composed_images a b (p:AssignmentImage a) (q Q:AssignmentImage b) ds dt :
 structuralb (image_as_tm a p)=true ->
 structuralb (image_as_tm b Q)=true ->
 assignment_apply (cutoff_assignment a p ds dt) (image_as_tm b q)=Some (image_as_tm b Q) ->
 assignment_eq
   (assignment_compose (assignment_extend b assignment_identity q) (cutoff_assignment a p ds dt))
   (assignment_compose
       (cutoff_assignment a p (ds+bit (axis_eqb b Stage)) (dt+bit (axis_eqb b Term)))
       (assignment_extend b assignment_identity Q)).
Proof.
 intros Hp HQ Eq c v.
 destruct a,b,c,v as [x|[|i]].
 all: try solve [erewrite assignment_compose_reference by (first [reflexivity|now apply cutoff_assignment_structural|now apply section_assignment_structural]);
   erewrite assignment_compose_reference by (first [reflexivity|now apply cutoff_assignment_structural|now apply section_assignment_structural]); reflexivity].
 all: try solve [now apply cutoff_beta_newest].
 all: try solve [now apply cutoff_beta_same_bound].
 all: apply cutoff_beta_other_bound; auto; discriminate.
Qed.
