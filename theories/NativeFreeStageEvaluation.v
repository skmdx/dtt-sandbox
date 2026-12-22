(** * Total evaluation of free stage references into literal ordinals. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityProgress
 NativeCanonicityShapes NativeStrictReduction NativeStrongNormalization NativeLocalInstantiation.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition eval_free_stage_expr (F : D -> ord_w2) (s : StageExpr) : StageExpr :=
 match base s with
 | StageVar (FVar x) => ordinal_stage (ord_add (F x) (offset s))
 | _ => s
 end.
Definition eval_free_stage_coord F h : Coord :=
 match h with
 | StageCoord u s => StageCoord u (eval_free_stage_expr F s)
 | TermCoord v => TermCoord v
 end.

Fixpoint eval_free_stage (F : D -> ord_w2) (t : tm) : tm :=
 let fix go_args (xs : list tm) : list tm :=
   match xs with [] => [] | u::us => eval_free_stage F u :: go_args us end in
 let fix go_cells (cs : list (Cell tm)) : list (Cell tm) :=
   match cs with [] => [] | c::rest => with_args (go_args (args c)) c :: go_cells rest end in
 match t with Node cs hd => Node (go_cells cs) (eval_free_stage_coord F hd) end.

Lemma eval_free_stage_prepend F c M :
 eval_free_stage F (c |>> M) = with_args (map (eval_free_stage F) (args c)) c |>> eval_free_stage F M.
Proof.
 destruct M. reflexivity.
Qed.
Lemma eval_free_stage_structural F M :
 structuralb (eval_free_stage F M) = structuralb M.
Proof.
 induction M as [h|c M Hargs IH] using tape_ind.
 - reflexivity.
 - rewrite eval_free_stage_prepend, !structuralb_prepend. cbn [shape args with_args].
   rewrite map_length,IH. f_equal. f_equal.
   induction Hargs; simpl; congruence.
Qed.

Lemma eval_free_stage_lift_expr F k c s :
 eval_free_stage_expr F (lift_stage k c s) = lift_stage k c (eval_free_stage_expr F s).
Proof. destruct s as [[n|[x|i]] off]; reflexivity. Qed.
Lemma eval_free_stage_lift_coord F a k c h :
 eval_free_stage_coord F (lift_coord a k c h) = lift_coord a k c (eval_free_stage_coord F h).
Proof. destruct a,h; try reflexivity; cbn [eval_free_stage_coord lift_coord]; rewrite eval_free_stage_lift_expr; reflexivity. Qed.
Lemma eval_free_stage_lift F M :
 forall a k c, eval_free_stage F (lift a k c M) = lift a k c (eval_free_stage F M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros a k z.
 - cbn [eval_free_stage lift tape_para]. rewrite eval_free_stage_lift_coord; reflexivity.
 - rewrite lift_prepend_native, eval_free_stage_prepend, eval_free_stage_prepend,lift_prepend_native.
   cbn [shape args with_args]. rewrite !map_map.
   assert (E : map (fun t => eval_free_stage F (lift a k z t)) (args c) =
               map (fun t => lift a k z (eval_free_stage F t)) (args c)).
   { induction Hargs; simpl; congruence. }
   rewrite E. destruct (keep (shape_action (shape c)) (Local a)); [rewrite IH|]; reflexivity.
Qed.

Lemma eval_free_stage_expr_add F s off :
 eval_free_stage_expr F (mkStage (base s) (offset s+off)) =
 mkStage (base (eval_free_stage_expr F s)) (offset (eval_free_stage_expr F s)+off).
Proof.
 destruct s as [[n|[x|i]] k]; try reflexivity.
 unfold eval_free_stage_expr,ordinal_stage,ord_add. destruct (F x); simpl. f_equal; lia.
Qed.

Lemma eval_free_stage_splice_coord F h p :
 (match h with TermCoord _ => True | StageCoord _ s => match base s with StageVar (BVar _) => True | _ => False end end) ->
 option_map (eval_free_stage_coord F) (splice_coord h p) =
 splice_coord (eval_free_stage_coord F h) (eval_free_stage_coord F p).
Proof.
 intros H. destruct h as [u [[n|[x|i]] off]|v]; try contradiction; [|reflexivity].
 destruct p as [v t|v]; destruct u; try reflexivity.
 - change (Some (StageCoord v (eval_free_stage_expr F (mkStage (base t) (offset t+off)))) =
       Some (StageCoord v (mkStage (base (eval_free_stage_expr F t)) (offset (eval_free_stage_expr F t)+off)))).
   now rewrite eval_free_stage_expr_add.
 - destruct v.
   + change (Some (StageCoord Universe (eval_free_stage_expr F (mkStage (base t) (offset t+off)))) =
       Some (StageCoord Universe (mkStage (base (eval_free_stage_expr F t)) (offset (eval_free_stage_expr F t)+off)))).
     now rewrite eval_free_stage_expr_add.
   + reflexivity.
 - cbn [splice_coord eval_free_stage_coord eval_free_stage_expr base offset]. destruct (Nat.eqb off 0); reflexivity.
Qed.

Lemma eval_free_stage_splice F h p :
 (match h with TermCoord _ => True | StageCoord _ s => match base s with StageVar (BVar _) => True | _ => False end end) ->
 option_map (eval_free_stage F) (splice h p) =
 splice (eval_free_stage_coord F h) (eval_free_stage F p).
Proof.
 intros H. destruct p as [cs hd].
 unfold splice. cbn [eval_free_stage]. rewrite <- eval_free_stage_splice_coord by exact H.
 destruct (splice_coord h hd); reflexivity.
Qed.
Lemma eval_free_stage_lift_image F a p k :
 eval_free_stage F (lift_image a p k) = lift_image a (eval_free_stage F p) k.
Proof. destruct a; unfold lift_image; simpl; rewrite !eval_free_stage_lift; reflexivity. Qed.
Lemma eval_free_stage_sub_leaf F a p k h :
 option_map (eval_free_stage F) (sub_leaf a p k h) =
 sub_leaf a (eval_free_stage F p) k (eval_free_stage_coord F h).
Proof.
 destruct a, h as [u [[n|[x|i]] off]|[x|i]]; try reflexivity;
 cbn [sub_leaf local_index eval_free_stage_coord eval_free_stage_expr base].
 all: try (destruct (F x); reflexivity).
 all: destruct (i <? selected_depth _ k); [reflexivity|].
 all: destruct (i =? selected_depth _ k); [|reflexivity].
 all: rewrite eval_free_stage_splice by exact I; rewrite eval_free_stage_lift_image; reflexivity.
Qed.

Lemma eval_free_stage_map_edit F S (advance : Shape -> S -> option S)
 leaf leaf' :
 (forall st h, option_map (eval_free_stage F) (leaf st h) = leaf' st (eval_free_stage_coord F h)) ->
 forall M st, option_map (eval_free_stage F) (edit advance leaf st M) =
 edit advance leaf' st (eval_free_stage F M).
Proof.
 intros HL M. induction M as [h|c M Hargs IH] using tape_ind; intro st.
 - apply HL.
 - rewrite eval_free_stage_prepend, !edit_prepend.
   assert (E : option_map (map (eval_free_stage F)) (map_opt (edit advance leaf st) (args c)) =
              map_opt (edit advance leaf' st) (map (eval_free_stage F) (args c))).
   { induction Hargs as [|u us Hu Hus IHus]; simpl; [reflexivity|].
     rewrite <- Hu, <- IHus.
     destruct (edit advance leaf st u), (map_opt (edit advance leaf st) us); reflexivity. }
   cbn [args shape with_args]. rewrite <- E.
   destruct (map_opt (edit advance leaf st) (args c)) as [xs|] eqn:Exs; [|reflexivity].
   cbn [bind_opt option_map].
   destruct (advance (shape c) st) as [st'|] eqn:Eadv.
   + rewrite <- IH. destruct (edit advance leaf st' M) as [N|]; [|reflexivity].
     cbn [option_map]. rewrite eval_free_stage_prepend. reflexivity.
   + cbn [option_map]. rewrite eval_free_stage_prepend. reflexivity.
Qed.

Lemma eval_free_stage_sub_at F a p k l M :
 option_map (eval_free_stage F) (sub_at a p k l M) =
 sub_at a (eval_free_stage F p) k l (eval_free_stage F M).
Proof.
 unfold sub_at,sub_at_raw,checked. rewrite <- (eval_free_stage_map_edit F _ (advance_sub a) (sub_leaf a p) (sub_leaf a (eval_free_stage F p)) (eval_free_stage_sub_leaf F a p) M (k,l)).
 destruct (edit (advance_sub a) (sub_leaf a p) (k,l) M) as [N|]; [|reflexivity].
 cbn [bind_opt option_map]. rewrite eval_free_stage_structural. destruct (structuralb N); reflexivity.
Qed.
Lemma eval_free_stage_sub F a p k M :
 option_map (eval_free_stage F) (sub a p k M) =
 sub a (eval_free_stage F p) k (eval_free_stage F M).
Proof. unfold sub; apply eval_free_stage_sub_at. Qed.

Theorem eval_free_stage_direct_contract F M N :
 DirectContract M N -> DirectContract (eval_free_stage F M) (eval_free_stage F N).
Proof.
 induction 1 as [mode M|b xs p M N Hsub|c M N H IH|sh pre post p q M H IH].
 - rewrite eval_free_stage_prepend; apply dc_seal.
 - rewrite !eval_free_stage_prepend. cbn [cell_apply with_args args shape map].
   apply dc_beta. rewrite <- eval_free_stage_sub,Hsub; reflexivity.
 - rewrite !eval_free_stage_prepend; apply dc_tail; exact IH.
 - rewrite !eval_free_stage_prepend; cbn [with_args args shape].
   rewrite !map_app; cbn [map]. apply dc_arg; exact IH.
Qed.

Lemma direct_sn_inverse_map (f : tm -> tm) :
 (forall M N, DirectContract M N -> DirectContract (f M) (f N)) ->
 forall M, DirectSN (f M) -> DirectSN M.
Proof.
 intros HF M Hsn. remember (f M) as Q eqn:E. revert M E.
 induction Hsn as [Q H IH]; intros M E; subst Q.
 constructor; intros N HN. eapply IH; [apply HF; exact HN|reflexivity].
Qed.

Theorem eval_free_stage_sn_reflect F M :
 structuralb M = true -> CandidateSN (eval_free_stage F M) -> CandidateSN M.
Proof.
 intros Hst Hsn. apply direct_sn_full; [exact Hst|].
 apply (direct_sn_inverse_map (eval_free_stage F) (eval_free_stage_direct_contract F)).
 now apply full_sn_direct.
Qed.

Definition eval_free_stage_decl F d :=
 mkDecl (limiting d) (eval_free_stage_expr F (upper d)) (map (eval_free_stage_expr F) (lowers d)).
Definition eval_free_stage_domain F d :=
 match d with StageDomain d => StageDomain (eval_free_stage_decl F d)
 | TermDomain A => TermDomain (eval_free_stage F A) end.
Lemma eval_free_stage_eval F G B s :
 eval_stage G B (eval_free_stage_expr F s) = eval_stage F B s.
Proof. destruct s as [[n|[x|i]] off]; reflexivity. Qed.
Lemma eval_free_stage_decl_lift F k c d :
 eval_free_stage_decl F (lift_decl k c d) = lift_decl k c (eval_free_stage_decl F d).
Proof. destruct d. unfold eval_free_stage_decl,lift_decl; cbn [limiting upper lowers].
 rewrite eval_free_stage_lift_expr,!map_map. f_equal. apply map_ext; intros s. apply eval_free_stage_lift_expr.
Qed.
Lemma eval_free_stage_atom F s :
 eval_free_stage F (stage s) = stage (eval_free_stage_expr F s).
Proof. reflexivity. Qed.
Lemma eval_free_stage_univ F s :
 eval_free_stage F (univ s) = univ (eval_free_stage_expr F s).
Proof. reflexivity. Qed.
Lemma eval_free_stage_var F v : eval_free_stage F (var v) = var v.
Proof. reflexivity. Qed.
Lemma eval_free_stage_domain_cell F r d M :
 eval_free_stage F (domain_cell r d |>> M) = domain_cell r (eval_free_stage_domain F d) |>> eval_free_stage F M.
Proof.
 rewrite eval_free_stage_prepend. destruct d as [d|A]; [|reflexivity].
 destruct d; unfold eval_free_stage_domain,eval_free_stage_decl,domain_cell,cell_stage; cbn [limiting upper lowers args with_args].
 cbn [with_args shape args map]. rewrite !map_map. reflexivity.
Qed.
Lemma eval_free_stage_app F a p M :
 eval_free_stage F (cell_apply a p |>> M) = cell_apply a (eval_free_stage F p) |>> eval_free_stage F M.
Proof. rewrite eval_free_stage_prepend; reflexivity. Qed.
Lemma eval_free_stage_seal F mode M :
 eval_free_stage F (cell_seal mode |>> M) = cell_seal mode |>> eval_free_stage F M.
Proof. rewrite eval_free_stage_prepend; reflexivity. Qed.

From VTape Require Import NativeFreeStageClosure.
Lemma eval_free_stage_action_zero sh x :
 x (Free Stage)=0 -> run_action (shape_action sh) x (Free Stage)=0.
Proof.
 intros H. destruct sh as [mode|b r|a]; unfold run_action; rewrite H; try reflexivity.
 destruct mode as [[s t]|]; reflexivity.
Qed.
Lemma eval_free_stage_no_free F M : forall a x,
 x (Free Stage)=0 -> scoped a x M=true -> eval_free_stage F M=M.
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros a x Hzero Hsc.
 - destruct h as [u [[n|[y|i]] off]|v]; try reflexivity.
   destruct a,u; cbn [scoped tape_para coord_scoped stage_scoped ref_scoped base] in Hsc; try discriminate;
   rewrite Hzero in Hsc; discriminate.
 - destruct a; [destruct M; discriminate|].
   rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [H HM].
   apply andb_true_iff in H as [_ Hxs].
   rewrite eval_free_stage_prepend. f_equal.
   + assert (E : map (eval_free_stage F) (args c)=args c).
     { induction Hargs; simpl in Hxs; [reflexivity|].
       apply andb_true_iff in Hxs as [Hu Hus].
       simpl. rewrite (H _ _ Hzero Hu),(IHHargs Hus); reflexivity. }
     rewrite E. destruct c; reflexivity.
   + eapply IH; [apply eval_free_stage_action_zero; exact Hzero|exact HM].
Qed.

Lemma eval_free_stage_raw_equiv F M : forall a x, scoped a x M=true ->
 subst_free_raw Stage (stage_free_images F) M = Some (eval_free_stage F M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros a x Hsc.
 - destruct h as [u [[n|[y|i]] off]|v]; try reflexivity. destruct u; destruct (F y); reflexivity.
 - destruct a; [destruct M; discriminate|].
   rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [H HM].
   apply andb_true_iff in H as [_ Hxs].
   assert (E : map_opt (subst_free_raw Stage (stage_free_images F)) (args c) = Some (map (eval_free_stage F) (args c))).
   { induction Hargs; simpl in Hxs; [reflexivity|].
     apply andb_true_iff in Hxs as [Hu Hus]. cbn [map_opt map bind_opt].
     rewrite (H _ _ Hu),(IHHargs Hus); reflexivity. }
   unfold subst_free_raw. rewrite edit_prepend.
   change (map_opt (edit (advance_free Stage) (free_leaf Stage (stage_free_images F)) tt) (args c)=Some (map (eval_free_stage F) (args c))) in E.
   rewrite E; cbn [bind_opt]. rewrite eval_free_stage_prepend.
   destruct (keep (shape_action (shape c)) (Free Stage)) eqn:Hkeep.
   + assert (Ea : advance_free Stage (shape c) tt = Some tt) by (unfold advance_free; rewrite Hkeep; reflexivity).
     rewrite Ea. specialize (IH _ _ HM). unfold subst_free_raw in IH. rewrite IH; reflexivity.
   + assert (Ea : advance_free Stage (shape c) tt = None) by (unfold advance_free; rewrite Hkeep; reflexivity).
     rewrite Ea. rewrite (eval_free_stage_no_free F M Term (run_action (shape_action (shape c)) x)); [reflexivity| |exact HM].
     unfold run_action. rewrite Hkeep. destruct (shape c); reflexivity.
Qed.
Theorem eval_free_stage_scoped F M a x :
 scoped a x M=true -> scoped a (clear_free_stage x) (eval_free_stage F M)=true.
Proof.
 intros H. destruct (free_stage_raw_scoped F M a x H) as [U [EU HU]].
 rewrite (eval_free_stage_raw_equiv F M a x H) in EU; inversion EU; subst; exact HU.
Qed.
Theorem eval_free_stage_close_equiv F M a x :
 scoped a x M=true -> close_free_stage F M=Some (eval_free_stage F M).
Proof.
 intros H. unfold close_free_stage,subst_free,checked.
 rewrite (eval_free_stage_raw_equiv F M a x H); cbn [bind_opt].
 rewrite eval_free_stage_structural, (scoped_structural _ _ _ H); reflexivity.
Qed.
Lemma eval_free_stage_scoped_mono F M a x :
 scoped a x M=true -> scoped a x (eval_free_stage F M)=true.
Proof.
 intros H. eapply scoped_mono_native; [|apply eval_free_stage_scoped; exact H].
 intros [[]|[]]; simpl; lia.
Qed.
Lemma eval_free_stage_raw_wf F M : raw_wf M -> raw_wf (eval_free_stage F M).
Proof. intros [m [n H]]; exists m,n; now apply eval_free_stage_scoped_mono. Qed.

Lemma eval_free_stage_peel F a M :
 option_map (eval_free_stage F) (peel a M) = peel a (eval_free_stage F M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; [reflexivity|].
 rewrite eval_free_stage_prepend, !peel_prepend. cbn [with_args shape].
 destruct (shape c) as [mode|b r|ax]; [exact IH|destruct r; try reflexivity|reflexivity].
 destruct (axis_eqb a (binder_axis b)); reflexivity.
Qed.
Lemma eval_free_stage_side_ok F sh xs M :
 side_ok sh xs M -> side_ok sh (map (eval_free_stage F) xs) (eval_free_stage F M).
Proof.
 intros [Hraw [Hargs Hseal]]. split; [now apply eval_free_stage_raw_wf|].
 split.
 - rewrite Forall_map. apply Forall_forall. intros u Hu.
   apply Forall_forall with (x:=u) in Hargs; [|exact Hu].
   destruct Hargs as [m [n H]]. exists m,n; now apply eval_free_stage_scoped_mono.
 - intros E. destruct (Hseal E) as [m H]. exists m. now apply eval_free_stage_scoped_mono.
Qed.
Lemma eval_free_stage_result F sh xs ys M N out :
 Result sh xs ys M N out ->
 Result sh (map (eval_free_stage F) xs) (map (eval_free_stage F) ys)
   (eval_free_stage F M) (eval_free_stage F N) (eval_free_stage F out).
Proof.
 intros [->|[[Hseal ->]|[a [p [q [B [Esh [Exs [Eys [Horig [Hpeel Hsub]]]]]]]]]]].
 - left; rewrite eval_free_stage_prepend. reflexivity.
 - right; left; auto.
 - subst sh xs ys. right; right. exists a,(eval_free_stage F p),(eval_free_stage F q),(eval_free_stage F B).
   repeat split; try reflexivity.
   + rewrite <- eval_free_stage_peel. destruct (peel a M); [discriminate|contradiction].
   + rewrite <- eval_free_stage_peel,Hpeel; reflexivity.
   + rewrite <- eval_free_stage_sub,Hsub; reflexivity.
Qed.
Theorem eval_free_stage_step F M N : Step M N -> Step (eval_free_stage F M) (eval_free_stage F N).
Proof.
 induction 1 as [h|sh xs ys M N out Ha Hside Hargs IHargs HM IHM Hout] using Step_ind_full.
 - apply step_leaf.
 - rewrite eval_free_stage_prepend.
   eapply (step_cell sh (map (eval_free_stage F) xs) (map (eval_free_stage F) ys)
     (eval_free_stage F M) (eval_free_stage F N)).
   + rewrite map_length; exact Ha.
   + apply eval_free_stage_side_ok; exact Hside.
   + assert (EL : forall l r, Forall2 (fun u v => Step (eval_free_stage F u) (eval_free_stage F v)) l r -> Forall2 Step (map (eval_free_stage F) l) (map (eval_free_stage F) r)).
     { intros l r H; induction H; simpl; constructor; auto. } apply EL; exact IHargs.
   + exact IHM.
   + apply eval_free_stage_result; exact Hout.
Qed.
Theorem eval_free_stage_steps F M N : Steps M N -> Steps (eval_free_stage F M) (eval_free_stage F N).
Proof. induction 1; eauto using steps_refl,steps_next,eval_free_stage_step. Qed.
Lemma eval_free_stage_conv F M N : Conv M N -> Conv (eval_free_stage F M) (eval_free_stage F N).
Proof.
 intros [HM [HN [W [HW [HMW HNW]]]]].
 repeat split; try apply eval_free_stage_raw_wf; auto.
 exists (eval_free_stage F W). repeat split; auto using eval_free_stage_raw_wf,eval_free_stage_steps.
Qed.

