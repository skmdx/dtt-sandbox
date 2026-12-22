(** Free stage instantiation by literal ordinal values. A foundation for
    extending the locally open SN theorem to contexts with free declarations. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeReducibility NativeLocalInstantiation.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition clear_free_stage (x : Depth) : Depth :=
  fun a => match a with Free Stage => 0 | _ => x a end.
Definition stage_free_images (F : D -> ord_w2) x := stage (literal_stage (F x)).
Definition close_free_stage F M := subst_free Stage (stage_free_images F) M.

Lemma clear_free_stage_action sh x a :
  clear_free_stage (run_action (shape_action sh) x) a =
  run_action (shape_action sh) (clear_free_stage x) a.
Proof.
  destruct sh as [mode|b r|axis], a as [[]|[]]; try reflexivity;
  destruct mode as [[s t]|]; reflexivity.
Qed.
Lemma free_stage_action_drop sh x :
  keep (shape_action sh) (Free Stage)=false ->
  depth_le (run_action (shape_action sh) x) (run_action (shape_action sh) (clear_free_stage x)).
Proof.
  intros H [[]|[]]; try reflexivity.
  unfold run_action. rewrite H. reflexivity.
Qed.

Lemma free_stage_leaf_scoped F a x hd :
  coord_scoped a x hd = true ->
  exists U, free_leaf Stage (stage_free_images F) tt hd = Some U /\
    scoped a (clear_free_stage x) U = true.
Proof.
  destruct a,hd as [[] [[k|[y|i]] off]|[y|i]]; simpl; intros H; try discriminate;
  try solve [eexists; split; [reflexivity|exact H]].
  all: unfold stage_free_images,literal_stage; destruct (F y); eexists; split; reflexivity.
Qed.

Lemma free_stage_raw_scoped F M : forall a x,
  scoped a x M=true ->
  exists U, subst_free_raw Stage (stage_free_images F) M=Some U /\ scoped a (clear_free_stage x) U=true.
Proof.
  induction M as [hd|c M Hall IH] using tape_ind; intros a x H.
  - apply (free_stage_leaf_scoped F a x hd H).
  - destruct a; [destruct M; discriminate|].
    rewrite scoped_prepend in H. apply andb_true_iff in H as [Hc HM].
    apply andb_true_iff in Hc as [Ha Hargs].
    assert (E : exists ys,
       map_opt (subst_free_raw Stage (stage_free_images F)) (args c)=Some ys /\
       length ys=length (args c) /\
       forallb (scoped (argument_sort (shape c)) (clear_free_stage x)) ys=true).
    { clear Ha HM IH; revert Hargs; induction Hall as [|t ts Ht Hts IHts]; intros Hargs.
      - exists []; repeat split; reflexivity.
      - simpl in Hargs; apply andb_true_iff in Hargs as [Ht' Hts'].
        destruct (Ht _ _ Ht') as [u [Eu Hu]].
        destruct (IHts Hts') as [us [Eus [Hl Hus]]].
        exists (u::us); simpl. rewrite Eu,Eus; simpl; rewrite Hl,Hu,Hus; auto. }
    destruct E as [ys [Eys [Hlen Hys]]].
    unfold subst_free_raw. rewrite edit_prepend.
    change (map_opt (edit (advance_free Stage) (free_leaf Stage (stage_free_images F)) tt) (args c)=Some ys) in Eys.
    rewrite Eys; cbn [bind_opt].
    unfold advance_free. destruct (keep (shape_action (shape c)) (Free Stage)) eqn:Hkeep.
    + destruct (IH _ _ HM) as [N [EN HN]].
      unfold subst_free_raw,advance_free in EN. rewrite EN. exists (with_args ys c |>> N); split; [reflexivity|].
      rewrite scoped_prepend; cbn [shape args with_args]; rewrite Hlen,Ha,Hys; simpl.
      eapply scoped_mono_native; [|exact HN]. intro b; rewrite clear_free_stage_action; lia.
    + exists (with_args ys c |>> M); split; [reflexivity|].
      rewrite scoped_prepend; cbn [shape args with_args]; rewrite Hlen,Ha,Hys; simpl.
      eapply scoped_mono_native; [|exact HM]. apply free_stage_action_drop; exact Hkeep.
Qed.

Theorem close_free_stage_scoped F M a x :
  scoped a x M=true ->
  exists U, close_free_stage F M=Some U /\ scoped a (clear_free_stage x) U=true.
Proof.
  intro H. destruct (free_stage_raw_scoped F M a x H) as [U [E HU]].
  exists U; split; [|exact HU].
  unfold close_free_stage,subst_free,checked; rewrite E; cbn [bind_opt].
  rewrite (scoped_structural _ _ _ HU); reflexivity.
Qed.

(** * Total evaluation of free stage references into literal ordinals. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity NativeStrictReduction NativeStrongNormalization NativeLocalInstantiation.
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

From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition FreeValid C (F : D -> ord_w2) : Prop :=
  forall x d, d_lt x (next_free (stages C)) ->
    lookup_free (free_decls (stages C)) x = Some d ->
    sat_decl F (fun _=>ord_zero) (F x) d.
Lemma free_valid_intro C F B : ValidStageVal C F B -> FreeValid C F.
Proof. exact (fun H => proj1 H). Qed.
Lemma free_valid_local C d F :
  FreeValid (push_local d C) F <-> FreeValid C F.
Proof. destruct d,C as [[sf sc sl] [tf tc tl]]; reflexivity. Qed.
Lemma free_valid_project C mode F :
  FreeValid C F -> FreeValid (project_ctx (Seal mode) C) F.
Proof.
  intro H; unfold FreeValid,project_ctx,project_layer; cbn [stages].
  destruct (seal_mask mode (Free Stage)); [exact H|].
  intros x d Hx E; discriminate.
Qed.
Lemma free_valid_pad C F rs rt :
  FreeValid (pad_ctx rs rt C) F -> FreeValid C F.
Proof.
  intros H x d Hx E; eapply H; [|exact E].
  simpl; now apply d_lt_shift_native.
Qed.
Lemma free_valid_push_free C d F :
  FreeValid (push_free d C) F -> FreeValid C F.
Proof.
  destruct d as [D0|A].
  - intros H x d Hx E; eapply H.
    + simpl. change (d_lt x (d_shift (next_free (stages C)) 1)).
      replace 1%Z with (Z.of_nat 1) by reflexivity; now apply d_lt_shift_native.
    + simpl. rewrite (d_eqb_false_lt_native _ _ Hx); exact E.
  - exact (fun H => H).
Qed.
Lemma free_valid_prefix C d F rs rt :
  FreeValid (pad_ctx rs rt (push_free d C)) F -> FreeValid C F.
Proof. intro H; apply (free_valid_push_free C d F); eauto using free_valid_pad. Qed.

Lemma pad_layer_assoc_native {A} rs rt (l : Layer A) :
  pad_layer rt (pad_layer rs l) = pad_layer (rs+rt) l.
Proof.
  destruct l as [G [k] L]; unfold pad_layer,d_shift; simpl.
  f_equal; f_equal; lia.
Qed.
Lemma pad_ctx_assoc_native C rs rt rs' rt' :
  pad_ctx rs' rt' (pad_ctx rs rt C) = pad_ctx (rs+rs') (rt+rt') C.
Proof. destruct C; unfold pad_ctx; simpl; now rewrite !pad_layer_assoc_native. Qed.
Theorem pure_pad_wf C : WfCtx C ->
  depth_stage C = 0%nat -> depth_term C = 0%nat -> forall rs rt, WfCtx (pad_ctx rs rt C).
Proof.
  intros H; induction H using wfctx_ind with (P0 := fun _ _ _ _ => True)
    (P1 := fun _ _ _ _ => True); try exact I; intros Hs Ht rs' rt'.
  - apply ctx_emp.
  - rewrite pad_ctx_assoc_native; eapply ctx_free_pad; eauto.
  - destruct d,C as [[sf sc sl] [tf tc tl]]; simpl in Hs,Ht; discriminate.
Qed.

Definition v_stage (F : D -> ord_w2) (s : StageExpr) :=
  match base s with
  | StageVar (FVar x) => mkStage (Ordinal (ord_tier (F x))) (ord_fin (F x) + offset s)
  | _ => s
  end.
Definition v_decl F d :=
  mkDecl (limiting d) (v_stage F (upper d)) (map (v_stage F) (lowers d)).
Definition v_coord F h :=
  match h with StageCoord u s => StageCoord u (v_stage F s) | TermCoord v => TermCoord v end.
Definition v_domain F (E : tm -> tm) d :=
  match d with StageDomain d => StageDomain (v_decl F d) | TermDomain A => TermDomain (E A) end.
Definition v_query F (E : tm -> tm) (q : Query) : Query :=
  match q with inl s => inl (v_stage F s) | inr p => inr (E p) end.
Definition v_ctx F (E : tm -> tm) C :=
  mkContext (mkLayer [] (next_free (stages C)) (map (v_decl F) (local_decls (stages C))))
    (mkLayer (map (fun kv => (fst kv,E (snd kv))) (free_decls (terms C)))
      (next_free (terms C)) (map E (local_decls (terms C)))).

Record FreeStageOpLaws (F : D -> ord_w2) (E : tm -> tm) : Prop := {
  fs_leaf : forall h, E (Node [] h) = Node [] (v_coord F h);
  fs_prepend : forall c M, E (c|>>M) = with_args (map E (args c)) c |>> E M;
  fs_lift : forall M a k c, E (lift a k c M) = lift a k c (E M);
  fs_sub : forall a p M k, option_map E (sub a p k M) = sub a (E p) k (E M);
  fs_raw : forall M, raw_wf M -> raw_wf (E M);
  fs_step : forall M N, Step M N -> Step (E M) (E N)
}.

Lemma v_stage_lift F s amount cutoff :
  v_stage F (lift_stage amount cutoff s) = lift_stage amount cutoff (v_stage F s).
Proof. destruct s as [[n|[x|i]] k]; reflexivity. Qed.
Lemma v_decl_lift F d amount cutoff :
  v_decl F (lift_decl amount cutoff d) = lift_decl amount cutoff (v_decl F d).
Proof.
  destruct d as [l u ls]; unfold v_decl,lift_decl; simpl.
  rewrite v_stage_lift,!map_map. f_equal; apply map_ext; intro s; apply v_stage_lift.
Qed.
Lemma v_eval F G B s : eval_stage G B (v_stage F s) = eval_stage F B s.
Proof. destruct s as [[n|[x|i]] k]; reflexivity. Qed.
Lemma v_sat F G B v d : sat_decl G B v (v_decl F d) <-> sat_decl F B v d.
Proof.
  destruct d as [l u ls]; unfold sat_decl,v_decl; simpl; rewrite v_eval, Forall_map.
  assert (E : Forall (fun x => ord_lt (eval_stage G B (v_stage F x)) v) ls <-> Forall (fun x => ord_lt (eval_stage F B x) v) ls).
  { rewrite !Forall_forall. split; intros H x Hx; specialize (H x Hx); [now rewrite v_eval in H|now rewrite v_eval]. }
  rewrite E; reflexivity.
Qed.
Lemma lookup_local_map_v {A B} (f : A -> B) l1 l2 L i :
  (forall v, f (l1 v) = l2 (f v)) ->
  lookup_local l2 (map f L) i = option_map f (lookup_local l1 L i).
Proof.
  revert i; induction L as [|x L IH]; intros [|i] H; simpl; try reflexivity.
  - now rewrite H.
  - rewrite (IH i H); destruct (lookup_local l1 L i); simpl; [now rewrite H|reflexivity].
Qed.
Lemma lookup_free_map_v {A B} (f : A -> B) L x :
  lookup_free (map (fun kv : D*A => (fst kv,f (snd kv))) L) x =
    option_map f (lookup_free L x).
Proof.
  induction L as [|[y a] L IH]; simpl; auto.
  destruct (d_eqb x y); auto.
Qed.
Lemma v_ctx_depth_stage F E C : depth_stage (v_ctx F E C) = depth_stage C.
Proof. unfold depth_stage,v_ctx; simpl; apply length_map. Qed.
Lemma v_ctx_depth_term F E C : depth_term (v_ctx F E C) = depth_term C.
Proof. unfold depth_term,v_ctx; simpl; apply length_map. Qed.
Lemma v_stage_wf F E C s :
  StageWf C s -> StageWf (v_ctx F E C) (v_stage F s).
Proof.
  unfold StageWf; intros [H _]; rewrite v_ctx_depth_stage.
  destruct s as [[n|[x|i]] k]; simpl in *; split; auto.
Qed.
Lemma v_decl_wf F E C d :
  StageDeclWf C d -> StageDeclWf (v_ctx F E C) (v_decl F d).
Proof.
  destruct d as [l u ls]; intros [Hu Hl]; split.
  - now apply v_stage_wf.
  - simpl; rewrite Forall_map; eapply Forall_impl; [|exact Hl]; intros s Hs; now apply v_stage_wf.
Qed.
Lemma v_valid_back F E C G B :
  FreeValid C F -> ValidStageVal (v_ctx F E C) G B -> ValidStageVal C F B.
Proof.
  intros Hf [_ Hl]; split; [exact Hf|].
  intros i d Hi Hd.
  specialize (Hl i (v_decl F d)).
  rewrite v_ctx_depth_stage in Hl.
  assert (Hlookup : lookup_local (lift_decl 1 0) (local_decls (stages (v_ctx F E C))) i = Some (v_decl F d)).
  { simpl local_decls. rewrite (lookup_local_map_v (v_decl F) (lift_decl 1 0) (lift_decl 1 0)).
    - now rewrite Hd.
    - intros v; apply v_decl_lift. }
  exact (proj1 (v_sat F G B (B i) d) (Hl Hi Hlookup)).
Qed.
Lemma v_inhabited F E C d :
  FreeValid C F -> Inhabited C d -> Inhabited (v_ctx F E C) (v_decl F d).
Proof.
  intros Hf [Hw Hinh]; split; [now apply v_decl_wf|].
  intros G B Hval.
  destruct (Hinh F B (v_valid_back _ _ _ _ _ Hf Hval)) as [v Hv].
  exists v; apply (proj2 (v_sat F G B v d)); exact Hv.
Qed.
Lemma v_stage_in F E C s d :
  FreeValid C F -> StageIn C s d -> StageIn (v_ctx F E C) (v_stage F s) (v_decl F d).
Proof.
  intros Hf [Hs [Hd Hsin]]; split; [now apply v_stage_wf|split; [now apply v_decl_wf|]].
  intros G B Hval; rewrite v_eval; apply (proj2 (v_sat F G B _ d)).
  apply Hsin; eauto using v_valid_back.
Qed.
Lemma v_stage_le F E C s t :
  FreeValid C F -> StageLe C s t -> StageLe (v_ctx F E C) (v_stage F s) (v_stage F t).
Proof.
  intros Hf [Hs [Ht Hle]]; split; [now apply v_stage_wf|split; [now apply v_stage_wf|]].
  intros G B Hval; rewrite !v_eval; apply Hle; eauto using v_valid_back.
Qed.
Lemma v_stage_lt F E C s t :
  FreeValid C F -> StageLt C s t -> StageLt (v_ctx F E C) (v_stage F s) (v_stage F t).
Proof.
  intros Hf [Hs [Ht Hlt]]; split; [now apply v_stage_wf|split; [now apply v_stage_wf|]].
  intros G B Hval; rewrite !v_eval; apply Hlt; eauto using v_valid_back.
Qed.

Lemma v_ctx_pad F E C rs rt :
  v_ctx F E (pad_ctx rs rt C) = pad_ctx rs rt (v_ctx F E C).
Proof. destruct C as [[sf sc sl] [tf tc tl]]; reflexivity. Qed.
Lemma v_ctx_emp F E sf tf : v_ctx F E (emp_ctx sf tf) = emp_ctx sf tf.
Proof. reflexivity. Qed.
Lemma v_ctx_push_stage F E C d :
  v_ctx F E (push_free (StageDomain d) C) = pad_ctx 1 0 (v_ctx F E C).
Proof.
  destruct C as [[sf sc sl] [tf [tc] tl]]; unfold v_ctx,push_free,pad_ctx,append_free,pad_layer,d_shift; simpl.
  now rewrite Z.add_0_r.
Qed.
Lemma v_ctx_push_term F E C A :
  v_ctx F E (push_free (TermDomain A) C) = push_free (TermDomain (E A)) (v_ctx F E C).
Proof. destruct C as [[sf sc sl] [tf tc tl]]; reflexivity. Qed.
Lemma v_ctx_proj F E C mode :
  v_ctx F E (project_ctx (Seal mode) C) = project_ctx (Seal mode) (v_ctx F E C).
Proof. destruct C as [[sf sc sl] [tf tc tl]],mode as [[s t]|]; try destruct s,t; reflexivity. Qed.

Section Mapping.
Variable F : D -> ord_w2.
Variable E : tm -> tm.
Variable laws : FreeStageOpLaws F E.

Lemma v_ctx_local C d :
  v_ctx F E (push_local d C) = push_local (v_domain F E d) (v_ctx F E C).
Proof.
  destruct C as [[sf sc sl] [tf tc tl]],d as [d|A]; [|reflexivity].
  unfold v_ctx,push_local,v_domain,append_local,map_local; simpl; rewrite !map_map.
  assert (H : map (fun x => E (lift Stage 1 0 x)) tl = map (fun x => lift Stage 1 0 (E x)) tl).
  { apply map_ext; intro x; exact (fs_lift F E laws x Stage 1 0). }
  now rewrite H.
Qed.
Lemma v_univ s : E (univ s) = univ (v_stage F s).
Proof. exact (fs_leaf F E laws (StageCoord Universe s)). Qed.
Lemma v_atom s : E (stage s) = stage (v_stage F s).
Proof. exact (fs_leaf F E laws (StageCoord Atom s)). Qed.
Lemma v_var v : E (var v) = var v.
Proof. exact (fs_leaf F E laws (TermCoord v)). Qed.
Lemma v_binder r d M :
  E (domain_cell r d |>> M) = domain_cell r (v_domain F E d) |>> E M.
Proof.
  rewrite (fs_prepend F E laws); destruct d as [[l u ls]|A]; [|reflexivity].
  unfold domain_cell,v_domain,v_decl,cell_stage; simpl.
  assert (H : map E (map stage ls) = map stage (map (v_stage F) ls)).
  { rewrite !map_map. apply map_ext; intro s; apply v_atom. }
  now rewrite v_atom,H.
Qed.
Lemma v_app a P M :
  E (cell_apply a P |>> M) = cell_apply a (E P) |>> E M.
Proof. rewrite (fs_prepend F E laws); reflexivity. Qed.
Lemma v_seal mode M : E (cell_seal mode |>> M) = cell_seal mode |>> E M.
Proof. rewrite (fs_prepend F E laws); reflexivity. Qed.
Lemma v_domain_axis d : domain_axis (v_domain F E d) = domain_axis d.
Proof. destruct d; reflexivity. Qed.
Lemma v_domain_delta d : domain_delta (v_domain F E d) = domain_delta d.
Proof. destruct d; reflexivity. Qed.

Lemma v_steps M N : Steps M N -> Steps (E M) (E N).
Proof. induction 1; eauto using steps_refl,steps_next,fs_step. Qed.
Lemma v_conv M N : Conv M N -> Conv (E M) (E N).
Proof.
  intros [HM [HN [w [Hw [Hmw Hnw]]]]]; split; [apply (fs_raw F E laws); exact HM|split; [apply (fs_raw F E laws); exact HN|]].
  exists (E w); split; [apply (fs_raw F E laws); exact Hw|split; now apply v_steps].
Qed.
Lemma v_cumul C A B : FreeValid C F -> Cumul C A B -> Cumul (v_ctx F E C) (E A) (E B).
Proof.
  intros Hf [H|[s [t [HC [HL HD]]]]].
  - left; now apply v_conv.
  - right; exists (v_stage F s),(v_stage F t); split; [rewrite <- v_univ; now apply v_conv|split; [now apply v_stage_le|rewrite <- v_univ; now apply v_conv]].
Qed.
Lemma v_lookup_local_term C i A :
  lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
  lookup_local (lift Term 1 0) (local_decls (terms (v_ctx F E C))) i = Some (E A).
Proof.
  intro H; simpl local_decls; rewrite (lookup_local_map_v E (lift Term 1 0) (lift Term 1 0)).
  - now rewrite H.
  - intros v; exact (fs_lift F E laws v Term 1 0).
Qed.
Lemma v_head C hd T : FreeValid C F -> HeadType C hd T -> HeadType (v_ctx F E C) (v_coord F hd) (E T).
Proof.
  intros Hf H; destruct hd as [[|] s|[x|i]]; simpl in *; try contradiction.
  - destruct H as [t [Ht ->]]; exists (v_stage F t); split; [now apply v_stage_lt|apply v_univ].
  - destruct H as [Hx Hlookup]; split; [exact Hx|].
    rewrite lookup_free_map_v,Hlookup; reflexivity.
  - now apply v_lookup_local_term.
Qed.
Lemma v_stage_check C d q :
  FreeValid C F -> StageCheck C d q -> StageCheck (v_ctx F E C) (v_decl F d) (v_query F E q).
Proof.
  intros Hf H; destruct q as [s|P]; simpl in *.
  - destruct H as [-> Hinh]; split; [reflexivity|now apply v_inhabited].
  - destruct H as [s [-> Hsin]]; exists (v_stage F s); split; [apply v_atom|now apply v_stage_in].
Qed.
Lemma v_query_subject A q : E (query_subject A q) = query_subject (E A) (v_query F E q).
Proof. destruct q; reflexivity. Qed.
Lemma v_query_type A q : E (query_type A q) = query_type (E A) (v_query F E q).
Proof. destruct q; simpl; [apply v_univ|reflexivity]. Qed.

Theorem free_stage_transport_mutual :
  (forall C, WfCtx C -> FreeValid C F -> WfCtx (v_ctx F E C)) /\
  (forall C d q, Check C d q -> FreeValid C F -> Check (v_ctx F E C) (v_domain F E d) (v_query F E q)) /\
  (forall C M T, HasType C M T -> FreeValid C F -> HasType (v_ctx F E C) (E M) (E T)).
Proof.
  apply typing_ind.
  - intros sf tf HF; apply ctx_emp.
  - intros C d s rs rt Hw IH HwS HwT Hd IHd HF.
    assert (HF0 : FreeValid C F) by (eapply free_valid_prefix; exact HF).
    destruct d as [d|A].
    + rewrite v_ctx_pad,v_ctx_push_stage,pad_ctx_assoc_native.
      apply pure_pad_wf; [now apply IH|now rewrite v_ctx_depth_stage|now rewrite v_ctx_depth_term].
    + rewrite v_ctx_pad,v_ctx_push_term.
      eapply ctx_free_pad with (s := v_stage F s); [now apply IH|now rewrite v_ctx_depth_stage|now rewrite v_ctx_depth_term|exact (IHd HF0)].
  - intros C d s Hw IH Hd IHd HF.
    assert (HF0 : FreeValid C F) by (now apply (proj1 (free_valid_local C d F))).
    rewrite v_ctx_local; eapply ctx_local with (s := v_stage F s); eauto.
  - intros C d q Hw IH Hd HF; apply check_stg; eauto using v_stage_check.
  - intros C A q HT IH HF; simpl v_domain; apply check_tm.
    rewrite <- v_query_subject,<- v_query_type; eauto.
  - intros C hd T Hw IH HT HF; rewrite (fs_leaf F E laws).
    apply h_head; eauto using v_head.
  - intros C d M B sd sc Hd IHd HB IHB HM IHM HF.
    rewrite !v_binder. eapply h_lam with (s_dom := v_stage F sd) (s_cod := v_stage F sc).
    + exact (IHd HF).
    + rewrite <- v_ctx_local,<- v_univ; apply IHB; now apply (proj2 (free_valid_local C d F)).
    + rewrite <- v_ctx_local; apply IHM; now apply (proj2 (free_valid_local C d F)).
  - intros C d B sd s Hd IHd Hle HB IHB HF.
    rewrite v_binder,v_univ; eapply h_pi with (s_dom := v_stage F sd).
    + exact (IHd HF).
    + now apply v_stage_le.
    + rewrite <- v_ctx_local,v_domain_delta,<- v_univ,<- (fs_lift F E laws).
      apply IHB; now apply (proj2 (free_valid_local C d F)).
  - intros C d P M B B' HM IHM Hd IHd HS HF.
    rewrite v_app,<- (v_domain_axis d).
    eapply h_elim with (B := E B).
    + rewrite <- v_binder; now apply IHM.
    + exact (IHd HF).
    + rewrite v_domain_axis,<- (fs_sub F E laws),HS; reflexivity.
  - intros C mode X T s Hw IH HT IHT HX IHX HF.
    rewrite v_seal; eapply h_seal with (s := v_stage F s).
    + now apply IH.
    + rewrite <- v_ctx_proj,<- v_univ; apply IHT; now apply free_valid_project.
    + rewrite <- v_ctx_proj; apply IHX; now apply free_valid_project.
  - intros C M A B s HM IHM Hc HB IHB HF.
    eapply ty_cumul with (A := E A) (s := v_stage F s).
    + now apply IHM.
    + now apply v_cumul.
    + rewrite <- v_univ; now apply IHB.
Qed.
Theorem free_stage_transport C M T :
  HasType C M T -> FreeValid C F -> HasType (v_ctx F E C) (E M) (E T).
Proof. exact (proj2 (proj2 free_stage_transport_mutual) C M T). Qed.
End Mapping.



Theorem eval_free_stage_laws F : FreeStageOpLaws F (eval_free_stage F).
Proof.
  constructor.
  - intro h; reflexivity.
  - exact (eval_free_stage_prepend F).
  - exact (eval_free_stage_lift F).
  - intros a p M k; exact (eval_free_stage_sub F a p k M).
  - exact (eval_free_stage_raw_wf F).
  - exact (eval_free_stage_step F).
Qed.
Definition close_stage_context F := v_ctx F (eval_free_stage F).
Lemma close_stage_context_no_free F C :
  free_decls (stages (close_stage_context F C)) = [].
Proof. reflexivity. Qed.
Theorem eval_free_stage_typing_mutual F :
  (forall C, WfCtx C -> FreeValid C F -> WfCtx (close_stage_context F C)) /\
  (forall C d q, Check C d q -> FreeValid C F ->
    Check (close_stage_context F C) (eval_free_stage_domain F d) (v_query F (eval_free_stage F) q)) /\
  (forall C M T, HasType C M T -> FreeValid C F ->
    HasType (close_stage_context F C) (eval_free_stage F M) (eval_free_stage F T)).
Proof. exact (free_stage_transport_mutual F (eval_free_stage F) (eval_free_stage_laws F)). Qed.
Theorem eval_free_stage_typing F C M T :
  HasType C M T -> FreeValid C F ->
  HasType (close_stage_context F C) (eval_free_stage F M) (eval_free_stage F T).
Proof. exact (proj2 (proj2 (eval_free_stage_typing_mutual F)) C M T). Qed.
Theorem eval_free_stage_typing_exists C M T :
  HasType C M T ->
  exists F, FreeValid C F /\ free_decls (stages (close_stage_context F C)) = [] /\
    HasType (close_stage_context F C) (eval_free_stage F M) (eval_free_stage F T).
Proof.
  intro HT.
  destruct (wfctx_stage_val_inhabited _ (typing_context_wf _ _ _ HT)) as [F [B HV]].
  exists F; split; [exact (free_valid_intro _ _ _ HV)|split; [reflexivity|]].
  apply eval_free_stage_typing; [exact HT|exact (free_valid_intro _ _ _ HV)].
Qed.
