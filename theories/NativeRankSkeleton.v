(** Rank-erasure preserves the reduction schedule for correctly scoped
    syntax. It is a foundation for symbolic universe-rank inference. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityProgress
 NativeCanonicityShapes NativeStrictReduction NativeContractEnumeration NativeStrongNormalization
 NativeInstantiationAlgebra NativeOpenSubCongruence Canonicity NativeSNFull NativeTypingScopeTransfer.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Definition rank_skeleton_expr (s : StageExpr) : StageExpr :=
 mkStage (match base s with Ordinal _=>Ordinal 0 | StageVar v=>StageVar v end) 0.
Definition rank_skeleton_coord h : Coord :=
 match h with
 | StageCoord u s => StageCoord u (rank_skeleton_expr s)
 | TermCoord v => TermCoord v
 end.

Fixpoint rank_skeleton (t : tm) : tm :=
 let fix go_args (xs : list tm) : list tm :=
   match xs with [] => [] | u::us => rank_skeleton u :: go_args us end in
 let fix go_cells (cs : list (Cell tm)) : list (Cell tm) :=
   match cs with [] => [] | c::rest => with_args (go_args (args c)) c :: go_cells rest end in
 match t with Node cs hd => Node (go_cells cs) (rank_skeleton_coord hd) end.

Lemma rank_skeleton_prepend c M :
 rank_skeleton (c |>> M) = with_args (map (rank_skeleton ) (args c)) c |>> rank_skeleton M.
Proof.
 destruct M. reflexivity.
Qed.
Lemma rank_skeleton_structural M :
 structuralb (rank_skeleton M) = structuralb M.
Proof.
 induction M as [h|c M Hargs IH] using tape_ind.
 - reflexivity.
 - rewrite rank_skeleton_prepend, !structuralb_prepend. cbn [shape args with_args].
   rewrite length_map,IH. f_equal. f_equal.
   induction Hargs; simpl; congruence.
Qed.

Lemma rank_skeleton_lift_expr k c s :
 rank_skeleton_expr (lift_stage k c s) = lift_stage k c (rank_skeleton_expr s).
Proof. destruct s as [[n|[x|i]] off]; reflexivity. Qed.
Lemma rank_skeleton_lift_coord a k c h :
 rank_skeleton_coord (lift_coord a k c h) = lift_coord a k c (rank_skeleton_coord h).
Proof. destruct a,h; try reflexivity; cbn [rank_skeleton_coord lift_coord]; rewrite rank_skeleton_lift_expr; reflexivity. Qed.
Lemma rank_skeleton_lift M :
 forall a k c, rank_skeleton (lift a k c M) = lift a k c (rank_skeleton M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros a k z.
 - cbn [rank_skeleton lift tape_para]. rewrite rank_skeleton_lift_coord; reflexivity.
 - rewrite lift_prepend_native, rank_skeleton_prepend, rank_skeleton_prepend,lift_prepend_native.
   cbn [shape args with_args]. rewrite !map_map.
   assert (E : map (fun t => rank_skeleton (lift a k z t)) (args c) =
               map (fun t => lift a k z (rank_skeleton t)) (args c)).
   { induction Hargs; simpl; congruence. }
   rewrite E. destruct (keep (shape_action (shape c)) (Local a)); [rewrite IH|]; reflexivity.
Qed.

Lemma rank_skeleton_scoped a x M : scoped a x (rank_skeleton M)=scoped a x M.
Proof.
 revert a x; induction M as [h|c M Hargs IH] using tape_ind; intros a x.
 - destruct a,h as [u [[n|[v|i]] off]|v]; reflexivity.
 - destruct a; [destruct M; reflexivity|].
   rewrite rank_skeleton_prepend,!scoped_prepend. cbn [with_args args shape].
   rewrite length_map,IH. f_equal. f_equal.
   induction Hargs; cbn; congruence.
Qed.
Lemma rank_skeleton_splice_term v p :
 option_map rank_skeleton (splice (TermCoord v) p)=splice (TermCoord v) (rank_skeleton p).
Proof. destruct p; reflexivity. Qed.
Lemma rank_skeleton_splice_stage u s t :
 option_map rank_skeleton (splice (StageCoord u s) (stage t)) =
 splice (StageCoord u (rank_skeleton_expr s)) (stage (rank_skeleton_expr t)).
Proof.
 destruct u; cbn [stage splice splice_coord option_map rank_skeleton rank_skeleton_coord rank_skeleton_expr]; destruct t as [[n|r] off]; reflexivity.
Qed.
Lemma rank_skeleton_sub_leaf a p k h : Image a p ->
 option_map rank_skeleton (sub_leaf a p k h) =
 sub_leaf a (rank_skeleton p) k (rank_skeleton_coord h).
Proof.
 intro HP. destruct a.
 - destruct HP as [s ->]. destruct h as [u [[n|[x|i]] off]|[x|i]]; try reflexivity.
   cbn [sub_leaf local_index rank_skeleton_coord rank_skeleton_expr base].
   destruct (i <? selected_depth Stage k); [reflexivity|].
   destruct (i =? selected_depth Stage k); [|reflexivity].
   change (option_map rank_skeleton (splice (StageCoord u (mkStage (StageVar (BVar i)) off)) (stage (lift_stage (fst k) 0 s)))=
     splice (StageCoord u (rank_skeleton_expr (mkStage (StageVar (BVar i)) off))) (stage (lift_stage (fst k) 0 (rank_skeleton_expr s)))).
   rewrite rank_skeleton_splice_stage,rank_skeleton_lift_expr; reflexivity.
 - destruct h as [u s|[x|i]]; try reflexivity.
   cbn [sub_leaf local_index rank_skeleton_coord base].
   destruct (i <? selected_depth Term k); [reflexivity|].
   destruct (i =? selected_depth Term k); [|reflexivity].
   rewrite rank_skeleton_splice_term. unfold lift_image. now rewrite !rank_skeleton_lift.
Qed.
Lemma rank_skeleton_map_edit S (advance : Shape -> S -> option S)
 leaf leaf' :
 (forall st h, option_map (rank_skeleton ) (leaf st h) = leaf' st (rank_skeleton_coord h)) ->
 forall M st, option_map (rank_skeleton ) (edit advance leaf st M) =
 edit advance leaf' st (rank_skeleton M).
Proof.
 intros HL M. induction M as [h|c M Hargs IH] using tape_ind; intro st.
 - apply HL.
 - rewrite rank_skeleton_prepend, !edit_prepend.
   assert (E : option_map (map (rank_skeleton )) (map_opt (edit advance leaf st) (args c)) =
              map_opt (edit advance leaf' st) (map (rank_skeleton ) (args c))).
   { induction Hargs as [|u us Hu Hus IHus]; simpl; [reflexivity|].
     rewrite <- Hu, <- IHus.
     destruct (edit advance leaf st u), (map_opt (edit advance leaf st) us); reflexivity. }
   cbn [args shape with_args]. rewrite <- E.
   destruct (map_opt (edit advance leaf st) (args c)) as [xs|] eqn:Exs; [|reflexivity].
   cbn [bind_opt option_map].
   destruct (advance (shape c) st) as [st'|] eqn:Eadv.
   + rewrite <- IH. destruct (edit advance leaf st' M) as [N|]; [|reflexivity].
     cbn [option_map]. rewrite rank_skeleton_prepend. reflexivity.
   + cbn [option_map]. rewrite rank_skeleton_prepend. reflexivity.
Qed.

Lemma rank_skeleton_sub_at a p k l M :
 Image a p -> option_map (rank_skeleton ) (sub_at a p k l M) =
 sub_at a (rank_skeleton p) k l (rank_skeleton M).
Proof.
 intro HP. unfold sub_at,sub_at_raw,checked. rewrite <- (rank_skeleton_map_edit _ (advance_sub a) (sub_leaf a p) (sub_leaf a (rank_skeleton p)) (fun st h=>rank_skeleton_sub_leaf a p st h HP) M (k,l)).
 destruct (edit (advance_sub a) (sub_leaf a p) (k,l) M) as [N|]; [|reflexivity].
 cbn [bind_opt option_map]. rewrite rank_skeleton_structural. destruct (structuralb N); reflexivity.
Qed.
Lemma rank_skeleton_sub a p k M :
 Image a p -> option_map (rank_skeleton ) (sub a p k M) =
 sub a (rank_skeleton p) k (rank_skeleton M).
Proof. unfold sub; apply rank_skeleton_sub_at. Qed.

Lemma rank_skeleton_peel a M :
 option_map rank_skeleton (peel a M)=peel a (rank_skeleton M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; [reflexivity|].
 rewrite rank_skeleton_prepend,!peel_prepend; cbn [with_args shape].
 destruct (shape c) as [mode|b r|ax]; [exact IH|destruct r; try reflexivity|reflexivity].
 destruct (axis_eqb a (binder_axis b)); reflexivity.
Qed.
Lemma rank_skeleton_root c M x :
 scoped Term x (c|>>M)=true ->
 map rank_skeleton (root_contracts c M) =
 root_contracts (with_args (map rank_skeleton (args c)) c) (rank_skeleton M).
Proof.
 intro H; destruct c as [sh xs]; destruct sh as [mode|b r|a]; cbn [args with_args shape root_contracts].
 - destruct xs; reflexivity.
 - reflexivity.
 - destruct xs as [|p [|q xs]]; try reflexivity.
   apply scoped_application_native in H as [Hp HM].
   assert (Hi:Image a p).
   { destruct a; [destruct p as [cs [[|] s|v]]; destruct cs; try discriminate; exists s; reflexivity|eapply scoped_structural; exact Hp]. }
   rewrite <- rank_skeleton_peel. destruct (peel a M) as [B|] eqn:E; [|reflexivity].
   change (map rank_skeleton (match sub a p 0 B with Some U=>[U]|None=>[] end) =
       match sub a (rank_skeleton p) 0 (rank_skeleton B) with Some U=>[U]|None=>[] end).
   rewrite <- rank_skeleton_sub by exact Hi. destruct (sub a p 0 B); reflexivity.
Qed.
Lemma rank_skeleton_replace_each xs :
 Forall (fun p=>map rank_skeleton (contract_successors p)=contract_successors (rank_skeleton p)) xs ->
 map (map rank_skeleton) (replace_each contract_successors xs)=
 replace_each contract_successors (map rank_skeleton xs).
Proof.
 induction 1 as [|p ps Hp Hps IH]; cbn [replace_each map]; auto.
 rewrite map_app,!map_map, <- Hp, <- IH,!map_map; reflexivity.
Qed.
Theorem rank_skeleton_successors M :
 forall a x, scoped a x M=true ->
 map rank_skeleton (contract_successors M)=contract_successors (rank_skeleton M).
Proof.
 induction M as [h|c M Hargs IH] using tape_ind; intros a x H; [reflexivity|].
 destruct a; [destruct M; discriminate|].
 rewrite rank_skeleton_prepend,!contract_successors_prepend,!map_app.
 rewrite (rank_skeleton_root c M x H).
 rewrite scoped_prepend in H; apply andb_true_iff in H as [H HM]; apply andb_true_iff in H as [_ Ha].
 cbn [with_args args shape]. rewrite !map_map.
 assert (ET : map (fun u=>rank_skeleton (c|>>u)) (contract_successors M) =
     map (fun u=>with_args (map rank_skeleton (args c)) c|>>rank_skeleton u) (contract_successors M)).
 { apply map_ext; intro u; apply rank_skeleton_prepend. }
 rewrite ET.
 rewrite <- (map_map rank_skeleton (prepend (with_args (map rank_skeleton (args c)) c)) (contract_successors M)).
 rewrite (IH _ _ HM).
 assert (Hxs:Forall (fun p=>map rank_skeleton (contract_successors p)=contract_successors (rank_skeleton p)) (args c)).
 { apply Forall_forall; intros p Hp; apply Forall_forall with (x:=p) in Hargs; [eapply Hargs; eapply forallb_forall; eauto|exact Hp]. }
 assert (EA:map (fun ys=>rank_skeleton (with_args ys c|>>M)) (replace_each contract_successors (args c)) =
   map (fun ys=>with_args (map rank_skeleton ys) c|>>rank_skeleton M) (replace_each contract_successors (args c))).
 { apply map_ext; intro ys; rewrite rank_skeleton_prepend; reflexivity. }
 rewrite EA.
 rewrite <- (map_map (map rank_skeleton) (fun ys=>with_args ys c|>>rank_skeleton M) (replace_each contract_successors (args c))).
 rewrite (rank_skeleton_replace_each _ Hxs).
 f_equal; apply map_ext; reflexivity.
Qed.
Lemma rank_skeleton_successors_raw M : raw_wf M ->
 map rank_skeleton (contract_successors M)=contract_successors (rank_skeleton M).
Proof. intros [m [n H]]; eapply rank_skeleton_successors; exact H. Qed.
Lemma rank_skeleton_raw M : raw_wf M -> raw_wf (rank_skeleton M).
Proof. intros [m [n H]]; exists m,n; now rewrite rank_skeleton_scoped. Qed.
Lemma rank_skeleton_contract_raw M N :
 raw_wf M -> Contract1 M N -> Contract1 (rank_skeleton M) (rank_skeleton N).
Proof.
 intros HR HC; apply contract_successors_exact.
 rewrite <- rank_skeleton_successors_raw by exact HR; apply in_map; now apply contract_successors_exact.
Qed.
Lemma rank_skeleton_contract_back M W :
 raw_wf M -> Contract1 (rank_skeleton M) W -> exists N, Contract1 M N /\ rank_skeleton N=W.
Proof.
 intros HR HC; apply contract_successors_exact in HC.
 rewrite <- rank_skeleton_successors_raw in HC by exact HR.
 apply in_map_iff in HC as [N [E HN]]; exists N; split; auto; now apply contract_successors_exact.
Qed.
Lemma contract_preserves_raw M N : raw_wf M -> Contract1 M N -> raw_wf N.
Proof. intros HR HC; eapply native_step_preserves_raw; [eapply contract1_raw_sound; eauto|exact HR]. Qed.
Theorem rank_skeleton_sn M : raw_wf M -> ContractSN M -> ContractSN (rank_skeleton M).
Proof.
 intros HR Hsn; induction Hsn as [M H IH]. constructor; intros U HU.
 destruct (rank_skeleton_contract_back M U HR HU) as [N [HN <-]].
 apply IH; [exact HN|eapply contract_preserves_raw; eauto].
Qed.
Theorem rank_skeleton_sn_reflect M : raw_wf M -> ContractSN (rank_skeleton M) -> ContractSN M.
Proof.
 intros HR Hsn. remember (rank_skeleton M) as S eqn:E; revert M E HR.
 induction Hsn as [S H IH]; intros M E HR; subst S. constructor; intros N HN.
 apply (IH (rank_skeleton N)); [eapply rank_skeleton_contract_raw; eauto|reflexivity|eapply contract_preserves_raw; eauto].
Qed.
Theorem rank_skeleton_same_sn M N :
 raw_wf M -> raw_wf N -> rank_skeleton M=rank_skeleton N ->
 ContractSN M -> ContractSN N.
Proof.
 intros HM HN E HS; apply rank_skeleton_sn_reflect; auto; rewrite <- E; now apply rank_skeleton_sn.
Qed.
Theorem typed_rank_skeleton_normalization C M T N :
 HasType C M T -> raw_wf N -> rank_skeleton M=rank_skeleton N -> ContractSN N.
Proof.
 intros HT HN E; eapply rank_skeleton_same_sn; [exact (proj1 (native_typing_raw_wf _ _ _ HT))|exact HN|exact E|exact (native_strong_normalization _ _ _ HT)].
Qed.
