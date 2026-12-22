From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.

Definition inst_stage (p s : StageExpr) : StageExpr :=
 match base s with
 | StageVar (BVar 0) => mkStage (base p) (offset p + offset s)
 | StageVar (BVar (S i)) => mkStage (StageVar (BVar i)) (offset s)
 | _ => s
 end.

Definition inst_decl (p : StageExpr) (d : StageDecl) : StageDecl :=
 mkDecl (limiting d) (inst_stage p (upper d)) (map (inst_stage p) (lowers d)).

Lemma eval_stage_offset_add F B s k :
 eval_stage F B (mkStage (base s) (offset s + k)) =
 ord_add (eval_stage F B s) k.
Proof.
 destruct s as [[n|[x|i]] off]; unfold eval_stage,ord_add; simpl; f_equal; lia.
Qed.

Lemma eval_inst_stage F B p s :
 eval_stage F B (inst_stage p s) =
 eval_stage F (extend_local_val (eval_stage F B p) B) s.
Proof.
 destruct s as [[n|[x|[|i]]] off]; try reflexivity.
 change (eval_stage F B (mkStage (base p) (offset p + off)) =
         ord_add (eval_stage F B p) off).
 apply eval_stage_offset_add.
Qed.

Lemma sat_decl_inst_stage F B p w d :
 sat_decl F B w (inst_decl p d) <->
 sat_decl F (extend_local_val (eval_stage F B p) B) w d.
Proof.
 destruct d as [lim up lows]. unfold sat_decl,inst_decl; cbn [limiting upper lowers].
 rewrite eval_inst_stage.
 assert (E : Forall (fun low => ord_lt (eval_stage F B low) w) (map (inst_stage p) lows)
 <-> Forall (fun low => ord_lt (eval_stage F (extend_local_val (eval_stage F B p) B) low) w) lows).
 { rewrite Forall_map, !Forall_forall. split; intros H s Hs; specialize (H s Hs);
   try rewrite eval_inst_stage in H; try rewrite eval_inst_stage; exact H. }
 rewrite E; tauto.
Qed.

Lemma stage_wf_offset C s k : StageWf C s -> StageWf C (mkStage (base s) k).
Proof. destruct s; exact (fun H => H). Qed.

Lemma stage_wf_inst C d p s :
 StageWf C p -> StageWf (push_local (StageDomain d) C) s -> StageWf C (inst_stage p s).
Proof.
 intros Hp Hs. destruct s as [[n|[x|[|i]]] off].
 - exact Hs.
 - exact Hs.
 - apply stage_wf_offset; exact Hp.
 - unfold StageWf in *. cbn [inst_stage base]. destruct Hs as [H _].
   split; [|exact I].
   change (i <? depth_stage C = true)%nat.
   change (S i <? S (depth_stage C) = true)%nat in H.
   apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma stage_decl_wf_inst C d p e :
 StageWf C p -> StageDeclWf (push_local (StageDomain d) C) e -> StageDeclWf C (inst_decl p e).
Proof.
 intros Hp [Hup Hlo]. split; cbn [inst_decl upper lowers].
 - eapply stage_wf_inst; eauto.
 - rewrite Forall_map. apply Forall_forall; intros s Hs.
   eapply stage_wf_inst; [exact Hp|]. eapply Forall_forall; eauto.
Qed.

Lemma stage_le_inst C d p s t :
 StageIn C p d -> StageLe (push_local (StageDomain d) C) s t ->
 StageLe C (inst_stage p s) (inst_stage p t).
Proof.
 intros [Hp [_ Hin]] [Hs [Ht Hle]]. split; [eapply stage_wf_inst; eauto|].
 split; [eapply stage_wf_inst; eauto|].
 intros F B HV. rewrite !eval_inst_stage.
 apply Hle. apply valid_stage_local_extend; [exact HV|apply Hin; exact HV].
Qed.

Lemma stage_lt_inst C d p s t :
 StageIn C p d -> StageLt (push_local (StageDomain d) C) s t ->
 StageLt C (inst_stage p s) (inst_stage p t).
Proof.
 intros [Hp [_ Hin]] [Hs [Ht Hlt]]. split; [eapply stage_wf_inst; eauto|].
 split; [eapply stage_wf_inst; eauto|].
 intros F B HV. rewrite !eval_inst_stage.
 apply Hlt. apply valid_stage_local_extend; [exact HV|apply Hin; exact HV].
Qed.

Lemma stage_in_inst C d p s e :
 StageIn C p d -> StageIn (push_local (StageDomain d) C) s e ->
 StageIn C (inst_stage p s) (inst_decl p e).
Proof.
 intros [Hp [_ Hin]] [Hs [He Hs_in]]. split; [eapply stage_wf_inst; eauto|].
 split; [eapply stage_decl_wf_inst; eauto|].
 intros F B HV. rewrite eval_inst_stage. apply sat_decl_inst_stage, Hs_in.
 apply valid_stage_local_extend; [exact HV|apply Hin; exact HV].
Qed.

Lemma stage_inhabited_inst C d p e :
 StageIn C p d -> Inhabited (push_local (StageDomain d) C) e -> Inhabited C (inst_decl p e).
Proof.
 intros [Hp [_ Hin]] [He Hinh]. split; [eapply stage_decl_wf_inst; eauto|].
 intros F B HV. pose proof (valid_stage_local_extend _ _ _ _ _ HV (Hin F B HV)) as HV'.
 destruct (Hinh _ _ HV') as [v Hsat]. exists v; apply sat_decl_inst_stage; exact Hsat.
Qed.

Lemma sub_stage_atom_inst p s : sub Stage (stage p) 0 (stage s) = Some (stage (inst_stage p s)).
Proof.
 destruct s as [[n|[x|[|i]]] off]; try reflexivity.
 destruct p as [[n|[x|i]] offp]; try reflexivity.
 all: unfold sub,sub_at,sub_at_raw,lift_image,checked; simpl; f_equal; simpl; try reflexivity.
 all: rewrite ?Nat.add_0_r, ?Nat.sub_0_r; reflexivity.
Qed.
Lemma sub_universe_inst p s : sub Stage (stage p) 0 (univ s) = Some (univ (inst_stage p s)).
Proof.
 destruct s as [[n|[x|[|i]]] off]; try reflexivity.
 destruct p as [[n|[x|i]] offp]; try reflexivity.
 all: unfold sub,sub_at,sub_at_raw,lift_image,checked; simpl; f_equal; simpl; try reflexivity.
 all: rewrite ?Nat.add_0_r, ?Nat.sub_0_r; reflexivity.
Qed.

From VTape Require Import NativeLocalInstantiation.
Definition closed_stage (sv : list ord_w2) (s : StageExpr) :=
 eval_stage (fun _ => ord_zero) (local_values sv) s.
Definition close_stage sv s := ordinal_stage (closed_stage sv s).
Definition close_decl sv d :=
 mkDecl (limiting d) (close_stage sv (upper d)) (map (close_stage sv) (lowers d)).

Lemma eval_ordinal_stage F B v :
 eval_stage F B (ordinal_stage v) = v.
Proof. destruct v; reflexivity. Qed.
Lemma eval_close_stage sv s F B :
 eval_stage F B (close_stage sv s) = closed_stage sv s.
Proof. unfold close_stage; apply eval_ordinal_stage. Qed.

Lemma sat_decl_close_decl sv v d :
 sat_decl (fun _ => ord_zero) (fun _ => ord_zero) v (close_decl sv d) <->
 sat_decl (fun _ => ord_zero) (local_values sv) v d.
Proof.
 destruct d as [lim up lows]. unfold sat_decl,close_decl; cbn [upper lowers limiting].
 rewrite eval_close_stage. unfold closed_stage at 1.
 assert (E : Forall (fun low => ord_lt (eval_stage (fun _ => ord_zero) (fun _ => ord_zero) low) v) (map (close_stage sv) lows) <->
 Forall (fun low => ord_lt (eval_stage (fun _ => ord_zero) (local_values sv) low) v) lows).
 { rewrite Forall_map, !Forall_forall. split; intros H s Hs; specialize (H s Hs);
   try rewrite eval_close_stage in H; try rewrite eval_close_stage; exact H. }
 rewrite E; tauto.
Qed.

Lemma closed_stage_lift sv v s :
 closed_stage (v::sv) (lift_stage 1 0 s) = closed_stage sv s.
Proof.
 unfold closed_stage.
 apply eval_lift_local_val.
Qed.

Lemma ord_lt_implies_le_native v w : ord_lt v w -> ord_le v w.
Proof. destruct v,w. unfold ord_lt, ord_le,ord_add; simpl; lia. Qed.
Lemma ord_add_monotone_native v w k : ord_le v w -> ord_le (ord_add v k) (ord_add w k).
Proof. destruct v,w. unfold ord_le,ord_add; simpl; lia. Qed.

Lemma stage_rank_bound sv d s :
 exists rank, forall v, sat_decl (fun _=>ord_zero) (fun _=>ord_zero) v (close_decl sv d) ->
 ord_le (closed_stage (v::sv) s) rank.
Proof.
 destruct s as [[tier|[x|[|i]]] off].
 - exists (Ord tier off). intros v H; unfold ord_le,closed_stage,eval_stage,ord_add,ord_lim; simpl; lia.
 - exists (ord_add ord_zero off). intros v H; unfold ord_le,closed_stage,eval_stage,ord_add; simpl; lia.
 - exists (ord_add (closed_stage sv (upper d)) off). intros v H.
   apply sat_decl_close_decl in H. destruct H as [_ [Hlt _]].
   change (ord_le (ord_add v off) (ord_add (closed_stage sv (upper d)) off)).
   apply ord_add_monotone_native, ord_lt_implies_le_native; exact Hlt.
 - exists (ord_add (local_values sv i) off). intros v H.
   change (ord_le (ord_add (local_values sv i) off) (ord_add (local_values sv i) off)).
   unfold ord_le; lia.
Qed.

Lemma stage_close_le C sv s t :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> StageLe C s t ->
 ord_le (closed_stage sv s) (closed_stage sv t).
Proof. intros HV [_ [_ Hle]]; apply Hle; exact HV. Qed.
Lemma stage_close_lt C sv s t :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> StageLt C s t ->
 ord_lt (closed_stage sv s) (closed_stage sv t).
Proof. intros HV [_ [_ Hlt]]; apply Hlt; exact HV. Qed.
Lemma stage_close_in C sv s d :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> StageIn C s d ->
 sat_decl (fun _=>ord_zero) (fun _=>ord_zero) (closed_stage sv s) (close_decl sv d).
Proof. intros HV [_ [_ Hs]]; apply sat_decl_close_decl, Hs; exact HV. Qed.
Lemma stage_close_inhabited C sv d :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) -> Inhabited C d ->
 exists v, sat_decl (fun _=>ord_zero) (fun _=>ord_zero) v (close_decl sv d).
Proof. intros HV [_ Hinh]. destruct (Hinh _ _ HV) as [v Hsat]. exists v; now apply sat_decl_close_decl. Qed.
Lemma stage_close_push_stage C sv d v :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) ->
 sat_decl (fun _=>ord_zero) (fun _=>ord_zero) v (close_decl sv d) ->
 ValidStageVal (push_local (StageDomain d) C) (fun _=>ord_zero) (local_values (v::sv)).
Proof.
 intros HV Hsat; apply sat_decl_close_decl in Hsat.
 change (ValidStageVal (push_local (StageDomain d) C) (fun _=>ord_zero) (extend_local_val v (local_values sv))).
 apply valid_stage_local_extend; auto.
Qed.
Lemma stage_close_push_term C sv A :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) ->
 ValidStageVal (push_local (TermDomain A) C) (fun _=>ord_zero) (local_values sv).
Proof. exact (fun H => H). Qed.

Definition project_stage_values (mode : SealMode) (sv : list ord_w2) :=
 if seal_mask mode (Local Stage) then sv else [].
Lemma stage_close_project C sv mode :
 ValidStageVal C (fun _=>ord_zero) (local_values sv) ->
 ValidStageVal (project_ctx (Seal mode) C) (fun _=>ord_zero) (local_values (project_stage_values mode sv)).
Proof.
 intros [Hfree Hlocal].
 destruct mode as [[s t]|]; [destruct s,t|]; split; try exact Hfree; try exact Hlocal;
 intros i d E F; try discriminate.
Qed.
Lemma stage_close_project_eval C sv mode s :
 StageWf (project_ctx (Seal mode) C) s ->
 closed_stage (project_stage_values mode sv) s = closed_stage sv s.
Proof.
 intros [H _]. destruct mode as [[k t]|]; [destruct k,t|]; try reflexivity;
 destruct s as [[n|[x|i]] off]; try reflexivity; discriminate.
Qed.

Lemma close_decl_lift sv v d :
 close_decl (v::sv) (lift_decl 1 0 d) = close_decl sv d.
Proof.
 destruct d as [lim up lows]. unfold close_decl,lift_decl; cbn [limiting upper lowers].
 unfold close_stage. rewrite closed_stage_lift, map_map. f_equal.
 apply map_ext; intros s. now rewrite closed_stage_lift.
Qed.
Lemma close_decl_project C sv mode d :
 StageDeclWf (project_ctx (Seal mode) C) d ->
 close_decl (project_stage_values mode sv) d = close_decl sv d.
Proof.
 destruct d as [lim up lows]. intros [Hup Hlo].
 unfold close_decl,close_stage; cbn [limiting upper lowers] in *.
 rewrite (stage_close_project_eval _ _ _ _ Hup). f_equal.
 apply map_ext_in; intros s Hs.
 assert (Hw : StageWf (project_ctx (Seal mode) C) s) by (eapply Forall_forall; eauto).
 now rewrite (stage_close_project_eval _ _ _ _ Hw).
Qed.
Lemma stage_wf_no_free_scoped C (sv : list ord_w2) s :
 free_decls (stages C) = [] -> length sv = depth_stage C -> StageWf C s ->
 stage_scoped (depth4 0 (length sv) 0 0) s = true.
Proof.
 intros Hfree Hlen [H Hw]. destruct s as [[n|[x|i]] off].
 - reflexivity.
 - destruct Hw as [d [_ Hlookup]]. rewrite Hfree in Hlookup; discriminate.
 - rewrite Hlen; exact H.
Qed.
Lemma instantiate_term_stage_leaf tv use s :
 instantiate_local Term 0 tv (stage_leaf use s) = Some (stage_leaf use s).
Proof. induction tv; simpl; auto. Qed.
Lemma close_locals_stage_leaf sv tv use s :
 stage_scoped (depth4 0 (length sv) 0 0) s = true ->
 close_locals sv tv (stage_leaf use s) = Some (stage_leaf use (close_stage sv s)).
Proof.
 intros H. unfold close_locals,close_stage,closed_stage.
 rewrite (instantiate_stage_leaf_eval _ _ _ (fun _=>ord_zero) H).
 apply instantiate_term_stage_leaf.
Qed.
Lemma close_locals_stage_wf C sv tv use s :
 free_decls (stages C) = [] -> length sv = depth_stage C -> StageWf C s ->
 close_locals sv tv (stage_leaf use s) = Some (stage_leaf use (close_stage sv s)).
Proof. intros; apply close_locals_stage_leaf; eapply stage_wf_no_free_scoped; eauto. Qed.

