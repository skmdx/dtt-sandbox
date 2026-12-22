(** Semantic stage substitution under an arbitrary local-stage cutoff. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageInstantiation NativeStageBounds
 NativeStageValuation NativeStageDecision.
Import ListNotations Algebraic.

Definition inst_stage_at (p : StageExpr) (k : nat) (s : StageExpr) : StageExpr :=
 match base s with
 | StageVar (BVar i) =>
   if i <? k then s else
   if i =? k then
     let q := lift_stage k 0 p in mkStage (base q) (offset q + offset s)
   else mkStage (StageVar (BVar (i-1))) (offset s)
 | _ => s
 end.
Definition inst_decl_at p k d :=
 mkDecl (limiting d) (inst_stage_at p k (upper d)) (map (inst_stage_at p k) (lowers d)).
Definition insert_stage_val k (v : ord_w2) (B : nat -> ord_w2) i :=
 if i <? k then B i else if i =? k then v else B (i-1).
Definition subst_stage_val p k F B :=
 insert_stage_val k (eval_stage F B (lift_stage k 0 p)) B.

Lemma eval_inst_stage_at F B p k s :
 eval_stage F B (inst_stage_at p k s) =
 eval_stage F (subst_stage_val p k F B) s.
Proof.
 destruct s as [[n|[x|i]] off]; try reflexivity.
 unfold inst_stage_at,subst_stage_val,insert_stage_val; cbn [base].
 unfold eval_stage at 2; cbn [base offset].
 destruct (i <? k) eqn:E; [reflexivity|].
 destruct (i =? k) eqn:E'; [|reflexivity].
 apply eval_stage_offset_add.
Qed.
Lemma sat_decl_inst_stage_at F B p k w d :
 sat_decl F B w (inst_decl_at p k d) <-> sat_decl F (subst_stage_val p k F B) w d.
Proof.
 destruct d as [lim up lows]; unfold sat_decl,inst_decl_at; cbn [limiting upper lowers].
 rewrite eval_inst_stage_at, Forall_map.
 assert (E : Forall (fun s => ord_lt (eval_stage F B (inst_stage_at p k s)) w) lows <->
  Forall (fun s => ord_lt (eval_stage F (subst_stage_val p k F B) s) w) lows).
 { rewrite !Forall_forall; split; intros H s Hs; specialize (H s Hs);
   rewrite eval_inst_stage_at in *; exact H. }
 rewrite E; tauto.
Qed.
Lemma lift_stage_succ_amount p k :
 lift_stage (S k) 0 p = lift_stage 1 0 (lift_stage k 0 p).
Proof.
 destruct p as [[n|[x|i]] off]; try reflexivity.
 unfold lift_stage,lift_ref; simpl. f_equal. f_equal. f_equal. lia.
Qed.
Lemma stage_slice_subst_val_succ F B p k i :
 subst_stage_val p (S k) F B i =
 extend_local_val (B 0) (subst_stage_val p k F (fun j=>B (S j))) i.
Proof.
 destruct i as [|i]; [reflexivity|].
 unfold subst_stage_val,insert_stage_val,extend_local_val.
 cbn [Nat.ltb Nat.eqb].
 change ( (if i <? k then B (S i) else if i =? k then
    eval_stage F B (lift_stage (S k) 0 p) else B (S i-1)) =
   (if i <? k then B (S i) else if i =? k then
    eval_stage F (fun j=>B (S j)) (lift_stage k 0 p) else B (S (i-1)))).
 destruct (i <? k) eqn:E; [reflexivity|].
 destruct (i =? k) eqn:E'; [rewrite lift_stage_succ_amount,eval_lift_stage_tail; reflexivity|].
 apply Nat.ltb_ge in E; apply Nat.eqb_neq in E'.
 f_equal; lia.
Qed.

Record StageSlice (C D : Context) (p : StageExpr) (k : nat) : Prop := {
 slice_free : free_decls (stages C)=free_decls (stages D);
 slice_cursor : next_free (stages C)=next_free (stages D);
 slice_depth : depth_stage C = S (depth_stage D);
 slice_cutoff : k <= depth_stage D;
 slice_image_wf : StageWf D (lift_stage k 0 p);
 slice_pullback : forall F B, ValidStageVal D F B ->
   ValidStageVal C F (subst_stage_val p k F B)
}.

Lemma stage_wf_slice C D p k s :
 StageSlice C D p k -> StageWf C s -> StageWf D (inst_stage_at p k s).
Proof.
 intros H [Hsc Hf]. destruct s as [[n|[x|i]] off].
 - exact (conj Hsc I).
 - split; [exact Hsc|]. destruct Hf as [d [Hlt Hlook]].
   exists d; rewrite <- (slice_cursor _ _ _ _ H), <- (slice_free _ _ _ _ H); auto.
 - unfold inst_stage_at; cbn [base] in *.
   change (i <? depth_stage C = true) in Hsc.
   apply Nat.ltb_lt in Hsc; rewrite (slice_depth _ _ _ _ H) in Hsc.
   destruct (i <? k) eqn:E.
   + split; [|exact I].
     change (i <? depth_stage D = true).
     apply Nat.ltb_lt. apply Nat.ltb_lt in E.
     pose proof (slice_cutoff _ _ _ _ H); lia.
   + destruct (i =? k) eqn:E'.
     * apply stage_wf_offset. exact (slice_image_wf _ _ _ _ H).
     * split; [|exact I]. change (i-1 <? depth_stage D = true).
       apply Nat.ltb_lt. apply Nat.ltb_ge in E. apply Nat.eqb_neq in E'. lia.
Qed.

Lemma stage_decl_wf_slice C D p k d :
 StageSlice C D p k -> StageDeclWf C d -> StageDeclWf D (inst_decl_at p k d).
Proof.
 intros HS [Hup Hlo]. split; cbn [inst_decl_at upper lowers].
 - eapply stage_wf_slice; eauto.
 - rewrite Forall_map. eapply Forall_impl; [|exact Hlo]. intros; eapply stage_wf_slice; eauto.
Qed.
Lemma stage_le_slice C D p k s t :
 StageSlice C D p k -> StageLe C s t ->
 StageLe D (inst_stage_at p k s) (inst_stage_at p k t).
Proof.
 intros HS [Hs [Ht Hle]]. split; [eauto using stage_wf_slice|split; [eauto using stage_wf_slice|]].
 intros F B HV; rewrite !eval_inst_stage_at. apply Hle; eapply slice_pullback; eauto.
Qed.
Lemma stage_lt_slice C D p k s t :
 StageSlice C D p k -> StageLt C s t ->
 StageLt D (inst_stage_at p k s) (inst_stage_at p k t).
Proof.
 intros HS [Hs [Ht Hle]]. split; [eauto using stage_wf_slice|split; [eauto using stage_wf_slice|]].
 intros F B HV; rewrite !eval_inst_stage_at. apply Hle; eapply slice_pullback; eauto.
Qed.
Lemma stage_in_slice C D p k s d :
 StageSlice C D p k -> StageIn C s d -> StageIn D (inst_stage_at p k s) (inst_decl_at p k d).
Proof.
 intros HS [Hs [Hd Hin]]. split; [eauto using stage_wf_slice|split; [eauto using stage_decl_wf_slice|]].
 intros F B HV; rewrite eval_inst_stage_at, sat_decl_inst_stage_at.
 apply Hin; eapply slice_pullback; eauto.
Qed.
Lemma stage_inhabited_slice C D p k d :
 StageSlice C D p k -> Inhabited C d -> Inhabited D (inst_decl_at p k d).
Proof.
 intros HS [Hd Hinh]. split; [eauto using stage_decl_wf_slice|].
 intros F B HV.
 destruct (Hinh F _ (slice_pullback _ _ _ _ HS F B HV)) as [w Hw].
 exists w; now apply sat_decl_inst_stage_at.
Qed.
Lemma lift_stage_amount_zero p : lift_stage 0 0 p = p.
Proof. destruct p as [[n|[x|i]] off]; try reflexivity. unfold lift_stage,lift_ref; cbn; now rewrite Nat.add_0_r. Qed.
Lemma stage_slice_here C d p : StageIn C p d -> StageSlice (push_local (StageDomain d) C) C p 0.
Proof.
 intros [Hp [Hd Hin]]. constructor; simpl; auto.
 - lia.
 - rewrite lift_stage_amount_zero; exact Hp.
 - intros F B HV; unfold subst_stage_val,insert_stage_val; rewrite lift_stage_amount_zero.
   assert (E : forall i, extend_local_val (eval_stage F B p) B i =
     (if i <? 0 then B i else if i =? 0 then eval_stage F B p else B (i-1))).
   { intros [|i]; simpl; [reflexivity|now rewrite Nat.sub_0_r]. }
   apply (proj1 (valid_stage_ext _ F _ F _ (fun _=>eq_refl) E)).
   apply valid_stage_local_extend; auto.
Qed.
Lemma stage_wf_push_stage_lift C d s :
 StageWf C s -> StageWf (push_local (StageDomain d) C) (lift_stage 1 0 s).
Proof.
 intros [Hs Hf]; destruct s as [[n|[x|i]] off]; try exact (conj Hs Hf).
 split; [|exact I].
 change ((i+1) <? S (depth_stage C)=true).
 change ((i <? depth_stage C)=true) in Hs.
 apply Nat.ltb_lt in Hs; apply Nat.ltb_lt; lia.
Qed.
Lemma stage_slice_push_stage C D p k d :
 StageSlice C D p k ->
 StageSlice (push_local (StageDomain d) C) (push_local (StageDomain (inst_decl_at p k d)) D) p (S k).
Proof.
 intros HS. constructor; simpl.
 - exact (slice_free _ _ _ _ HS).
 - exact (slice_cursor _ _ _ _ HS).
 - change (S (depth_stage C)=S (S (depth_stage D))). now rewrite (slice_depth _ _ _ _ HS).
 - change (S k <= S (depth_stage D)); pose proof (slice_cutoff _ _ _ _ HS); lia.
 - rewrite lift_stage_succ_amount. apply stage_wf_push_stage_lift. exact (slice_image_wf _ _ _ _ HS).
 - intros F B HV.
   pose proof (valid_stage_local_tail _ _ _ _ HV) as HT.
   pose proof (valid_stage_local_new _ _ _ _ HV) as HN.
   assert (E : forall i, extend_local_val (B 0) (subst_stage_val p k F (fun j=>B (S j))) i = subst_stage_val p (S k) F B i).
   { intro i; symmetry; apply stage_slice_subst_val_succ. }
   apply (proj1 (valid_stage_ext _ F _ F _ (fun _=>eq_refl) E)).
   apply valid_stage_local_extend.
   + exact (slice_pullback _ _ _ _ HS F _ HT).
   + apply sat_decl_inst_stage_at in HN; exact HN.
Qed.
Lemma stage_slice_push_term C D p k A A' :
 StageSlice C D p k -> StageSlice (push_local (TermDomain A) C) (push_local (TermDomain A') D) p k.
Proof. intros H; destruct H; constructor; assumption. Qed.
Lemma stage_slice_project_keep C D p k mode :
 StageSlice C D p k -> seal_mask mode (Local Stage)=true ->
 StageSlice (project_ctx (Seal mode) C) (project_ctx (Seal mode) D) p k.
Proof.
 destruct mode as [[b t]|]; try discriminate; destruct b,t; try discriminate;
 intros H E; destruct H; constructor; assumption.
Qed.
Lemma stage_slice_project_drop C D p k mode :
 StageSlice C D p k -> seal_mask mode (Local Stage)=false ->
 stages (project_ctx (Seal mode) C)=stages (project_ctx (Seal mode) D).
Proof.
 destruct C as [[sf sc sl] tl],D as [[sf' sc' sl'] tl'].
 intros H; destruct H as [Hf Hc Hd Hk Hp Hv]; cbn in Hf,Hc; subst sf' sc'.
 destruct mode as [[b t]|]; try destruct b,t; intro E; try discriminate; reflexivity.
Qed.

Lemma sub_stage_atom_at p k kt s :
 sub_at Stage (stage p) k kt (stage s) = Some (stage (inst_stage_at p k s)).
Proof.
 destruct s as [[n|[x|i]] off]; try reflexivity.
 unfold sub_at,sub_at_raw; cbn [stage univ edit Algebraic.tape_para].
 unfold sub_leaf; cbn [local_index selected_depth fst inst_stage_at base offset].
 destruct (i <? k); [reflexivity|].
 destruct (i =? k); [|reflexivity].
 destruct p as [[n|[x|j]] offp]; reflexivity.
Qed.
Lemma sub_universe_at p k kt s :
 sub_at Stage (stage p) k kt (univ s) = Some (univ (inst_stage_at p k s)).
Proof.
 destruct s as [[n|[x|i]] off]; try reflexivity.
 unfold sub_at,sub_at_raw; cbn [stage univ edit Algebraic.tape_para].
 unfold sub_leaf; cbn [local_index selected_depth fst inst_stage_at base offset].
 destruct (i <? k); [reflexivity|].
 destruct (i =? k); [|reflexivity].
 destruct p as [[n|[x|j]] offp]; reflexivity.
Qed.
Lemma stage_check_slice C D p k d q :
 StageSlice C D p k -> StageCheck C d q ->
 exists q', StageCheck D (inst_decl_at p k d) q' /\
   match q with inl s => q'=inl (inst_stage_at p k s)
    | inr P => forall kt, exists P', sub_at Stage (stage p) k kt P=Some P' /\ q'=inr P' end.
Proof.
 intros HS. destruct q as [s|P].
 - intros [-> Hd]. exists (inl (inst_stage_at p k (upper d))). split; [split|]; auto.
   eapply stage_inhabited_slice; eauto.
 - intros [s [-> Hin]]. exists (inr (stage (inst_stage_at p k s))). split.
   + exists (inst_stage_at p k s); split; [reflexivity|eapply stage_in_slice; eauto].
   + intros kt; exists (stage (inst_stage_at p k s)); split; [apply sub_stage_atom_at|reflexivity].
Qed.

Lemma sub_stage_atom_slice p k s :
 sub Stage (stage p) k (stage s)=Some (stage (inst_stage_at p k s)).
Proof. apply sub_stage_atom_at. Qed.
Lemma sub_universe_slice p k s :
 sub Stage (stage p) k (univ s)=Some (univ (inst_stage_at p k s)).
Proof. apply sub_universe_at. Qed.
Lemma stage_check_slice_inl C D p k d s :
 StageSlice C D p k -> StageCheck C d (inl s) ->
 StageCheck D (inst_decl_at p k d) (inl (inst_stage_at p k s)).
Proof. intros HS [-> H]; split; [reflexivity|eapply stage_inhabited_slice; eauto]. Qed.
Lemma stage_check_slice_inr C D p k d P P' kt :
 StageSlice C D p k -> StageCheck C d (inr P) ->
 sub_at Stage (stage p) k kt P=Some P' ->
 StageCheck D (inst_decl_at p k d) (inr P').
Proof.
 intros HS [s [-> H]] E. rewrite sub_stage_atom_at in E; inversion E; subst.
 exists (inst_stage_at p k s); split; [reflexivity|eapply stage_in_slice; eauto].
Qed.
Print Assumptions stage_slice_push_stage.
Print Assumptions stage_inhabited_slice.

