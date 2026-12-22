(** * Non-vacuity of stage semantics in well-formed contexts. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Definition StageClosedBelow (k : D) (s : StageExpr) : Prop :=
  match base s with Ordinal _ => True | StageVar (FVar x) => d_lt x k | StageVar (BVar _) => False end.
Definition DeclClosedBelow k d := StageClosedBelow k (upper d) /\ Forall (StageClosedBelow k) (lowers d).
Definition FreeStageOrder C := Forall (fun kv => d_lt (fst kv) (next_free (stages C)) /\ DeclClosedBelow (fst kv) (snd kv)) (free_decls (stages C)).
Lemma d_lt_trans_native x y z : d_lt x y -> d_lt y z -> d_lt x z.
Proof. unfold d_lt,d_diff; lia. Qed.
Lemma d_lt_shift_native x y n : d_lt x y -> d_lt x (d_shift y (Z.of_nat n)).
Proof. unfold d_lt,d_diff,d_shift; simpl; lia. Qed.
Lemma d_lt_next_native x n : d_lt x (d_shift (d_shift x 1) (Z.of_nat n)).
Proof. unfold d_lt,d_diff,d_shift; simpl; lia. Qed.
Lemma d_eqb_true_native x y : d_eqb x y = true -> x = y.
Proof. destruct x,y. unfold d_eqb,d_diff; simpl. rewrite Z.eqb_eq. intros E. f_equal; lia. Qed.
Lemma d_eqb_false_lt_native x y : d_lt x y -> d_eqb x y = false.
Proof. unfold d_lt,d_eqb,d_diff; rewrite Z.eqb_neq; lia. Qed.
Lemma lookup_free_in_native {A} (G : list (D*A)) x d : lookup_free G x = Some d -> In (x,d) G.
Proof. induction G as [|[y e] G IH]; simpl; [discriminate|]. destruct (d_eqb x y) eqn:E; intros H.
 - apply d_eqb_true_native in E; subst; inversion H; auto.
 - right; auto.
Qed.
Lemma checked_stage_inhabited C d s : Check C (StageDomain d) (inl s) -> Inhabited C d.
Proof. intro H; inversion H; subst. simpl in *. tauto. Qed.
Lemma stage_wf_zero_closed C s : depth_stage C = 0 -> StageWf C s -> StageClosedBelow (next_free (stages C)) s.
Proof. intros E [Hw Hfree]. destruct s as [[n|[x|i]] off]; cbn [StageClosedBelow base]; auto.
 - destruct Hfree as [d [Hd _]]; exact Hd.
 - unfold stage_scoped,ref_scoped in Hw; cbn [base depth4] in Hw. rewrite E in Hw. apply Nat.ltb_lt in Hw; lia.
Qed.
Lemma decl_wf_zero_closed C d : depth_stage C = 0 -> StageDeclWf C d -> DeclClosedBelow (next_free (stages C)) d.
Proof. intros E [Hup Hlo]. split; [eapply stage_wf_zero_closed; eauto|].
 apply Forall_forall; intros s Hs. eapply stage_wf_zero_closed; [exact E|]. eapply Forall_forall; eauto.
Qed.
Lemma wfctx_free_order C : WfCtx C -> FreeStageOrder C.
Proof.
 intro H. induction H using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
 - constructor.
 - destruct d as [d|A].
   + unfold FreeStageOrder in *. cbn [push_free pad_ctx append_free pad_layer stages next_free free_decls]. constructor.
     * cbn. split; [apply d_lt_next_native|]. eapply decl_wf_zero_closed; [exact e|]. apply (proj1 (checked_stage_inhabited C d s c)).
     * apply Forall_forall; intros [x d'] Hx. apply Forall_forall with (x:=(x,d')) in IHWfCtx; [|exact Hx].
       cbn in *. destruct IHWfCtx as [Hlt Hclosed]; split; [|exact Hclosed]. apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 Hlt).
   + unfold FreeStageOrder in *. cbn [push_free pad_ctx pad_layer stages next_free free_decls].
     apply Forall_forall; intros [x v] Hx. apply Forall_forall with (x:=(x,v)) in IHWfCtx; [|exact Hx].
     cbn in *. destruct IHWfCtx as [Hlt Hclosed]; split; [apply d_lt_shift_native; exact Hlt|exact Hclosed].
 - destruct d; exact IHWfCtx.
Qed.

Definition extend_local_val (v : ord_w2) (B : nat -> ord_w2) i := match i with 0%nat => v | S j => B j end.
Definition extend_free_val (k : D) (v : ord_w2) (F : D -> ord_w2) x := if d_eqb x k then v else F x.
Lemma eval_lift_local_val F B v s : eval_stage F (extend_local_val v B) (lift_stage 1 0 s) = eval_stage F B s.
Proof. destruct s as [[n|[x|i]] off]; try reflexivity. unfold lift_stage,lift_ref,eval_stage; simpl. replace (i+1)%nat with (S i) by lia. reflexivity. Qed.
Lemma sat_decl_lift_local_val F B v w d : sat_decl F (extend_local_val v B) w (lift_decl 1 0 d) <-> sat_decl F B w d.
Proof.
 destruct d as [lim up lows]. unfold sat_decl,lift_decl; cbn [limiting upper lowers]. rewrite eval_lift_local_val.
 assert (E : Forall (fun low => ord_lt (eval_stage F (extend_local_val v B) low) w) (map (lift_stage 1 0) lows) <-> Forall (fun low => ord_lt (eval_stage F B low) w) lows).
 { rewrite Forall_map, !Forall_forall. split; intros H s Hs; specialize (H s Hs); try rewrite eval_lift_local_val in H; try rewrite eval_lift_local_val; exact H. }
 rewrite E. tauto.
Qed.
Lemma stage_closed_mono x y s : d_lt x y -> StageClosedBelow x s -> StageClosedBelow y s.
Proof. destruct s as [[n|[z|i]] off]; cbn [StageClosedBelow base]; intros H E; try contradiction; eauto using d_lt_trans_native. Qed.
Lemma decl_closed_mono x y d : d_lt x y -> DeclClosedBelow x d -> DeclClosedBelow y d.
Proof. intros H [Hup Hlo]. split; [eapply stage_closed_mono; eauto|]. apply Forall_forall; intros s Hs. eapply stage_closed_mono; [exact H|]. eapply Forall_forall; eauto. Qed.
Lemma eval_closed_free_val k v F B B' s : StageClosedBelow k s -> eval_stage (extend_free_val k v F) B' s = eval_stage F B s.
Proof. destruct s as [[n|[x|i]] off]; cbn [StageClosedBelow base eval_stage offset]; intros H; try reflexivity; [|contradiction]. change (ord_add (extend_free_val k v F x) off = ord_add (F x) off). unfold extend_free_val. rewrite d_eqb_false_lt_native; auto. Qed.
Lemma sat_decl_closed_free_val k v F B B' w d : DeclClosedBelow k d -> (sat_decl (extend_free_val k v F) B' w d <-> sat_decl F B w d).
Proof.
 intros [Hup Hlo]; unfold sat_decl. rewrite (eval_closed_free_val k v F B B' (upper d) Hup).
 assert (E : Forall (fun low => ord_lt (eval_stage (extend_free_val k v F) B' low) w) (lowers d) <-> Forall (fun low => ord_lt (eval_stage F B low) w) (lowers d)).
 { rewrite !Forall_forall. split; intros HH s Hs.
   - specialize (HH s Hs). rewrite (eval_closed_free_val k v F B B' s) in HH; [exact HH|eapply Forall_forall; eauto].
   - rewrite (eval_closed_free_val k v F B B' s); [apply HH; exact Hs|eapply Forall_forall; eauto]. }
 rewrite E; tauto.
Qed.
Lemma valid_stage_local_extend C F B v d : ValidStageVal C F B -> sat_decl F B v d -> ValidStageVal (push_local (StageDomain d) C) F (extend_local_val v B).
Proof.
 intros [Hfree Hloc] Hnew. split.
 - exact Hfree.
 - intros i d' Hi Hl. destruct i as [|i].
   + change (Some (lift_decl 1 0 d) = Some d') in Hl. inversion Hl; subst. apply (proj2 (sat_decl_lift_local_val F B v v d)); exact Hnew.
   + change (option_map (lift_decl 1 0) (lookup_local (lift_decl 1 0) (local_decls (stages C)) i) = Some d') in Hl.
     destruct (lookup_local (lift_decl 1 0) (local_decls (stages C)) i) as [d0|] eqn:E; [|discriminate].
     inversion Hl; subst. apply (proj2 (sat_decl_lift_local_val F B v (B i) d0)). apply Hloc with (i:=i); [|exact E].
     change (S i < S (depth_stage C))%nat in Hi. lia.
Qed.
Lemma valid_stage_free_extend C F B v d rs rt : depth_stage C = 0 -> FreeStageOrder C -> DeclClosedBelow (next_free (stages C)) d -> ValidStageVal C F B -> sat_decl F B v d -> ValidStageVal (pad_ctx rs rt (push_free (StageDomain d) C)) (extend_free_val (next_free (stages C)) v F) B.
Proof.
 intros Hz Horder Hd [Hfree Hloc] Hnew. split.
 - intros x d' Hx Hlookup. change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x) = Some d') in Hlookup.
   destruct (d_eqb x (next_free (stages C))) eqn:E.
   + inversion Hlookup; subst d'. apply d_eqb_true_native in E; subst x.
     change (sat_decl (extend_free_val (next_free (stages C)) v F) (fun _ => ord_zero) (extend_free_val (next_free (stages C)) v F (next_free (stages C))) d).
     replace (extend_free_val (next_free (stages C)) v F (next_free (stages C))) with v.
     * apply (proj2 (sat_decl_closed_free_val _ _ _ B _ _ _ Hd)); exact Hnew.
     * unfold extend_free_val,d_eqb,d_diff. rewrite Z.sub_diag; reflexivity.
   + pose proof (lookup_free_in_native _ _ _ Hlookup) as Hin. unfold FreeStageOrder in Horder. apply Forall_forall with (x:=(x,d')) in Horder; [|exact Hin]. destruct Horder as [Hlt Hclose]; cbn in *.
     change (sat_decl (extend_free_val (next_free (stages C)) v F) (fun _ => ord_zero) (extend_free_val (next_free (stages C)) v F x) d').
     replace (extend_free_val (next_free (stages C)) v F x) with (F x) by (unfold extend_free_val; rewrite E; reflexivity).
     apply (proj2 (sat_decl_closed_free_val _ _ _ (fun _ => ord_zero) _ _ _ (decl_closed_mono _ _ _ Hlt Hclose))). eapply Hfree; eauto.
 - intros i d' Hi Hl. change (i < depth_stage C)%nat in Hi. lia.
Qed.
Lemma valid_stage_free_term_pad C F B A rs rt : depth_stage C = 0 -> FreeStageOrder C -> ValidStageVal C F B -> ValidStageVal (pad_ctx rs rt (push_free (TermDomain A) C)) F B.
Proof.
 intros Hzero Horder [Hfree Hloc]. split.
 - intros x d Hlt Hlookup. change (lookup_free (free_decls (stages C)) x = Some d) in Hlookup.
   pose proof (lookup_free_in_native _ _ _ Hlookup) as Hin. unfold FreeStageOrder in Horder. apply Forall_forall with (x:=(x,d)) in Horder; [|exact Hin]. destruct Horder as [Hkey _]; eapply Hfree; eauto.
 - intros i d Hi Hl. change (i < depth_stage C)%nat in Hi. lia.
Qed.
Theorem wfctx_stage_val_inhabited C : WfCtx C -> exists F B, ValidStageVal C F B.
Proof.
 intro H. induction H using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
 - exists (fun _ => ord_zero),(fun _ => ord_zero). split.
   + intros x d Hlt Hl; discriminate.
   + intros i d Hi Hl; discriminate.
 - destruct IHWfCtx as [F [B HV]]. destruct d as [d|A].
   + pose proof (checked_stage_inhabited C d s c) as [HD Hi]. destruct (Hi F B HV) as [v Hsat]. exists (extend_free_val (next_free (stages C)) v F), B. eapply valid_stage_free_extend; eauto using wfctx_free_order,decl_wf_zero_closed.
   + exists F,B. eapply valid_stage_free_term_pad; eauto using wfctx_free_order.
 - destruct IHWfCtx as [F [B HV]]. destruct d as [d|A].
   + pose proof (checked_stage_inhabited C d s c) as [_ Hi]. destruct (Hi F B HV) as [v Hsat]. exists F,(extend_local_val v B). apply valid_stage_local_extend; auto.
   + exists F,B; exact HV.
Qed.

Theorem typing_context_wf C M T : HasType C M T -> WfCtx C.
Proof.
  intro HT. induction HT using hastype_ind with
    (P := fun _ _ => True) (P0 := fun C _ _ _ => WfCtx C);
    auto.
Qed.

Theorem stage_lt_irrefl C s : WfCtx C -> ~ StageLt C s s.
Proof.
  intros HW [_ [_ HH]].
  destruct (wfctx_stage_val_inhabited C HW) as [F [B HV]].
  specialize (HH F B HV). unfold ord_lt,ord_le,ord_add in HH; simpl in HH; lia.
Qed.
