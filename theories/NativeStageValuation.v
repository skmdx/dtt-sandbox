(** Common semantic transport of stage formation, membership, and order.
    A single valuation pullback transports every expression of a domain. *)
From Stdlib Require Import List.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.

(** A semantic action on stage membership: one target valuation pulls
    back to a single source valuation, agreeing on every stage image.
    In particular the same pullback works for all bounds of a domain. *)
Record StageMembershipAction (C D : Context) (f : StageExpr -> StageExpr) : Prop := {
  stage_action_wf : forall s, StageWf C s -> StageWf D (f s);
  stage_action_pullback : forall F B, ValidStageVal D F B ->
    exists G H, ValidStageVal C G H /\
      forall s, eval_stage F B (f s)=eval_stage G H s
}.

Definition map_stage_decl (f : StageExpr -> StageExpr) (d : StageDecl) : StageDecl :=
  mkDecl (limiting d) (f (upper d)) (map f (lowers d)).
Lemma map_stage_decl_id d : map_stage_decl (fun s=>s) d=d.
Proof. destruct d; unfold map_stage_decl; simpl; now rewrite map_id. Qed.
Lemma stage_action_decl_wf C D f d :
  StageMembershipAction C D f -> StageDeclWf C d -> StageDeclWf D (map_stage_decl f d).
Proof.
  intros H [Hu Hl]; split; cbn [map_stage_decl upper lowers].
  - now apply (stage_action_wf _ _ _ H).
  - rewrite Forall_map. eapply Forall_impl; [|exact Hl].
    intros s Hs; now apply (stage_action_wf _ _ _ H).
Qed.
Lemma sat_decl_stage_action F B G H f v d :
  (forall s, eval_stage F B (f s)=eval_stage G H s) ->
  sat_decl F B v (map_stage_decl f d) <-> sat_decl G H v d.
Proof.
  intro E. unfold sat_decl,map_stage_decl; cbn [limiting upper lowers].
  rewrite E,Forall_map,!Forall_forall.
  setoid_rewrite E; reflexivity.
Qed.
Theorem stage_action_member C D f s d :
  StageMembershipAction C D f -> StageIn C s d ->
  StageIn D (f s) (map_stage_decl f d).
Proof.
  intros A [Hs [Hd Hval]]. split; [now apply (stage_action_wf _ _ _ A)|].
  split; [eapply stage_action_decl_wf; eauto|].
  intros F B HV. destruct (stage_action_pullback _ _ _ A F B HV) as [G [H [HG E]]].
  rewrite E. apply (proj2 (sat_decl_stage_action _ _ _ _ _ _ _ E)); auto.
Qed.
Theorem stage_action_formation C D f d :
  StageMembershipAction C D f -> Inhabited C d -> Inhabited D (map_stage_decl f d).
Proof.
  intros A [Hd HI]; split; [eapply stage_action_decl_wf; eauto|].
  intros F B HV. destruct (stage_action_pullback _ _ _ A F B HV) as [G [H [HG E]]].
  destruct (HI G H HG) as [v Hv]. exists v.
  exact (proj2 (sat_decl_stage_action _ _ _ _ _ _ _ E) Hv).
Qed.
Theorem stage_action_le C D f s t :
  StageMembershipAction C D f -> StageLe C s t -> StageLe D (f s) (f t).
Proof.
  intros A [Hs [Ht HV]]. split; [now apply (stage_action_wf _ _ _ A)|].
  split; [now apply (stage_action_wf _ _ _ A)|].
  intros F B HD. destruct (stage_action_pullback _ _ _ A F B HD) as [G [H [HG E]]].
  rewrite !E; auto.
Qed.
Theorem stage_action_lt C D f s t :
  StageMembershipAction C D f -> StageLt C s t -> StageLt D (f s) (f t).
Proof.
  intros A [Hs [Ht HV]]. split; [now apply (stage_action_wf _ _ _ A)|].
  split; [now apply (stage_action_wf _ _ _ A)|].
  intros F B HD. destruct (stage_action_pullback _ _ _ A F B HD) as [G [H [HG E]]].
  rewrite !E; auto.
Qed.
Theorem stage_action_compose C D E f g :
  StageMembershipAction C D f -> StageMembershipAction D E g ->
  StageMembershipAction C E (fun s => g (f s)).
Proof.
  intros A B; constructor.
  - intros s H; now apply (stage_action_wf _ _ _ B), (stage_action_wf _ _ _ A).
  - intros F V HV. destruct (stage_action_pullback _ _ _ B F V HV) as [G [W [HG Eg]]].
    destruct (stage_action_pullback _ _ _ A G W HG) as [R [S [HR Ef]]].
    exists R,S; split; [exact HR|]. intro s; now rewrite Eg,Ef.
Qed.

Lemma map_stage_decl_compose f g d :
  map_stage_decl g (map_stage_decl f d)=map_stage_decl (fun s=>g (f s)) d.
Proof. destruct d; unfold map_stage_decl; simpl; rewrite map_map; reflexivity. Qed.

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

(** Projecting a well-formed context through any seal preserves well-formedness. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.

Lemma stage_check_stage_layer_eq C C' D q :
  stages C=stages C' -> StageCheck C D q <-> StageCheck C' D q.
Proof. destruct C,C'; simpl; intro E; subst; reflexivity. Qed.

Lemma native_pad_ctx_assoc C rs rt qs qt :
  pad_ctx qs qt (pad_ctx rs rt C)=pad_ctx (rs+qs) (rt+qt) C.
Proof.
  destruct C as [[sf [sc] sl] [tf [tc] tl]].
  unfold pad_ctx,pad_layer,d_shift; simpl; f_equal; f_equal; f_equal; lia.
Qed.
Lemma native_wfctx_pad_empty_locals C rs rt :
  WfCtx C -> depth_stage C=0 -> depth_term C=0 -> WfCtx (pad_ctx rs rt C).
Proof.
  intros H; destruct H; intros Hs Ht.
  - apply ctx_emp.
  - rewrite native_pad_ctx_assoc; eapply ctx_free_pad; eauto.
  - destruct d; discriminate.
Qed.
Lemma project_emp_none C : project_ctx (Seal None) C = emp_ctx d0 d0.
Proof. destruct C; reflexivity. Qed.

Theorem native_project_wf C : WfCtx C -> forall mode, WfCtx (project_ctx (Seal mode) C).
Proof.
  intro H. induction H using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
  - intros [[ks kt]|]; try destruct ks,kt; apply ctx_emp.
  - intros [[ks kt]|]; [|rewrite project_emp_none; apply ctx_emp].
    destruct C as [[sg si sl] [tg ti tl]].
    change (length sl=0%nat) in e. change (length tl=0%nat) in e0.
    apply length_zero_iff_nil in e,e0; subst sl tl.
    destruct d as [D|A].
    + assert (HP : WfCtx (project_ctx (Seal (Some (ks,kt))) (mkContext (mkLayer sg si []) (mkLayer tg ti [])))) by apply IHWfCtx.
      assert (HE : stages (mkContext (mkLayer sg si []) (mkLayer tg ti [])) =
          stages (project_ctx (Seal (Some (ks,kt))) (mkContext (mkLayer sg si []) (mkLayer tg ti [])))).
      { destruct ks,kt; reflexivity. }
      assert (HD : Check (project_ctx (Seal (Some (ks,kt))) (mkContext (mkLayer sg si []) (mkLayer tg ti [])))
         (StageDomain D) (inl s)).
      { inversion c; subst. apply check_stg; [exact HP|].
        apply (proj1 (stage_check_stage_layer_eq _ _ _ _ HE)); assumption. }
      destruct ks,kt.
      all: first [exact (ctx_free_pad _ (StageDomain D) s rs rt HP eq_refl eq_refl HD) |
                  exact (ctx_free_pad _ (StageDomain D) s rs 0 HP eq_refl eq_refl HD)].
    + destruct kt.
      * destruct ks; eapply ctx_free_pad; eauto; reflexivity.
      * change (WfCtx (pad_ctx rs 0 (project_ctx (Seal (Some (ks,false))) (mkContext (mkLayer sg si []) (mkLayer tg ti []))))).
        apply native_wfctx_pad_empty_locals; [apply IHWfCtx|destruct ks; reflexivity|reflexivity].
  - intros [[ks kt]|]; [|rewrite project_emp_none; apply ctx_emp].
    destruct d as [D|A].
    + destruct ks.
      * assert (HP : WfCtx (project_ctx (Seal (Some (true,kt))) C)) by apply IHWfCtx.
        change (WfCtx (push_local (StageDomain D) (project_ctx (Seal (Some (true,kt))) C))).
        eapply ctx_local; [exact HP|].
        inversion c; subst; apply check_stg; [exact HP|].
        assert (HE : stages C = stages (project_ctx (Seal (Some (true,kt))) C)) by (destruct kt,C as [[] []]; reflexivity).
        apply (proj1 (stage_check_stage_layer_eq _ _ _ _ HE)); exact H3.
      * change (WfCtx (project_ctx (Seal (Some (false,kt))) C)); apply IHWfCtx.
    + change (WfCtx (project_ctx (Seal (Some (ks,kt))) C)); apply IHWfCtx.
Qed.

(** * Uniform finite tier bounds for all valuations of a well-formed native
    context. Every declaration is bounded by a finite earlier stage expression. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.

Lemma eval_lift_stage_tail F B s :
 eval_stage F B (lift_stage 1 0 s) = eval_stage F (fun i => B (S i)) s.
Proof.
 destruct s as [[n|[x|i]] off]; try reflexivity.
 unfold eval_stage,lift_stage,lift_ref; simpl.
 replace (i+1)%nat with (S i) by lia; reflexivity.
Qed.

Lemma sat_decl_lift_stage_tail F B v d :
 sat_decl F B v (lift_decl 1 0 d) <-> sat_decl F (fun i => B (S i)) v d.
Proof.
 destruct d as [lim up lows]; unfold sat_decl,lift_decl; cbn [limiting upper lowers].
 rewrite eval_lift_stage_tail.
 assert (E : Forall (fun low => ord_lt (eval_stage F B low) v) (map (lift_stage 1 0) lows)
  <-> Forall (fun low => ord_lt (eval_stage F (fun i => B (S i)) low) v) lows).
 { rewrite Forall_map,!Forall_forall. split; intros H s Hs; specialize (H s Hs);
   try rewrite eval_lift_stage_tail in H; try rewrite eval_lift_stage_tail; exact H. }
 rewrite E; tauto.
Qed.

Lemma valid_stage_local_tail C d F B :
 ValidStageVal (push_local (StageDomain d) C) F B ->
 ValidStageVal C F (fun i => B (S i)).
Proof.
 intros [HF HL]; split; [exact HF|].
 intros i e Hi He. specialize (HL (S i) (lift_decl 1 0 e)).
 assert (Hlen : S i < depth_stage (push_local (StageDomain d) C)) by (change (S i < S (depth_stage C)); lia).
 assert (Hlook : lookup_local (lift_decl 1 0) (local_decls (stages (push_local (StageDomain d) C))) (S i) =
                 Some (lift_decl 1 0 e)).
 { change (option_map (lift_decl 1 0) (lookup_local (lift_decl 1 0) (local_decls (stages C)) i) = Some (lift_decl 1 0 e)).
   now rewrite He. }
 specialize (HL Hlen Hlook).
 apply sat_decl_lift_stage_tail; exact HL.
Qed.
Lemma valid_stage_local_new C d F B :
 ValidStageVal (push_local (StageDomain d) C) F B ->
 sat_decl F (fun i => B (S i)) (B 0) d.
Proof.
 intros [_ HL]. apply sat_decl_lift_stage_tail.
 apply (HL 0 (lift_decl 1 0 d)); [change (0 < S (depth_stage C)); lia|reflexivity].
Qed.

Lemma valid_stage_zerodepth_irrel C F B B' :
 depth_stage C=0 -> ValidStageVal C F B -> ValidStageVal C F B'.
Proof. intros E [HF HL]; split; [exact HF|intros i d Hi Hli; lia]. Qed.

Lemma valid_stage_free_old C d rs rt F B :
 depth_stage C = 0 ->
 ValidStageVal (pad_ctx rs rt (push_free d C)) F B ->
 ValidStageVal C F B.
Proof.
 intros Hz [HF HL]; split; [|intros i e Hi Hli; lia].
 intros x e Hlt Hlook. destruct d as [d|A].
 - eapply HF.
   + change (d_lt x (d_shift (d_shift (next_free (stages C)) 1) (Z.of_nat rs))).
     apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 Hlt).
   + change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x) = Some e).
     rewrite (d_eqb_false_lt_native _ _ Hlt); exact Hlook.
 - eapply HF.
   + change (d_lt x (d_shift (next_free (stages C)) (Z.of_nat rs))). now apply d_lt_shift_native.
   + exact Hlook.
Qed.

Lemma valid_stage_free_new C d rs rt F B :
 ValidStageVal (pad_ctx rs rt (push_free (StageDomain d) C)) F B ->
 sat_decl F (fun _ => ord_zero) (F (next_free (stages C))) d.
Proof.
 intros [HF _]. eapply HF.
 - change (d_lt (next_free (stages C)) (d_shift (d_shift (next_free (stages C)) 1) (Z.of_nat rs))).
   apply d_lt_next_native.
 - change ((if d_eqb (next_free (stages C)) (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) (next_free (stages C))) = Some d).
   unfold d_eqb,d_diff; rewrite Z.sub_diag; reflexivity.
Qed.

Lemma lookup_local_exists {A} (f : A -> A) l i :
 i < length l -> exists d, lookup_local f l i = Some d.
Proof.
 revert i; induction l as [|x xs IH]; intros [|i] Hi; simpl in *; try lia.
 - eexists; reflexivity.
 - destruct (IH i) as [d E]; [lia|]. rewrite E; eexists; reflexivity.
Qed.

Definition ContextTierBound C k : Prop :=
 forall F B, ValidStageVal C F B ->
 (forall x d, d_lt x (next_free (stages C)) ->
   lookup_free (free_decls (stages C)) x = Some d -> ord_tier (F x) < k) /\
 (forall i, i < depth_stage C -> ord_tier (B i) < k).

Definition stage_constant_bound s :=
 match base s with Ordinal n => S n | _ => 0 end.

Lemma stage_wf_eval_tier_bound C k s F B :
 ContextTierBound C k -> StageWf C s -> ValidStageVal C F B ->
 ord_tier (eval_stage F B s) < Nat.max k (stage_constant_bound s).
Proof.
 intros HC [Hsc Hwf] Hval. destruct (HC F B Hval) as [HF HL].
 destruct s as [[n|[x|i]] off].
 - cbn [eval_stage ord_add ord_lim ord_tier stage_constant_bound base offset]. lia.
 - destruct Hwf as [d [Hlt Hlook]]. pose proof (HF x d Hlt Hlook) as H.
   cbn [eval_stage ord_add ord_tier stage_constant_bound base offset]. lia.
 - change ((i <? depth_stage C)%nat = true) in Hsc.
   apply Nat.ltb_lt in Hsc. pose proof (HL i Hsc) as H.
   cbn [eval_stage ord_add ord_tier stage_constant_bound base offset]. lia.
Qed.

Lemma ord_lt_tier_le v w : ord_lt v w -> ord_tier v <= ord_tier w.
Proof. destruct v,w; unfold ord_lt,ord_le,ord_add; simpl; lia. Qed.

Lemma free_lookup_key_below C x d :
 FreeStageOrder C -> lookup_free (free_decls (stages C)) x = Some d ->
 d_lt x (next_free (stages C)).
Proof.
 intros H E. pose proof (lookup_free_in_native _ _ _ E) as Hin.
 unfold FreeStageOrder in H. apply Forall_forall with (x:=(x,d)) in H; [|exact Hin].
 exact (proj1 H).
Qed.

Theorem wfctx_stage_tier_bound C : WfCtx C -> exists k, ContextTierBound C k.
Proof.
 intro H; induction H using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
 - exists 0. intros F B HV; split.
   + intros x d Hlt Hlookup; discriminate.
   + intros i Hi; inversion Hi.
 - destruct IHWfCtx as [k HC].
   pose proof (wfctx_free_order C H) as Horder.
   destruct d as [d|A].
   + exists (Nat.max k (stage_constant_bound (upper d))).
     intros F B HV. pose proof (valid_stage_free_old C (StageDomain d) rs rt F B e HV) as Hold.
     pose proof (valid_stage_zerodepth_irrel C F B (fun _=>ord_zero) e Hold) as Hold0.
     pose proof (checked_stage_inhabited C d s c) as [[Hup _] _].
     pose proof (stage_wf_eval_tier_bound _ _ _ _ _ HC Hup Hold0) as Hupbound.
     pose proof (valid_stage_free_new C d rs rt F B HV) as [_ [Hnew _]].
     destruct (HC F B Hold) as [HF HL].
     split.
     * intros x d' Hlt Hlook.
       change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x) = Some d') in Hlook.
       destruct (d_eqb x (next_free (stages C))) eqn:E.
       -- apply d_eqb_true_native in E; subst x. apply ord_lt_tier_le in Hnew. lia.
       -- pose proof (free_lookup_key_below _ _ _ Horder Hlook) as Hkey.
          pose proof (HF x d' Hkey Hlook); lia.
     * intros i Hi. change (i < depth_stage C) in Hi; lia.
   + exists k. intros F B HV.
     pose proof (valid_stage_free_old C (TermDomain A) rs rt F B e HV) as Hold.
     destruct (HC F B Hold) as [HF HL]; split.
     * intros x d' Hlt Hlook. change (lookup_free (free_decls (stages C)) x = Some d') in Hlook.
       apply HF with (d:=d'); [eapply free_lookup_key_below; eauto|exact Hlook].
     * intros i Hi; apply HL; exact Hi.
 - destruct IHWfCtx as [k HC]. destruct d as [d|A].
   + exists (Nat.max k (stage_constant_bound (upper d))).
     intros F B HV.
     pose proof (valid_stage_local_tail C d F B HV) as Hold.
     pose proof (checked_stage_inhabited C d s c) as [[Hup _] _].
     pose proof (stage_wf_eval_tier_bound _ _ _ _ _ HC Hup Hold) as Hupbound.
     pose proof (valid_stage_local_new C d F B HV) as [_ [Hnew _]].
     destruct (HC F (fun i=>B (S i)) Hold) as [HF HL].
     split.
     * intros x d' Hlt Hlook.
       pose proof (HF x d' Hlt Hlook); lia.
     * intros [|i] Hi.
       -- apply ord_lt_tier_le in Hnew. lia.
       -- change (S i < S (depth_stage C)) in Hi. assert (E : i < depth_stage C) by lia.
          pose proof (HL i E); simpl in *; lia.
   + exists k. intros F B HV. exact (HC F B HV).
Qed.
Theorem stage_wf_uniform_tier C s :
 WfCtx C -> StageWf C s ->
 exists k, forall F B, ValidStageVal C F B -> ord_tier (eval_stage F B s) < k.
Proof.
 intros HW Hs. destruct (wfctx_stage_tier_bound C HW) as [k HC].
 exists (Nat.max k (stage_constant_bound s)). intros F B HV. eapply stage_wf_eval_tier_bound; eauto.
Qed.

Definition literal_limit k := mkStage (Ordinal k) 0.
Lemma literal_limit_wf C k : StageWf C (literal_limit k).
Proof. split; [reflexivity|exact I]. Qed.
Theorem stage_wf_uniform_limit C s :
 WfCtx C -> StageWf C s -> exists k, StageLt C s (literal_limit k).
Proof.
 intros HW Hs. destruct (stage_wf_uniform_tier C s HW Hs) as [k HK].
 exists k; split; [exact Hs|split; [apply literal_limit_wf|]].
 intros F B HV. specialize (HK F B HV). unfold ord_lt,ord_le,ord_add.
 left. cbn [literal_limit eval_stage ord_lim ord_add ord_tier base offset]. exact HK.
Qed.
