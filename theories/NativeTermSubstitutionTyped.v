(** Typed removal of a local term declaration by capture-avoiding substitution. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeTermWeakening NativeStageWeakening NativeContextProjection
  NativeTypingScope NativeTypingScopeTransfer NativeStageValuation NativeCanonicityScope
  NativeCanonicityShapes NativeCanonicityProgress NativeClosureCongruence NativeInstantiationAlgebra
  NativeOpenClosure NativeTypingTransport Internal.ReductionTransport Internal.OperationTransport Internal.TapeEncoding Internal.EncodingEquivalence Canonicity.
From VTape Require Internal.TapeScope Internal.TapeConfluence Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition tsub p d2 d4 := sub_at Term p d2 d4.
Definition tsub_domain p d2 d4 d :=
  match d with StageDomain D=>Some (StageDomain D)
  | TermDomain A=>option_map TermDomain (tsub p d2 d4 A) end.
Definition tsub_query p d2 d4 (q:Query) :=
  match q with inl s=>Some (inl s) | inr P=>option_map inr (tsub p d2 d4 P) end.

Inductive TermSubCtx (p:tm) : nat -> nat -> Context -> Context -> Prop :=
| tsc_here C A : WfCtx (push_local (TermDomain A) C) -> HasType C p A ->
    TermSubCtx p 0 0 (push_local (TermDomain A) C) C
| tsc_term d2 d4 C C' A A' s :
    TermSubCtx p d2 d4 C C' -> Check C (TermDomain A) (inl s) ->
    tsub p d2 d4 A=Some A' -> Check C' (TermDomain A') (inl s) ->
    TermSubCtx p d2 (S d4) (push_local (TermDomain A) C) (push_local (TermDomain A') C')
| tsc_stage d2 d4 C C' D s :
    TermSubCtx p d2 d4 C C' -> Check C (StageDomain D) (inl s) ->
    Check C' (StageDomain D) (inl s) ->
    TermSubCtx p (S d2) d4 (push_local (StageDomain D) C) (push_local (StageDomain D) C').

Lemma tsc_wf p d2 d4 C C' : TermSubCtx p d2 d4 C C' -> WfCtx C /\ WfCtx C'.
Proof.
  induction 1.
  - pose proof (typing_context_wf _ _ _ H0) as HW. split; [exact H|exact HW].
  - destruct IHTermSubCtx; split; eapply ctx_local; eauto.
  - destruct IHTermSubCtx; split; eapply ctx_local; eauto.
Qed.
Lemma tsc_arg_raw p d2 d4 C C' : TermSubCtx p d2 d4 C C' -> raw_wf p.
Proof. induction 1; auto. exact (proj1 (native_typing_raw_wf _ _ _ H0)). Qed.
Lemma tsc_stages p d2 d4 C C' : TermSubCtx p d2 d4 C C' -> stages C=stages C'.
Proof. induction 1; simpl; congruence. Qed.
Lemma tsc_free p d2 d4 C C' : TermSubCtx p d2 d4 C C' ->
  free_decls (terms C)=free_decls (terms C') /\ next_free (terms C)=next_free (terms C').
Proof. induction 1; simpl; auto. Qed.
Lemma tsc_project p d2 d4 C C' mode : TermSubCtx p d2 d4 C C' ->
  project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Proof.
  intro H. pose proof (tsc_stages _ _ _ _ _ H) as Es. pose proof (tsc_free _ _ _ _ _ H) as [Ef Ec].
  destruct C as [ss [tf tc tl]],C' as [ss' [tf' tc' tl']].
  cbn in Es,Ef,Ec; subst ss' tf' tc'. destruct mode as [[u v]|]; try destruct u,v; reflexivity.
Qed.

Lemma tsub_total p d2 d4 M : raw_wf p -> structuralb M=true ->
  exists U, tsub p d2 d4 M=Some U /\ structuralb U=true.
Proof. intros Hp HM; unfold tsub; apply native_sub_at_total; [now apply raw_wf_structural|exact HM]. Qed.
Lemma tsub_stage_leaf p d2 d4 s : tsub p d2 d4 (stage s)=Some (stage s).
Proof. reflexivity. Qed.
Lemma tsub_univ p d2 d4 s : tsub p d2 d4 (univ s)=Some (univ s).
Proof. reflexivity. Qed.
Lemma tsub_free_var p d2 d4 x : tsub p d2 d4 (var (FVar x))=Some (var (FVar x)).
Proof. reflexivity. Qed.
Lemma tsub_var_zero p : raw_wf p -> tsub p 0 0 (var (BVar 0))=Some p.
Proof. intro H; exact (sub_term_var0_structural p (raw_wf_structural _ H)). Qed.
Lemma tsub_var_succ p i : tsub p 0 0 (var (BVar (S i)))=Some(var (BVar i)).
Proof. unfold tsub,sub_at,sub_at_raw,checked,bind_opt,var; cbn [edit Algebraic.tape_para sub_leaf local_index selected_depth set_local_index]; simpl; now rewrite Nat.sub_0_r. Qed.
Lemma tsub_var_zero_under p d2 d4 : tsub p d2 (S d4) (var (BVar 0))=Some(var (BVar 0)).
Proof. reflexivity. Qed.

Lemma tsub_cancel_lift p M d2 d4 : structuralb M=true ->
  tsub p d2 d4 (lift Term 1 d4 M)=Some M.
Proof.
  intro HM; unfold tsub; rewrite sub_at_reference.
  apply ReductionBridge.sub_at_erase; split; [exact HM|].
  rewrite native_lift_erase; symmetry. apply TapeScope.sub_at_lift_cancel_4.
  now apply structural_equiv.
Qed.
Lemma tsub_lift_term p M U d2 d4 : structuralb M=true ->
  tsub p d2 d4 M=Some U ->
  tsub p d2 (S d4) (lift Term 1 0 M)=Some(lift Term 1 0 U).
Proof.
  intros HM E; unfold tsub in *; rewrite sub_at_reference in E |- *.
  apply ReductionBridge.sub_at_erase in E as [Hw E].
  apply ReductionBridge.sub_at_erase; split; [now apply lift_structural_native|].
  rewrite !native_lift_erase,E.
  replace (S d4) with (d4+1) by lia.
  apply TapeScope.lift_sub_at_4_le; [now apply structural_equiv|lia].
Qed.
Lemma tsub_lift_stage p M U d2 d4 : structuralb M=true ->
  tsub p d2 d4 M=Some U ->
  tsub p (S d2) d4 (lift Stage 1 0 M)=Some(lift Stage 1 0 U).
Proof.
  intros HM E; unfold tsub in *; rewrite sub_at_reference in E |- *.
  apply ReductionBridge.sub_at_erase in E as [Hw E].
  apply ReductionBridge.sub_at_erase; split; [now apply lift_structural_native|].
  rewrite !native_lift_erase,E.
  replace (S d2) with (d2+1) by lia.
  apply TapeScope.lift_2_sub_at_4_le; [now apply structural_equiv|lia].
Qed.
Lemma tsub_absent_term p d2 d4 M a fs m ft n :
  scoped a (depth4 fs m ft n) M=true -> n<=d4 ->
  tsub p d2 d4 M=Some M.
Proof.
  intros H Hn; unfold tsub; rewrite sub_at_reference.
  apply ReductionBridge.sub_at_erase; split; [eapply scoped_structural; exact H|].
  symmetry. exact (TapeScope.sub_at_4_scoped_id (erase p) (erase M) (sort_num a) fs m ft n d2 d4
    (proj1 (native_scoped_equiv _ _ _) H) Hn).
Qed.

Lemma wfctx_ctx_scope C : WfCtx C -> ContextScope C.
Proof. exact (proj1 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped native_sub_stage_scoped native_sub_term_scoped) C). Qed.
Lemma local_lookup_structural_from_wf C i T : WfCtx C ->
  lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some T -> structuralb T=true.
Proof.
  intros HW E. apply wfctx_ctx_scope in HW as [_ HL].
  eapply scoped_structural. exact (lookup_local_scoped native_lift_term_scoped _ _ _ _ _ _ HL E).
Qed.

Lemma tsc_stage_check p d2 d4 C C' D q : TermSubCtx p d2 d4 C C' ->
  StageCheck C D q -> StageCheck C' D q.
Proof.
  intro H. pose proof (tsc_stages _ _ _ _ _ H) as E.
  destruct C,C'; cbn in E; subst; exact (fun H=>H).
Qed.
Lemma tsc_stage_le p d2 d4 C C' s t : TermSubCtx p d2 d4 C C' ->
  StageLe C s t -> StageLe C' s t.
Proof.
  intro H. pose proof (tsc_stages _ _ _ _ _ H) as E.
  destruct C,C'; cbn in E; subst; exact (fun H=>H).
Qed.
Lemma tsc_stage_lt p d2 d4 C C' s t : TermSubCtx p d2 d4 C C' ->
  StageLt C s t -> StageLt C' s t.
Proof.
  intro H. pose proof (tsc_stages _ _ _ _ _ H) as E.
  destruct C,C'; cbn in E; subst; exact (fun H=>H).
Qed.

Lemma tsc_local_lookup p d2 d4 C C' :
  TermSubCtx p d2 d4 C C' ->
  forall i T M U, lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some T ->
  tsub p d2 d4 (var (BVar i))=Some M -> tsub p d2 d4 T=Some U ->
  HasType C' M U.
Proof.
  intro Hctx. induction Hctx as [C A HC HP|d2 d4 C C' A A' s Hctx IH HA EA HA'|
      d2 d4 C C' D s Hctx IH HD HD']; intros i T M U HL EM EU.
  - pose proof (typing_context_wf _ _ _ HP) as HW.
    pose proof (native_typing_raw_wf _ _ _ HP) as [HPr HAr].
    destruct i as [|i].
    + change (Some(lift Term 1 0 A)=Some T) in HL; inversion HL; subst T.
      rewrite tsub_var_zero in EM by exact HPr; inversion EM; subst M.
      rewrite tsub_cancel_lift in EU by (now apply raw_wf_structural). inversion EU; subst U. exact HP.
    + change (option_map (lift Term 1 0) (lookup_local (lift Term 1 0) (local_decls (terms C)) i)=Some T) in HL.
      destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [V|] eqn:E; try discriminate.
      inversion HL; subst T. rewrite tsub_var_succ in EM; inversion EM; subst M.
      rewrite tsub_cancel_lift in EU by exact (local_lookup_structural_from_wf C i V HW E).
      inversion EU; subst U; apply h_head; [exact HW|exact E].
  - pose proof (tsc_wf _ _ _ _ _ Hctx) as [HW HW'].
    pose proof (tsc_arg_raw _ _ _ _ _ Hctx) as HPr.
    destruct i as [|i].
    + change (Some(lift Term 1 0 A)=Some T) in HL; inversion HL; subst T.
      rewrite tsub_var_zero_under in EM; inversion EM; subst M.
      assert (HAw : structuralb A=true).
      { assert (HA_type : HasType C A (univ s)) by (inversion HA; subst; assumption).
        exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HA_type))). }
      rewrite (tsub_lift_term _ _ _ _ _ HAw EA) in EU; inversion EU; subst U.
      apply h_head; [eapply ctx_local; eauto|reflexivity].
    + change (option_map (lift Term 1 0) (lookup_local (lift Term 1 0) (local_decls (terms C)) i)=Some T) in HL.
      destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [V|] eqn:E; try discriminate.
      inversion HL; subst T.
      assert (HV : structuralb V=true) by exact (local_lookup_structural_from_wf C i V HW E).
      destruct (tsub_total p d2 d4 (var (BVar i)) HPr eq_refl) as [m [Em _]].
      destruct (tsub_total p d2 d4 V HPr HV) as [u [Eu _]].
      assert (Evar : lift Term 1 0 (var (BVar i))=var (BVar (S i))).
      { change (var (BVar (i+1))=var(BVar(S i))); replace (i+1) with (S i) by lia; reflexivity. }
      rewrite <- Evar in EM.
      rewrite (tsub_lift_term p (var (BVar i)) m d2 d4 eq_refl Em) in EM; inversion EM; subst M.
      rewrite (tsub_lift_term _ _ _ _ _ HV Eu) in EU; inversion EU; subst U.
      eapply native_term_weakening_here; [exact (IH _ _ _ _ E Em Eu)|exact HA'].
  - pose proof (tsc_wf _ _ _ _ _ Hctx) as [HW HW'].
    pose proof (tsc_arg_raw _ _ _ _ _ Hctx) as HPr.
    change (lookup_local (lift Term 1 0) (map (lift Stage 1 0) (local_decls (terms C))) i=Some T) in HL.
    rewrite lookup_map_stage in HL.
    destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [V|] eqn:E; try discriminate.
    inversion HL; subst T.
    assert (HV : structuralb V=true) by exact (local_lookup_structural_from_wf C i V HW E).
    destruct (tsub_total p d2 d4 (var (BVar i)) HPr eq_refl) as [m [Em _]].
    destruct (tsub_total p d2 d4 V HPr HV) as [u [Eu _]].
    change (tsub p (S d2) d4 (lift Stage 1 0 (var (BVar i)))=Some M) in EM.
    rewrite (tsub_lift_stage p (var (BVar i)) m d2 d4 eq_refl Em) in EM; inversion EM; subst M.
    rewrite (tsub_lift_stage _ _ _ _ _ HV Eu) in EU; inversion EU; subst U.
    eapply native_stage_weakening_here; [exact (IH _ _ _ _ E Em Eu)|exact HD'].
Qed.

Lemma tsc_head p d2 d4 C C' hd T :
  TermSubCtx p d2 d4 C C' -> WfCtx C -> HeadType C hd T ->
  forall M U, tsub p d2 d4 (Node [] hd)=Some M -> tsub p d2 d4 T=Some U -> HasType C' M U.
Proof.
  intros Hctx HW HT M U EM EU. pose proof (proj2 (tsc_wf _ _ _ _ _ Hctx)) as HW'.
  destruct hd as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [Hlt ->]]. change (tsub p d2 d4 (univ s)=Some M) in EM.
    rewrite tsub_univ in EM,EU; inversion EM; inversion EU; subst M U.
    apply h_head; [exact HW'|]. exists t; split; [exact (tsc_stage_lt _ _ _ _ _ _ _ Hctx Hlt)|reflexivity].
  - destruct HT as [Hlt HL]. change (tsub p d2 d4 (var (FVar x))=Some M) in EM.
    rewrite tsub_free_var in EM; inversion EM; subst M.
    pose proof (wfctx_ctx_scope _ HW) as [HF _].
    pose proof (lookup_free_Forall (fun z=>scoped Term (depth4 (fs C) 0 (ft C) 0) z=true) _ _ _ HF HL) as HTsc.
    rewrite (tsub_absent_term _ _ _ _ _ _ _ _ _ HTsc (Nat.le_0_l _)) in EU; inversion EU; subst U.
    apply h_head; [exact HW'|]. pose proof (tsc_free _ _ _ _ _ Hctx) as [Ef Ec].
    simpl; now rewrite <- Ec, <- Ef.
  - exact (tsc_local_lookup _ _ _ _ _ Hctx i T M U HT EM EU).
Qed.

Lemma map_opt_checked_raw_local {A} (f:A->option tm) xs ys :
  map_opt (fun x=>checked (f x)) xs=Some ys ->
  map_opt f xs=Some ys /\ length ys=length xs /\ forallb structuralb ys=true.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys H; simpl in H.
  - inversion H; subst; auto.
  - destruct (checked (f x)) as [y|] eqn:E; simpl in H; try discriminate.
    destruct (map_opt (fun x=>checked (f x)) xs) as [l|] eqn:F; simpl in H; try discriminate.
    inversion H; subst ys. apply checked_some in E as [E Hy].
    destruct (IH l eq_refl) as [G [Hl Hs]].
    simpl; rewrite E,G; simpl; rewrite Hl,Hy,Hs; auto.
Qed.
Lemma tsub_prepend_active p d2 d4 c M ys N st :
  arity_ok (shape c) (length (args c))=true ->
  map_opt (tsub p d2 d4) (args c)=Some ys ->
  advance_sub Term (shape c) (d2,d4)=Some st ->
  tsub p (fst st) (snd st) M=Some N ->
  tsub p d2 d4 (c |>> M)=Some(with_args ys c |>> N).
Proof.
  intros Ha Hargs Hadv HM.
  unfold tsub,sub_at,sub_at_raw in Hargs,HM.
  apply map_opt_checked_raw_local in Hargs as [Hargs [Hlen Hys]].
  apply checked_some in HM as [HM HN].
  unfold tsub,sub_at,sub_at_raw. rewrite edit_prepend,Hargs; cbn [bind_opt].
  rewrite Hadv. destruct st as [s t]; simpl in HM; rewrite HM.
  unfold checked; cbn [bind_opt option_map]. rewrite structuralb_prepend.
  cbn [with_args shape args]. rewrite Hlen,Ha,Hys,HN; reflexivity.
Qed.

Lemma tsub_domain_cell p d2 d4 d r M d' N :
  tsub_domain p d2 d4 d=Some d' ->
  tsub p (d2+domain_delta d) (d4+term_delta d) M=Some N ->
  tsub p d2 d4 (domain_cell r d |>> M)=Some(domain_cell r d' |>> N).
Proof.
  destruct d as [D|A]; simpl.
  - intro E; inversion E; subst d'; intro HM.
    assert (Hs : map_opt (tsub p d2 d4) (args (domain_cell r (StageDomain D)))=
         Some(args (domain_cell r (StageDomain D)))).
    { assert (Hmap : forall ss:list StageExpr, map_opt (tsub p d2 d4) (map stage ss)=Some(map stage ss)).
      { induction ss; [reflexivity|]. cbn [map map_opt bind_opt]. rewrite tsub_stage_leaf,IHss; reflexivity. }
      destruct D; exact (Hmap _). }
    replace (domain_cell r (StageDomain D)) with (with_args (args (domain_cell r (StageDomain D))) (domain_cell r (StageDomain D)))
      at 2 by (destruct D; reflexivity).
    eapply tsub_prepend_active with (st:=(d2+1,d4+0)).
    + exact (domain_arity (StageDomain D) r).
    + exact Hs.
    + unfold advance_sub,run_action; destruct D; simpl; rewrite ?Nat.add_0_r; f_equal; f_equal; lia.
    + exact HM.
  - destruct (tsub p d2 d4 A) as [A'|] eqn:E; simpl; intro H; try discriminate.
    inversion H; subst d'; intro HM.
    eapply (tsub_prepend_active p d2 d4 (domain_cell r (TermDomain A)) M [A'] N (d2+0,d4+1)).
    + reflexivity.
    + simpl; rewrite E; reflexivity.
    + unfold advance_sub,run_action; simpl; rewrite ?Nat.add_0_r; f_equal; f_equal; lia.
    + exact HM.
Qed.
Lemma tsub_apply p d2 d4 a P M P' N :
  tsub p d2 d4 P=Some P' -> tsub p d2 d4 M=Some N ->
  tsub p d2 d4 (cell_apply a P |>> M)=Some(cell_apply a P' |>> N).
Proof.
  intros HP HM. eapply (tsub_prepend_active p d2 d4 (cell_apply a P) M [P'] N (d2,d4)).
  - destruct a; reflexivity.
  - simpl; rewrite HP; reflexivity.
  - unfold advance_sub,run_action; destruct a; simpl; rewrite ?Nat.add_0_r; reflexivity.
  - exact HM.
Qed.
Lemma tsub_seal p d2 d4 mode M : structuralb M=true ->
  tsub p d2 d4 (cell_seal mode |>> M)=Some(cell_seal mode |>> M).
Proof.
  intro H; unfold tsub,sub_at,sub_at_raw; rewrite edit_prepend; simpl.
  unfold advance_sub; destruct mode as [[s t]|]; simpl;
    unfold checked; cbn [bind_opt]; rewrite structuralb_prepend; simpl; rewrite H; reflexivity.
Qed.

Lemma tsub_beta_square p d2 d4 a P B B' P' M U :
  raw_wf p -> Image a P -> structuralb B=true ->
  sub a P 0 B=Some B' -> tsub p d2 d4 P=Some P' ->
  tsub p (d2+bit(axis_eqb a Stage)) (d4+bit(axis_eqb a Term)) B=Some M ->
  tsub p d2 d4 B'=Some U -> sub a P' 0 M=Some U.
Proof.
  intros HP Harg HB HS EP EM EU. unfold tsub in *.
  rewrite sub_reference in HS |- *. apply ReductionBridge.sub_erase in HS as [_ HS].
  rewrite sub_at_reference in EP,EM,EU.
  apply ReductionBridge.sub_at_erase in EP as [_ EP], EM as [_ EM], EU as [HU EU].
  apply ReductionBridge.sub_erase; split; [exact HU|].
  rewrite EU,HS,EP,EM.
  pose proof (raw_wf_structural _ HP) as Hpw.
  apply structural_equiv in Hpw,HB. destruct a; cbn [ReductionBridge.axis_num axis_num bit axis_eqb].
  - destruct (stage_image_legacy P Harg) as [m Hs].
    rewrite Nat.add_0_r. replace (d2+1) with (S d2) by lia.
    exact (TapeScope.sub_at_sub_zero_4_2 _ _ 1 m _ d2 d4 Hpw Hs HB).
  - assert (Hq : TapeScope.wf_struct (erase P)) by (apply structural_equiv; exact Harg).
    rewrite Nat.add_0_r. replace (d4+1) with (S d4) by lia.
    exact (TapeScope.sub_at_sub_zero_4_4 _ _ _ d2 d4 Hpw Hq HB).
Qed.

Lemma tsub_raw_preserve p d2 d4 M U : raw_wf p -> raw_wf M ->
  tsub p d2 d4 M=Some U -> raw_wf U.
Proof.
  intros HP HM E. unfold tsub in E. rewrite sub_at_reference in E.
  apply ReductionBridge.sub_at_erase in E as [_ E].
  apply ReductionBridge.raw_wf_equiv in HP,HM; apply ReductionBridge.raw_wf_equiv.
  rewrite E; now apply TapeScope.wf_raw_sub_at_4.
Qed.
Lemma tsub_step_preserve p d2 d4 M N U V : raw_wf p -> Step M N ->
  tsub p d2 d4 M=Some U -> tsub p d2 d4 N=Some V -> Step U V.
Proof.
  intros HP HS EU EV.
  pose proof (raw_wf_reflexive_native _ HP) as Hp.
  apply native_step_equiv in Hp,HS; apply native_step_equiv.
  apply ReductionBridge.raw_wf_equiv in HP.
  unfold tsub in EU,EV; rewrite sub_at_reference in EU,EV.
  apply ReductionBridge.sub_at_erase in EU as [_ EU],EV as [_ EV].
  rewrite EU,EV. eapply TapeConfluence.pstep_sub_at_4; eauto.
Qed.
Lemma tsub_steps_preserve p d2 d4 M N : raw_wf p -> raw_wf M -> Steps M N ->
  forall U V, tsub p d2 d4 M=Some U -> tsub p d2 d4 N=Some V -> Steps U V.
Proof.
  intros HP HM HS; induction HS; intros U V EU EV.
  - rewrite EU in EV; inversion EV; constructor.
  - assert (Hru : raw_wf u) by (eapply native_step_preserves_raw; eauto).
    destruct (tsub_total p d2 d4 u HP (raw_wf_structural _ Hru)) as [W [EW _]].
    eapply steps_next; [exact (tsub_step_preserve p d2 d4 t u U W HP H EU EW)|exact (IHHS Hru W V EW EV)].
Qed.
Lemma tsub_conv_preserve p d2 d4 M N U V : raw_wf p -> Conv M N ->
  tsub p d2 d4 M=Some U -> tsub p d2 d4 N=Some V -> Conv U V.
Proof.
  intros HP [HM [HN [W [HW [HMW HNW]]]]] EU EV.
  destruct (tsub_total p d2 d4 W HP (raw_wf_structural _ HW)) as [Z [EZ _]].
  split; [exact (tsub_raw_preserve _ _ _ _ _ HP HM EU)|split; [exact (tsub_raw_preserve _ _ _ _ _ HP HN EV)|]].
  exists Z; split; [exact (tsub_raw_preserve _ _ _ _ _ HP HW EZ)|].
  split; [exact (tsub_steps_preserve _ _ _ _ _ HP HM HMW _ _ EU EZ)|exact (tsub_steps_preserve _ _ _ _ _ HP HN HNW _ _ EV EZ)].
Qed.
Lemma tsc_cumul p d2 d4 C C' M N U V : TermSubCtx p d2 d4 C C' -> Cumul C M N ->
  tsub p d2 d4 M=Some U -> tsub p d2 d4 N=Some V -> Cumul C' U V.
Proof.
  intros Hctx [HC|[s [t [HC [HL HD]]]]] EU EV.
  - left; eapply tsub_conv_preserve; eauto using tsc_arg_raw.
  - right; exists s,t; split.
    + eapply tsub_conv_preserve; [eauto using tsc_arg_raw|exact HC|exact EU|apply tsub_univ].
    + split; [exact (tsc_stage_le _ _ _ _ _ _ _ Hctx HL)|].
      eapply tsub_conv_preserve; [eauto using tsc_arg_raw|exact HD|apply tsub_univ|exact EV].
Qed.

Lemma tsub_domain_axis p d2 d4 d d' :
  tsub_domain p d2 d4 d=Some d' -> domain_axis d'=domain_axis d.
Proof. destruct d as [D|A]; simpl; intro E; [inversion E; reflexivity|destruct (tsub p d2 d4 A); inversion E; reflexivity]. Qed.
Lemma tsub_domain_delta p d2 d4 d d' :
  tsub_domain p d2 d4 d=Some d' -> domain_delta d'=domain_delta d.
Proof. destruct d as [D|A]; simpl; intro E; [inversion E; reflexivity|destruct (tsub p d2 d4 A); inversion E; reflexivity]. Qed.

Lemma tsc_bind p d2 d4 C C' d d' s :
  TermSubCtx p d2 d4 C C' -> Check C d (inl s) ->
  tsub_domain p d2 d4 d=Some d' -> Check C' d' (inl s) ->
  TermSubCtx p (d2+domain_delta d) (d4+term_delta d) (push_local d C) (push_local d' C').
Proof.
  intros Hctx HC E HC'. destruct d as [D|A]; simpl in *.
  - inversion E; subst d'. replace (d2+1) with (S d2) by lia; rewrite Nat.add_0_r.
    eapply tsc_stage; eauto.
  - destruct (tsub p d2 d4 A) as [A'|] eqn:EA; inversion E; subst d'.
    rewrite Nat.add_0_r; replace (d4+1) with (S d4) by lia.
    eapply tsc_term; eauto.
Qed.

Lemma tsub_pi_body_structural C N d B :
  HasType C N (domain_cell Pi d |>> B) -> structuralb B=true.
Proof.
  intro H. pose proof (proj2 (native_typing_raw_wf _ _ _ H)) as HR.
  apply raw_wf_structural in HR; rewrite structuralb_prepend in HR; now apply andb_true_iff in HR as [_ HR].
Qed.
Lemma tsub_arg_image C d P : Check C d (inr P) -> Image (domain_axis d) P.
Proof.
  destruct d as [D|A]; simpl; intro H; inversion H; subst.
  - match goal with H : StageCheck _ _ _ |- _ => destruct H as [s [-> _]] end. exists s; reflexivity.
  - assert (HT : HasType C P A) by assumption.
    exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HT))).
Qed.
Lemma tsub_lifted_stage_univ p d2 d4 n s :
  tsub p d2 d4 (lift Stage n 0 (univ s))=Some(lift Stage n 0 (univ s)).
Proof. reflexivity. Qed.

Definition TermSubCheckResult p d2 d4 C' d q :=
  exists d' q', tsub_domain p d2 d4 d=Some d' /\
    tsub_query p d2 d4 q=Some q' /\ Check C' d' q'.
Definition TermSubTypeResult p d2 d4 C' M T :=
  exists M' T', tsub p d2 d4 M=Some M' /\ tsub p d2 d4 T=Some T' /\ HasType C' M' T'.

(** Totalized traversal used only on structurally valid source operands.
    [ts_action_good] certifies that the fallback is never used there. *)
Definition TSState := (tm * (nat * nat))%type.
Definition ts_action (s:TSState) M :=
  match tsub (fst s) (fst (snd s)) (snd (snd s)) M with Some U=>U | None=>M end.
Definition ts_rank (_:TSState) (r:StageExpr) := r.
Definition ts_stage_decl (_:TSState) (d:StageDecl) := d.
Definition ts_under (s:TSState) d :=
  (fst s,(fst (snd s)+domain_delta d,snd (snd s)+term_delta d)).
Definition ts_rel (s:TSState) C C' :=
  TermSubCtx (fst s) (fst (snd s)) (snd (snd s)) C C'.

Lemma ts_action_good p d2 d4 M :
  raw_wf p -> structuralb M=true ->
  tsub p d2 d4 M=Some (ts_action (p,(d2,d4)) M).
Proof.
  intros HP HM; destruct (tsub_total p d2 d4 M HP HM) as [U [E _]].
  unfold ts_action; cbn [fst snd]; now rewrite E.
Qed.
Lemma ts_action_eq p d2 d4 M U :
  tsub p d2 d4 M=Some U -> ts_action (p,(d2,d4)) M=U.
Proof. unfold ts_action; cbn [fst snd]; intro E; now rewrite E. Qed.
Lemma ts_domain_good p d2 d4 d :
  raw_wf p ->
  (match d with StageDomain _=>True | TermDomain A=>structuralb A=true end) ->
  tsub_domain p d2 d4 d=Some (transport_domain ts_action ts_stage_decl (p,(d2,d4)) d).
Proof.
  destruct d as [D|A]; simpl; [reflexivity|]. intros HP HA; now rewrite (ts_action_good p d2 d4 A HP HA).
Qed.
Lemma ts_check_domain_struct C d q :
  Check C d q -> match d with StageDomain _=>True | TermDomain A=>structuralb A=true end.
Proof.
  destruct d; [exact (fun _=>I)|]. intro H; inversion H; subst.
  destruct q; cbn in *.
  - match goal with HT:HasType _ _ _ |- _ => exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HT))) end.
  - match goal with HT:HasType _ _ _ |- _ => exact (raw_wf_structural _ (proj2 (native_typing_raw_wf _ _ _ HT))) end.
Qed.
Lemma ts_pi_domain_struct C d M B :
  HasType C M (domain_cell Pi d |>> B) ->
  match d with StageDomain _=>True | TermDomain A=>structuralb A=true end.
Proof.
  destruct d; [exact (fun _=>I)|]. intro H.
  pose proof (raw_wf_structural _ (proj2 (native_typing_raw_wf _ _ _ H))) as HS.
  rewrite structuralb_prepend in HS. cbn [domain_cell cell_term shape args arity_ok forallb] in HS.
  simpl in HS; rewrite andb_true_r in HS; now apply andb_true_iff in HS as [HS _].
Qed.

Lemma ts_transport_laws :
  @TypingTransportLaws TSState ts_action ts_rank ts_stage_decl ts_under ts_rel.
Proof.
  constructor; intros [p [d2 d4]]; cbn [ts_rel ts_rank ts_stage_decl ts_under fst snd] in *.
  - intros C C' HR. exact (proj2 (tsc_wf _ _ _ _ _ HR)).
  - intros C C' d r HR HD HD'. eapply tsc_bind; eauto.
    apply ts_domain_good; [eauto using tsc_arg_raw|exact (ts_check_domain_struct _ _ _ HD)].
  - intros C C' d [r|P] HR HW HS.
    + exact (tsc_stage_check _ _ _ _ _ _ _ HR HS).
    + destruct HS as [s [-> HS]].
      cbn [transport_query]. rewrite (ts_action_eq _ _ _ _ _ (tsub_stage_leaf p d2 d4 s)).
      apply (tsc_stage_check p d2 d4 C C' d (inr (stage s)) HR). now exists s.
  - intros C C' hd T HR HW HH.
    pose proof (native_typing_raw_wf _ _ _ (h_head C hd T HW HH)) as [HM HT].
    eapply tsc_head; eauto; apply ts_action_good; eauto using tsc_arg_raw,raw_wf_structural.
  - intro r. apply ts_action_eq,tsub_univ.
  - intros C C' d role M T r HR HD HM.
    apply ts_action_eq. apply tsub_domain_cell.
    + apply ts_domain_good; [eauto using tsc_arg_raw|exact (ts_check_domain_struct _ _ _ HD)].
    + apply ts_action_good; eauto using tsc_arg_raw.
      exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HM))).
  - intros C C' d M B HR HM.
    apply ts_action_eq. apply tsub_domain_cell.
    + apply ts_domain_good; [eauto using tsc_arg_raw|exact (ts_pi_domain_struct _ _ _ _ HM)].
    + apply ts_action_good; eauto using tsc_arg_raw,tsub_pi_body_structural.
  - intros C C' d P M B HR HM HP.
    assert (Haxis: domain_axis (transport_domain ts_action ts_stage_decl (p,(d2,d4)) d)=domain_axis d) by (destruct d; reflexivity).
    rewrite Haxis; apply ts_action_eq,tsub_apply.
    + apply ts_action_good; eauto using tsc_arg_raw.
      pose proof (tsub_arg_image _ _ _ HP) as HI.
      destruct d; [destruct HI as [s ->]; reflexivity|exact HI].
    + apply ts_action_good; eauto using tsc_arg_raw.
      exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HM))).
  - intros C C' u v HR Hle. eapply tsc_stage_le; eauto.
  - intros d r. assert (E:domain_delta (transport_domain ts_action ts_stage_decl (p,(d2,d4)) d)=domain_delta d) by (destruct d; reflexivity).
    rewrite E; apply ts_action_eq,tsub_lifted_stage_univ.
  - intros C C' d P M B B' HR HM HP HS.
    assert (Haxis: domain_axis (transport_domain ts_action ts_stage_decl (p,(d2,d4)) d)=domain_axis d) by (destruct d; reflexivity).
    rewrite Haxis.
    eapply tsub_beta_square; eauto using tsc_arg_raw,tsub_arg_image,tsub_pi_body_structural.
    + apply ts_action_good; eauto using tsc_arg_raw.
      pose proof (tsub_arg_image _ _ _ HP) as HI.
      destruct d; [destruct HI as [s ->]; reflexivity|exact HI].
    + rewrite <- stage_delta_axis,<- term_delta_axis.
      apply ts_action_good; eauto using tsc_arg_raw,tsub_pi_body_structural.
    + apply ts_action_good; eauto using tsc_arg_raw.
      exact (raw_wf_structural _ (proj2 (native_typing_raw_wf _ _ _ (h_elim C d P M B B' HM HP HS)))).
  - intros C C' A B r HR HC HB.
    assert (HA : raw_wf A).
    { destruct HC as [[HA _]|[s [t [[HA _] _]]]]; exact HA. }
    eapply tsc_cumul; eauto; apply ts_action_good; eauto using tsc_arg_raw,raw_wf_structural.
    exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HB))).
  - intros C C' mode E T r HR HW HT HE. right.
    split; [eapply tsc_project; exact HR|split].
    + apply ts_action_eq,tsub_seal.
      exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HE))).
    + apply ts_action_eq.
      pose proof (native_typing_scope _ _ _ HT) as [_ [HTsc _]].
      assert (Hz : depth_term (project_ctx (Seal mode) C)=0) by (destruct mode as [[a b]|]; reflexivity).
      unfold cdepth in HTsc; rewrite Hz in HTsc.
      exact (tsub_absent_term _ _ _ _ _ _ _ _ _ HTsc (Nat.le_0_l _)).
Qed.

Theorem typed_term_substitution_mutual :
  (forall C, WfCtx C -> True) /\
  (forall C d q, Check C d q -> forall p d2 d4 C', TermSubCtx p d2 d4 C C' ->
    TermSubCheckResult p d2 d4 C' d q) /\
  (forall C M T, HasType C M T -> forall p d2 d4 C', TermSubCtx p d2 d4 C C' ->
    TermSubTypeResult p d2 d4 C' M T).
Proof.
  split; [intros; exact I|].
  pose proof (@transport_typing_mutual TSState ts_action ts_rank ts_stage_decl ts_under ts_rel ts_transport_laws) as [HCheck HType].
  split.
  - intros C d q HC p d2 d4 C' HR.
    specialize (HCheck _ _ _ HC (p,(d2,d4)) C' HR).
    exists (transport_domain ts_action ts_stage_decl (p,(d2,d4)) d), (transport_query ts_action ts_rank (p,(d2,d4)) q).
    split; [apply ts_domain_good; [eauto using tsc_arg_raw|exact (ts_check_domain_struct _ _ _ HC)]|split; [|exact HCheck]].
    destruct q as [s|P]; [reflexivity|]. cbn [tsub_query transport_query].
    assert (HP:structuralb P=true).
    { pose proof (tsub_arg_image _ _ _ HC) as HI; destruct d; [destruct HI as [s ->]; reflexivity|exact HI]. }
    rewrite (ts_action_good p d2 d4 P (tsc_arg_raw _ _ _ _ _ HR) HP); reflexivity.
  - intros C M T HM p d2 d4 C' HR.
    specialize (HType _ _ _ HM (p,(d2,d4)) C' HR).
    destruct (native_typing_raw_wf _ _ _ HM) as [HM' HT'].
    exists (ts_action (p,(d2,d4)) M),(ts_action (p,(d2,d4)) T).
    split; [|split; [|exact HType]];
      apply ts_action_good; eauto using raw_wf_structural,tsc_arg_raw.
Qed.

Theorem native_typed_term_substitution_general p d2 d4 C C' M T U V :
  TermSubCtx p d2 d4 C C' -> HasType C M T ->
  tsub p d2 d4 M=Some U -> tsub p d2 d4 T=Some V -> HasType C' U V.
Proof.
  intros HC HT EU EV.
  destruct (proj2 (proj2 typed_term_substitution_mutual) _ _ _ HT _ _ _ _ HC)
    as [m [t [Em [Et H]]]].
  rewrite EU in Em; rewrite EV in Et; inversion Em; inversion Et; subst; exact H.
Qed.
Theorem native_typed_term_substitution C A s P M B U V :
  Check C (TermDomain A) (inl s) -> HasType C P A ->
  HasType (push_local (TermDomain A) C) M B ->
  sub Term P 0 M=Some U -> sub Term P 0 B=Some V -> HasType C U V.
Proof.
  intros HC HP HM EU EV.
  apply (native_typed_term_substitution_general P 0 0 (push_local (TermDomain A) C) C M B U V); [eapply tsc_here; eauto using typing_context_wf|exact HM|exact EU|exact EV].
Qed.

Theorem native_typed_term_substitution_unconditional C A P M B U V :
  HasType C P A ->
  HasType (push_local (TermDomain A) C) M B ->
  sub Term P 0 M=Some U -> sub Term P 0 B=Some V -> HasType C U V.
Proof.
  intros HP HM EU EV.
  apply (native_typed_term_substitution_general P 0 0 (push_local (TermDomain A) C) C M B U V);
    [eapply tsc_here; eauto using typing_context_wf|exact HM|exact EU|exact EV].
Qed.
