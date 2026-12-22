(** Native structural development, with no dependency on the numerical
    reference representation.  The original redex guard is retained. *)
From Stdlib Require Import List Bool Arith Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Lemma native_step_peel a M N : Step M N ->
  forall b, peel a M = Some b -> exists b', peel a N = Some b' /\ Step b b'.
Proof.
  induction 1 as [hd|sh xs ys M N out Ha Hside Hargs IHargs Hm IH Hr] using Step_ind_full;
    intros b E; [discriminate|].
  rewrite peel_prepend in E; cbn [shape] in E.
  destruct sh as [mode|bin r|ax]; try discriminate.
  - destruct Hr as [->|[[Hseal ->]|[ax [p [p' [b' [Hsh _]]]]]]].
    + destruct (IH b E) as [u [Eu Hu]]. exists u; split; auto.
      rewrite peel_prepend; exact Eu.
    + exact (IH b E).
    + discriminate.
  - destruct r; try discriminate.
    destruct (axis_eqb a (binder_axis bin)) eqn:Ea; try discriminate.
    inversion E; subst b.
    destruct Hr as [->|[[Hseal ->]|[ax [p [p' [b' [Hsh _]]]]]]]; try discriminate.
    exists N; split; auto. rewrite peel_prepend; cbn [shape]; now rewrite Ea.
Qed.

Lemma checked_some_exact M N : checked M = Some N ->
  M = Some N /\ structuralb N = true.
Proof.
  destruct M as [u|]; cbn [checked bind_opt]; try discriminate.
  destruct (structuralb u) eqn:E; inversion 1; subst; auto.
Qed.

Lemma native_parallel_args_total xs a x :
  Forall (fun M => forall a x, free_small x -> scoped a x M=true ->
    exists N, parallel_raw false M=Some N /\ Step M N) xs ->
  free_small x -> forallb (scoped a x) xs=true ->
  exists ys, map_opt (parallel_raw false) xs=Some ys /\ Forall2 Step xs ys.
Proof.
  intro H; induction H as [|M xs IHm Hxs IH]; intros Hsmall E.
  - exists []; split; constructor.
  - cbn [forallb] in E; apply andb_true_iff in E as [EM E].
    destruct (IHm a x Hsmall EM) as [N [EN HN]].
    destruct (IH Hsmall E) as [ys [Eys Hys]].
    exists (N::ys); split; [cbn [map_opt]; now rewrite EN,Eys|constructor; assumption].
Qed.

Theorem native_parallel_raw_total M : forall a x,
  free_small x -> scoped a x M=true ->
  exists N, parallel_raw false M=Some N /\ Step M N.
Proof.
  induction M as [hd|c M IHargs IHm] using tape_ind; intros a x Hsmall Hsc.
  - exists (Node [] hd); split; [reflexivity|constructor].
  - destruct a; [destruct M; discriminate|].
    pose proof (scoped_cell_side_native _ _ _ Hsmall Hsc) as [Ha Hside].
    rewrite scoped_prepend in Hsc; apply andb_true_iff in Hsc as [Hs Hm].
    apply andb_true_iff in Hs as [_ Hargs].
    destruct (native_parallel_args_total _ _ _ IHargs Hsmall Hargs)
      as [ys [Eys Hys]].
    destruct (IHm Term _ (free_small_action _ _ Hsmall) Hm) as [N [EN HN]].
    rewrite parallel_raw_prepend, Eys, EN.
    destruct c as [sh xs]; cbn [with_args shape args bind_opt] in *.
    destruct sh as [mode|bin r|ax].
    + exists N; split; [reflexivity|].
      eapply step_cell; eauto. right; left; auto.
    + exists (mkCell (Positive bin r) ys |>> N); split; [reflexivity|].
      eapply step_cell; eauto. left; reflexivity.
    + destruct xs as [|p [|q qs]]; try discriminate.
      inversion Hys as [|? p' ? ys' Hp Hys']; subst.
      inversion Hys'; subst.
      unfold contract; cbn [with_args shape args].
      destruct (peel ax M) as [b|] eqn:E.
      * destruct (native_step_peel ax _ _ HN _ E) as [b' [Eb' Hbb']].
        rewrite Eb'.
        assert (Hp' : scoped ax x p'=true).
        { eapply native_step_scope_direct; [exact Hp|].
          cbn [argument_sort forallb] in Hargs; rewrite andb_true_r in Hargs.
          destruct ax; exact Hargs. }
        assert (Hb' : structuralb b'=true).
        { eapply peel_structural_native; [|exact Eb'].
          eapply scoped_structural; eapply native_step_scope_direct; eauto. }
        assert (Harg : match ax with Stage => exists s, p'=stage s
                                  | Term => structuralb p'=true end).
        { destruct ax; [destruct (scoped_stage_atom_shape _ _ Hp') as [s [-> _]]; eauto|eapply scoped_structural; eauto]. }
        destruct (sub_structural_total ax p' b' Harg Hb') as [R [ER HR]].
        assert (ERaw : sub_at_raw ax p' 0 0 b'=Some R).
        { unfold sub, sub_at in ER; destruct ax; exact (proj1 (checked_some_exact _ _ ER)). }
        rewrite ERaw. exists R; split; [reflexivity|].
        eapply step_cell; [exact Ha|exact Hside|exact Hys|exact HN|].
        right; right. exists ax,p,p',b'; repeat split; auto; congruence.
      * exists (mkCell (Negative ax) [p'] |>> N); split; [reflexivity|].
        eapply step_cell; [exact Ha|exact Hside|exact Hys|exact HN|left; reflexivity].
Qed.

Theorem native_develop_total M : forall x,
  free_small x -> scoped Term x M=true ->
  exists N, develop M=Some N /\ Step M N.
Proof.
  intros x Hsmall Hsc.
  destruct (native_parallel_raw_total M Term x Hsmall Hsc) as [N [EN HS]].
  exists N; split; auto. unfold develop, checked. rewrite EN.
  cbn [bind_opt]. rewrite (scoped_structural _ _ _ (native_step_scope_direct _ _ HS Term x Hsc)).
  reflexivity.
Qed.

Lemma native_parallel_peel a M : forall b N,
  peel a M=Some b -> parallel_raw false M=Some N ->
  exists B, parallel_raw false b=Some B /\ peel a N=Some B.
Proof.
  induction M as [hd|c M IHargs IHm] using tape_ind; intros b N E H; [discriminate|].
  rewrite peel_prepend in E. rewrite parallel_raw_prepend in H.
  destruct (map_opt (parallel_raw false) (args c)) as [ys|] eqn:Eys; cbn [bind_opt] in H; try discriminate.
  destruct (parallel_raw false M) as [U|] eqn:EU; cbn [bind_opt] in H; try discriminate.
  destruct c as [sh xs]; cbn [shape contract with_args] in E,H.
  destruct sh as [mode|bin r|ax]; try discriminate.
  - inversion H; subst. exact (IHm b N E eq_refl).
  - destruct r; try discriminate. destruct (axis_eqb a (binder_axis bin)) eqn:Ea; try discriminate.
    inversion E; inversion H; subst. exists U; split; auto.
    rewrite peel_prepend; cbn [shape with_args]; now rewrite Ea.
Qed.

Print Assumptions native_step_peel.
Print Assumptions native_parallel_raw_total.
Print Assumptions native_develop_total.
Print Assumptions native_parallel_peel.

(** The only algebraic premise of the direct triangle is congruence for
    a well-scoped substitution.  The operational [develop] is otherwise
    unchanged, including its original redex guard. *)
Definition ScopedSubstitutionStep :=
  forall a p q b B u U x,
    free_small x -> scoped a x p=true ->
    Step p q -> scoped Term (add_depth a 1 x) b=true ->
    Step b B ->
    sub a p 0 b=Some u -> sub a q 0 B=Some U ->
    Step u U.

Lemma native_parallel_args_triangle xs ys :
  Forall2 (fun M N => forall a x, free_small x -> scoped a x M=true ->
    forall U, parallel_raw false M=Some U -> Step N U) xs ys ->
  forall a x ds, free_small x -> forallb (scoped a x) xs=true ->
    map_opt (parallel_raw false) xs=Some ds ->
    Forall2 Step ys ds.
Proof.
  intro H; induction H as [|M N xs ys HM Hxs IH]; intros a x ds Hsmall Hsc E.
  - inversion E; constructor.
  - cbn [forallb] in Hsc; apply andb_true_iff in Hsc as [Hs Hss].
    cbn [map_opt] in E.
    destruct (parallel_raw false M) as [U|] eqn:EU; cbn [bind_opt] in E; try discriminate.
    destruct (map_opt (parallel_raw false) xs) as [us|] eqn:Eus; inversion E; subst.
    constructor; [eapply HM; eauto|eapply IH; eauto].
Qed.

Lemma native_sub_checked_from_raw a p B U x :
  free_small x -> scoped a x p=true ->
  raw_wf B -> sub_at_raw a p 0 0 B=Some U ->
  sub a p 0 B=Some U.
Proof.
  intros Hsmall Hp Hb E.
  destruct (sub_scoped_raw_total a p B (ex_intro _ x Hp) Hb) as [V [EV HV]].
  assert (EV' : sub_at_raw a p 0 0 B=Some V).
  { unfold sub,sub_at in EV; destruct a; exact (proj1 (checked_some_exact _ _ EV)). }
  congruence.
Qed.

Theorem native_parallel_triangle_from_substitution :
  ScopedSubstitutionStep -> forall M N, Step M N ->
  forall a x, free_small x -> scoped a x M=true ->
  forall U, parallel_raw false M=Some U -> Step N U.
Proof.
  intros Hsubst M N HS; induction HS as
    [hd|sh ps qs M N R Ha Hside Hargs IHargs Hm IHm Hr] using Step_ind_full;
    intros a x Hsmall Hsc U E.
  - inversion E; subst; constructor.
  - destruct a; [destruct M; discriminate|].
    pose proof Hsc as Hsource.
    rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [Hps Hsc].
    apply andb_true_iff in Hps as [_ Hps].
    rewrite parallel_raw_prepend in E; cbn [args] in E.
    destruct (map_opt (parallel_raw false) ps) as [ds|] eqn:Ed; cbn [bind_opt] in E; try discriminate.
    destruct (parallel_raw false M) as [D|] eqn:ED; cbn [bind_opt] in E; try discriminate.
    assert (Hd : Forall2 Step qs ds).
    { eapply native_parallel_args_triangle; eauto. }
    assert (Htriangle : Step N D).
    { exact (IHm Term _ (free_small_action _ _ Hsmall) Hsc _ eq_refl). }
    unfold contract in E; cbn [with_args shape args] in E.
    destruct Hr as [->|[[Hseal ->]|[ax [p [q [b [Esh [Eps [Eqs [Hpeel [Hpeel' Hsub]]]]]]]]]]].
    + (* The first parallel step retained its cell. *)
      assert (Htarget : scoped Term x (mkCell sh qs |>> N)=true).
      { eapply native_step_scope_direct; [eapply step_cell; eauto; left; reflexivity|exact Hsource]. }
      destruct (scoped_cell_side_native _ _ _ Hsmall Htarget) as [Haq Hsideq].
      destruct sh as [mode|bin role|ax].
      * inversion E; subst. eapply step_cell; eauto. right; left; auto.
      * inversion E; subst. eapply step_cell; eauto. left; reflexivity.
      * destruct ps as [|p [|p0 ps]]; try discriminate.
        inversion Hargs as [|? q ? qs' Hpq Hrest]; subst; inversion Hrest; subst.
        inversion Hd as [|? d ? ds' Hqd Hrest']; subst; inversion Hrest'; subst.
        destruct (peel ax M) as [b|] eqn:EP.
        -- destruct (native_step_peel ax _ _ Hm b EP) as [B [EB HB]].
           destruct (native_parallel_peel ax M b D EP ED) as [C [EC EC']].
           rewrite EC' in E.
           assert (Hdsc : scoped ax x d=true).
           { assert (Hqsc : scoped ax x q=true).
             { change (scoped Term x (cell_apply ax q |>> N)=true) in Htarget.
               exact (proj1 (scoped_application_native _ _ _ _ Htarget)). }
             eapply native_step_scope_direct; eauto. }
           assert (HCraw : raw_wf C).
           { assert (HDsc : scoped Term x D=true).
             { eapply native_step_scope_direct; [exact Htriangle|].
               change (scoped Term x (cell_apply ax q |>> N)=true) in Htarget.
               exact (proj2 (scoped_application_native _ _ _ _ Htarget)). }
             eapply scoped_to_raw; [|eapply scoped_peel_native; eauto].
             intros ax'; unfold add_depth; specialize (Hsmall ax'); destruct ax, ax'; simpl; lia. }
           eapply step_cell; [exact Haq|exact Hsideq|exact Hd|exact Htriangle|].
           right; right. exists ax,q,d,C; repeat split; auto; [congruence|].
           eapply native_sub_checked_from_raw; eauto.
        -- inversion E; subst. eapply step_cell; [exact Haq|exact Hsideq|exact Hd|exact Htriangle|left; reflexivity].
    + (* The first step already removed the seal. *)
      destruct sh; try discriminate.
      inversion E; subst; exact Htriangle.
    + (* The first step already contracted the original beta-redex. *)
      subst sh ps qs.
      inversion Hargs as [|? ? ? ? Hpq Hrest]; subst.
      inversion Hd as [|? d ? ds' Hqd Hrest']; subst; inversion Hrest'; subst.
      destruct (peel ax M) as [b0|] eqn:EP; try contradiction.
      destruct (native_parallel_peel ax M b0 D EP ED) as [B [EB EDB]].
      rewrite EDB in E.
      destruct (native_step_peel ax N D Htriangle b Hpeel') as [B' [EB' Hb]].
      rewrite EDB in EB'; inversion EB'; subst B'.
      change (scoped Term x (cell_apply ax p |>> M)=true) in Hsource.
      destruct (scoped_application_native _ _ _ _ Hsource) as [Hpsc HMsc].
      pose proof (native_step_scope_direct _ _ Hpq _ _ Hpsc) as Hqsc.
      pose proof (native_step_scope_direct _ _ Hqd _ _ Hqsc) as Hdsc.
      pose proof (native_step_scope_direct _ _ Hm _ _ HMsc) as HNsc.
      pose proof (scoped_peel_native _ _ _ _ HNsc Hpeel') as Hbsc.
      pose proof (native_step_scope_direct _ _ Hb _ _ Hbsc) as HBsc.
      assert (HBraw : raw_wf B).
      { eapply scoped_to_raw; [|exact HBsc].
        intros ax'; unfold add_depth; specialize (Hsmall ax'); destruct ax, ax'; simpl; lia. }
      assert (HU : sub ax d 0 B=Some U) by (eapply native_sub_checked_from_raw; eauto).
      exact (Hsubst ax q d b B R U x Hsmall Hqsc Hqd Hbsc Hb Hsub HU).
Qed.

Theorem native_parallel_diamond_from_substitution :
  ScopedSubstitutionStep -> forall t u v a x,
  free_small x -> scoped a x t=true ->
  Step t u -> Step t v -> exists w, Step u w /\ Step v w.
Proof.
  intros Hsub t u v a x Hsmall Hsc Hu Hv.
  destruct (native_parallel_raw_total t a x Hsmall Hsc) as [w [E _]].
  exists w; split; eapply native_parallel_triangle_from_substitution; eauto.
Qed.

Lemma native_parallel_steps_scoped t u : Steps t u ->
  forall a x, scoped a x t=true -> scoped a x u=true.
Proof. induction 1; intros; auto; eapply IHSteps, native_step_scope_direct; eauto. Qed.

Lemma native_parallel_steps_trans t u v : Steps t u -> Steps u v -> Steps t v.
Proof. induction 1; eauto using steps_next. Qed.

Lemma native_parallel_strip_from_substitution :
  ScopedSubstitutionStep -> forall t v, Steps t v ->
  forall u a x, free_small x -> scoped a x t=true ->
  Step t u -> exists w, Steps u w /\ Steps v w.
Proof.
  intros Hsubst t v H; induction H as [t|t s v Hstep Hsteps IH];
    intros u a x Hsmall Hsc Htu.
  - exists u; split; eauto using steps_refl,steps_next.
  - destruct (native_parallel_diamond_from_substitution Hsubst t s u a x Hsmall Hsc Hstep Htu)
      as [w [Hsw Huw]].
    destruct (IH w a x Hsmall (native_step_scope_direct _ _ Hstep _ _ Hsc) Hsw) as [W [HwW HvW]].
    exists W; split; eauto using steps_next.
Qed.

Theorem native_confluence_scoped_from_substitution :
  ScopedSubstitutionStep -> forall t u, Steps t u ->
  forall v a x, free_small x -> scoped a x t=true ->
  Steps t v -> exists w, Steps u w /\ Steps v w /\ scoped a x w=true.
Proof.
  intros Hsubst t u H; induction H as [t|t s u Hstep Hsteps IH];
    intros v a x Hsmall Hsc Htv.
  - exists v; repeat split; eauto using steps_refl,native_parallel_steps_scoped.
  - destruct (native_parallel_strip_from_substitution Hsubst t v Htv s a x Hsmall Hsc Hstep)
      as [w [HsW HvW]].
    destruct (IH w a x Hsmall (native_step_scope_direct _ _ Hstep _ _ Hsc) HsW)
      as [W [HuW [HwW HscW]]].
    exists W; repeat split; eauto using native_parallel_steps_trans.
Qed.

Theorem native_raw_confluence_from_substitution :
  ScopedSubstitutionStep -> forall t u v, raw_wf t -> Steps t u -> Steps t v ->
  exists w, Steps u w /\ Steps v w.
Proof.
  intros Hsubst t u v [m [n Hsc]] Hu Hv.
  destruct (native_confluence_scoped_from_substitution Hsubst t u Hu v Term (depth4 1 m 1 n)
    (ltac:(intros []; apply Nat.le_refl)) Hsc Hv) as [w [H1 [H2 _]]].
  exists w; auto.
Qed.

Print Assumptions native_parallel_triangle_from_substitution.
Print Assumptions native_parallel_diamond_from_substitution.
Print Assumptions native_confluence_scoped_from_substitution.
Print Assumptions native_raw_confluence_from_substitution.

Lemma native_finite_scoped_args a xs :
  Forall (fun u => exists i j, scoped a (depth4 1 i 1 j) u=true) xs ->
  exists i j, forallb (scoped a (depth4 1 i 1 j)) xs=true.
Proof.
  induction 1 as [|u xs [m [n H]] _ [i [j Hxs]]].
  - exists 0,0; reflexivity.
  - exists (m+i),(n+j); cbn [forallb]. apply andb_true_iff; split.
    + eapply scoped_mono_native; [|exact H]. intros [[]|[]]; cbn [depth4]; lia.
    + apply forallb_forall; intros v Hv.
      apply forallb_forall with (x:=v) in Hxs; auto.
      eapply scoped_mono_native; [|exact Hxs]. intros [[]|[]]; cbn [depth4]; lia.
Qed.

Lemma native_cell_side_scoped sh xs M :
  arity_ok sh (length xs)=true -> side_ok sh xs M ->
  raw_wf (mkCell sh xs |>> M).
Proof.
  intros Ha [[m [n Hm]] [Hargs Hseal]].
  destruct (native_finite_scoped_args _ _ Hargs) as [i [j Hxs]].
  destruct sh as [mode|bin role|ax].
  - destruct (Hseal eq_refl) as [k Hk].
    exists (i+k),j. rewrite scoped_prepend; cbn [shape args]; rewrite Ha.
    apply andb_true_iff; split.
    + cbn. apply forallb_forall; intros v Hv.
      apply forallb_forall with (x:=v) in Hxs; auto.
      eapply scoped_mono_native; [|exact Hxs].
      intros [[]|[]]; cbn [depth4]; lia.
    + eapply scoped_mono_native; [apply action_mono|exact Hk].
      intros [[]|[]]; cbn [depth4]; lia.
  - exists (i+m),(j+n). rewrite scoped_prepend; cbn [shape args]; rewrite Ha.
    apply andb_true_iff; split.
    + cbn. apply forallb_forall; intros v Hv.
      apply forallb_forall with (x:=v) in Hxs; auto.
      eapply scoped_mono_native; [|exact Hxs].
      intros [[]|[]]; cbn [depth4]; lia.
    + eapply scoped_mono_native; [|exact Hm].
      intros [[]|[]]; destruct bin; unfold run_action,shape_action,depth4; simpl; lia.
  - exists (i+m),(j+n). rewrite scoped_prepend; cbn [shape args]; rewrite Ha.
    apply andb_true_iff; split.
    + cbn. apply forallb_forall; intros v Hv.
      apply forallb_forall with (x:=v) in Hxs; auto.
      eapply scoped_mono_native; [|exact Hxs].
      intros [[]|[]]; cbn [depth4]; lia.
    + eapply scoped_mono_native; [|exact Hm].
      intros a; rewrite negative_scope_identity; destruct a as [[]|[]]; cbn [depth4]; lia.
Qed.

Lemma native_step_source_some_scope t u : Step t u ->
  exists a m n, scoped a (depth4 1 m 1 n) t=true.
Proof.
  intros H; destruct H.
  - destruct hd as [[] [[k|[x|i]] off]|[x|i]].
    + exists Stage,0,0; reflexivity.
    + exists Stage,0,0; reflexivity.
    + exists Stage,(S i),0; change (Nat.ltb i (S i)=true); apply Nat.ltb_lt; lia.
    + exists Term,0,0; reflexivity.
    + exists Term,0,0; reflexivity.
    + exists Term,(S i),0; change (Nat.ltb i (S i)=true); apply Nat.ltb_lt; lia.
    + exists Term,0,0; reflexivity.
    + exists Term,0,(S i); change (Nat.ltb i (S i)=true); apply Nat.ltb_lt; lia.
  - destruct (native_cell_side_scoped _ _ _ H H0) as [i [j E]].
    exists Term,i,j; exact E.
Qed.

Theorem native_structural_confluence_from_substitution :
  ScopedSubstitutionStep -> forall t u v,
  Steps t u -> Steps t v -> structuralb t = true ->
  exists w, Steps u w /\ Steps v w /\ structuralb w = true.
Proof.
  intros Hsubst t u v Hu Hv Ht.
  destruct Hu as [t|t s u Hstep Hrest].
  - destruct Hv as [t|t s v Hstep Hrest].
    + exists t; repeat split; eauto using steps_refl.
    + destruct (native_step_source_some_scope _ _ Hstep) as [a [m [n Hsc]]].
      assert (Hscv : scoped a (depth4 1 m 1 n) v=true).
      { eapply native_parallel_steps_scoped; [eapply steps_next; eauto|exact Hsc]. }
      exists v; repeat split; eauto using steps_refl,steps_next,scoped_structural.
  - destruct (native_step_source_some_scope _ _ Hstep) as [a [m [n Hsc]]].
    destruct (native_confluence_scoped_from_substitution Hsubst t u
      (steps_next _ _ _ Hstep Hrest) v a (depth4 1 m 1 n)
      (ltac:(intros []; apply Nat.le_refl)) Hsc Hv) as [w [Hw [HvW HscW]]].
    exists w; repeat split; eauto using scoped_structural.
Qed.

Print Assumptions native_cell_side_scoped.
Print Assumptions native_step_source_some_scope.
Print Assumptions native_structural_confluence_from_substitution.

(** Local substitution equations for native cells and peel.  No numeric
    representation; side conditions are expressed by the source scope. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeComprehension NativeBoundary NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition sub_at_pair a p (k:LocalDepth) M := sub_at a p (fst k) (snd k) M.
Definition sub_at_raw_pair a p (k:LocalDepth) M := sub_at_raw a p (fst k) (snd k) M.
Definition sub_tail a p sh k M :=
  match advance_sub a sh k with
  | Some k' => sub_at_pair a p k' M
  | None => checked (Some M)
  end.

Lemma sub_at_pair_checked a p k M :
  sub_at_pair a p k M=checked (sub_at_raw_pair a p k M).
Proof. reflexivity. Qed.

Lemma map_opt_checked_inv (f : tm -> option tm) xs ys :
  map_opt f xs=Some ys -> forallb structuralb ys=true ->
  map_opt (fun M => checked (f M)) xs=Some ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys E HS.
  - inversion E; reflexivity.
  - cbn [map_opt] in E; destruct (f x) as [y|] eqn:Ey; cbn [bind_opt] in E; try discriminate.
    destruct (map_opt f xs) as [ys'|] eqn:Eys; inversion E; subst.
    cbn [forallb] in HS; apply andb_true_iff in HS as [Hy Hys].
    cbn [map_opt checked]; rewrite Ey; unfold checked at 1; cbn [bind_opt]; rewrite Hy.
    cbn [bind_opt]; rewrite (IH ys' eq_refl Hys); reflexivity.
Qed.

Lemma map_opt_checked_some (f:tm->option tm) xs ys :
  map_opt (fun M => checked (f M)) xs=Some ys ->
  map_opt f xs=Some ys /\ forallb structuralb ys=true /\ length ys=length xs.
Proof.
  revert ys; induction xs as [|x xs IH]; intros ys E.
  - inversion E; repeat split.
  - cbn [map_opt] in E.
    destruct (checked (f x)) as [y|] eqn:Ey; cbn [bind_opt] in E; try discriminate.
    destruct (map_opt (fun M => checked (f M)) xs) as [ys'|] eqn:Eys; inversion E; subst.
    destruct (checked_some_exact _ _ Ey) as [E1 H1].
    destruct (IH ys' eq_refl) as [E2 [H2 Hlen]].
    cbn [map_opt forallb length]; rewrite E1,E2,H1,H2.
    repeat split; auto.
Qed.

Lemma native_sub_at_prepend_inv a p k sh xs M U :
  sub_at_pair a p k (mkCell sh xs |>> M)=Some U ->
  exists ys N, map_opt (sub_at_pair a p k) xs=Some ys /\
    sub_tail a p sh k M=Some N /\ U=(mkCell sh ys |>> N).
Proof.
  intro E. rewrite sub_at_pair_checked in E.
  destruct (checked_some_exact _ _ E) as [E' H].
  unfold sub_at_raw_pair,sub_at_raw in E'; destruct k as [ks kt]; cbn [fst snd] in E'.
  rewrite edit_prepend in E'; cbn [shape args with_args] in E'.
  destruct (map_opt (edit (advance_sub a) (sub_leaf a p) (ks,kt)) xs) as [ys|] eqn:Eys;
    cbn [bind_opt] in E'; try discriminate.
  destruct (advance_sub a sh (ks,kt)) as [k'|] eqn:Ek.
  - destruct (edit (advance_sub a) (sub_leaf a p) k' M) as [N|] eqn:EN;
      inversion E'; subst; clear E'.
    rewrite structuralb_prepend in H; cbn [shape args] in H.
    apply andb_true_iff in H as [Hys HN]; apply andb_true_iff in Hys as [_ Hys].
    exists ys,N; repeat split; auto.
    + change (map_opt (fun u => checked (edit (advance_sub a) (sub_leaf a p) (ks,kt) u)) xs=Some ys).
      now apply map_opt_checked_inv.
    + unfold sub_tail; rewrite Ek. rewrite sub_at_pair_checked.
      unfold sub_at_raw_pair,sub_at_raw. destruct k'; cbn [fst snd] in *.
      rewrite EN; unfold checked,bind_opt; now rewrite HN.
  - inversion E'; subst; clear E'.
    rewrite structuralb_prepend in H; cbn [shape args] in H.
    apply andb_true_iff in H as [Hys HN]; apply andb_true_iff in Hys as [_ Hys].
    exists ys,M; repeat split; auto.
    + change (map_opt (fun u => checked (edit (advance_sub a) (sub_leaf a p) (ks,kt) u)) xs=Some ys).
      now apply map_opt_checked_inv.
    + unfold sub_tail; rewrite Ek; unfold checked,bind_opt; now rewrite HN.
Qed.

Lemma native_sub_at_prepend_intro a p k sh xs ys M N :
  arity_ok sh (length xs)=true ->
  map_opt (sub_at_pair a p k) xs=Some ys ->
  sub_tail a p sh k M=Some N ->
  sub_at_pair a p k (mkCell sh xs |>> M)=Some (mkCell sh ys |>> N).
Proof.
  intros Ha Eys EN.
  change (map_opt (fun u => checked (sub_at_raw_pair a p k u)) xs=Some ys) in Eys.
  destruct (map_opt_checked_some _ _ _ Eys) as [Eys' [Hys El]].
  rewrite sub_at_pair_checked. unfold sub_at_raw_pair,sub_at_raw in *.
  destruct k as [ks kt]; cbn [fst snd] in *; rewrite edit_prepend.
  cbn [shape args with_args]; change (map_opt (edit (advance_sub a) (sub_leaf a p) (ks,kt)) xs=Some ys) in Eys'; rewrite Eys'; cbn [bind_opt].
  unfold sub_tail in EN.
  destruct (advance_sub a sh (ks,kt)) as [k'|] eqn:Ek.
  - rewrite sub_at_pair_checked in EN.
    destruct (checked_some_exact _ _ EN) as [EN' HN].
    unfold sub_at_raw_pair,sub_at_raw in EN'; destruct k'; cbn [fst snd] in EN'.
    rewrite EN'; unfold checked,bind_opt; cbn [option_map].
    rewrite structuralb_prepend; cbn [shape args with_args]; now rewrite El,Ha,Hys,HN.
  - destruct (checked_some_exact _ _ EN) as [E HN]; inversion E; subst N.
    unfold checked,bind_opt; rewrite structuralb_prepend; cbn [shape args with_args].
    now rewrite El,Ha,Hys,HN.
Qed.

Lemma native_sub_stage_second_raw M : forall p k l l',
  sub_at_raw Stage p k l M=sub_at_raw Stage p k l' M.
Proof.
  induction M as [h|c M IHargs IH] using tape_ind; intros p k l l'.
  - reflexivity.
  - unfold sub_at_raw; rewrite !edit_prepend.
    assert (E : map_opt (edit (advance_sub Stage) (sub_leaf Stage p) (k,l)) (args c)=
                map_opt (edit (advance_sub Stage) (sub_leaf Stage p) (k,l')) (args c)).
    { induction IHargs; cbn [map_opt]; [reflexivity|].
      unfold sub_at_raw in H; rewrite (H p k l l'), IHIHargs; reflexivity. }
    rewrite E.
    destruct (map_opt (edit (advance_sub Stage) (sub_leaf Stage p) (k,l')) (args c)) as [ys|];
      cbn [bind_opt]; [|reflexivity].
    unfold advance_sub.
    destruct (keep (shape_action (shape c)) (Local Stage)) eqn:Ek; [|reflexivity].
    cbn [fst snd].
    f_equal; eapply IH.
Qed.

Lemma native_sub_stage_second M p k l l' :
  sub_at Stage p k l M=sub_at Stage p k l' M.
Proof. unfold sub_at; now rewrite (native_sub_stage_second_raw M p k l l'). Qed.

Definition sub_under a (k:LocalDepth) :=
 (fst k + bit(axis_eqb a Stage), snd k + bit(axis_eqb a Term)).

Theorem native_peel_sub_at a b p M : forall k U B x,
  scoped Term x M=true -> peel b M=Some B ->
  sub_at_pair a p k M=Some U ->
  peel b U=sub_at_pair a p (sub_under b k) B.
Proof.
  induction M as [h|c M IHargs IH] using tape_ind; intros [ks kt] U B x HS Ep Esub; [discriminate|].
  rewrite scoped_prepend in HS; apply andb_true_iff in HS as [_ HM].
  rewrite peel_prepend in Ep; destruct c as [sh xs]; cbn [shape] in Ep,HM.
  destruct (native_sub_at_prepend_inv a p (ks,kt) sh xs M U Esub)
    as [ys [N [Eys [EN ->]]]].
  rewrite peel_prepend; cbn [shape].
  destruct sh as [mode|bin role|ax]; try discriminate.
  - unfold sub_tail in EN.
    unfold advance_sub in EN.
    destruct (keep (shape_action (Seal mode)) (Local a)) eqn:Ek.
    + assert (Ea : a=Stage).
      { destruct a; auto. change (seal_mask mode (Local Term)=true) in Ek.
        rewrite seal_mask_proper in Ek; discriminate. }
      subst a. cbn [fst snd] in EN.
      assert (EK : run_action (shape_action (Seal mode)) (depth4 0 ks 0 kt) (Local Stage)=ks).
      { unfold run_action; rewrite Ek; cbn [shape_action increment depth4]; rewrite Nat.mul_1_l,Nat.add_0_r; reflexivity. }
      rewrite EK in EN.
      pose proof (IH _ _ _ _ HM Ep EN) as H.
      rewrite H. unfold sub_at_pair,sub_under; cbn [fst snd].
      apply native_sub_stage_second.
    + destruct (checked_some_exact _ _ EN) as [E _]; inversion E; subst N.
      rewrite Ep; symmetry.
      unfold sub_at_pair, sub_at,sub_at_raw.
      assert (HB : scoped Term (add_depth b 1 (run_action (shape_action (Seal mode)) x)) B=true)
        by (eapply scoped_peel_native; eauto).
      rewrite native_sub_edit_scope_identity with (b:=Term) (x:=add_depth b 1 (run_action (shape_action (Seal mode)) x)).
      * unfold checked,bind_opt. now rewrite (scoped_structural _ _ _ HB).
      * exact HB.
      * unfold sub_under,add_depth,run_action; rewrite Ek. cbn [selected_depth shape_action increment bit fst snd].
        destruct a,b; simpl; lia.
  - destruct role; try discriminate.
    destruct (axis_eqb b (binder_axis bin)) eqn:Eb; try discriminate.
    inversion Ep; subst B. unfold sub_tail,advance_sub in EN.
    unfold sub_under. cbn [shape_action keep run_action increment bit fst snd].
    cbn [shape_action keep] in EN. unfold run_action in EN; cbn [fst snd] in EN.
    assert (Eaxis : b=binder_axis bin) by (destruct b,bin; try discriminate; reflexivity).
    subst b. destruct bin; simpl in *; rewrite ?Nat.add_0_r,?Nat.mul_1_l in EN;
      rewrite ?Nat.add_0_r; symmetry; exact EN.
Qed.

Print Assumptions native_sub_at_prepend_inv.
Print Assumptions native_sub_at_prepend_intro.
Print Assumptions native_peel_sub_at.

Lemma native_sub_term_first_leaf p fs ft n k k' l h :
  scoped Term (depth4 fs 0 ft n) p=true ->
  sub_leaf Term p (k,l) h=sub_leaf Term p (k',l) h.
Proof.
  intro Hp.
  assert (HL : scoped Term (depth4 fs 0 ft (n+l)) (lift Term l 0 p)=true).
  { apply native_lift_term_scope_direct; exact Hp. }
  unfold sub_leaf,selected_depth; cbn [snd].
  destruct (local_index Term h) as [i|]; [|reflexivity].
  destruct (i <? l); [reflexivity|]. destruct (i =? l); [|reflexivity].
  unfold lift_image; cbn [fst snd].
  rewrite (boundary_lift_absent _ Stage Term _ k 0 HL) by reflexivity.
  rewrite (boundary_lift_absent _ Stage Term _ k' 0 HL) by reflexivity.
  reflexivity.
Qed.

Theorem native_sub_term_first_raw M : forall p fs ft n k k' l,
  scoped Term (depth4 fs 0 ft n) p=true ->
  sub_at_raw Term p k l M=sub_at_raw Term p k' l M.
Proof.
  induction M as [h|c M IHargs IH] using tape_ind; intros p fs ft n k k' l Hp.
  - apply (native_sub_term_first_leaf p fs ft n k k' l h Hp).
  - unfold sub_at_raw; rewrite !edit_prepend.
    assert (E : map_opt (edit (advance_sub Term) (sub_leaf Term p) (k,l)) (args c)=
                map_opt (edit (advance_sub Term) (sub_leaf Term p) (k',l)) (args c)).
    { induction IHargs; cbn [map_opt]; [reflexivity|].
      unfold sub_at_raw in H; rewrite (H p fs ft n k k' l Hp), IHIHargs; reflexivity. }
    rewrite E.
    destruct (map_opt (edit (advance_sub Term) (sub_leaf Term p) (k',l)) (args c)) as [ys|];
      cbn [bind_opt]; [|reflexivity].
    unfold advance_sub.
    destruct (keep (shape_action (shape c)) (Local Term)) eqn:Ek; [|reflexivity].
    cbn [fst snd].
    f_equal; eapply IH; exact Hp.
Qed.

Theorem native_sub_term_first M p fs ft n k k' l :
  scoped Term (depth4 fs 0 ft n) p=true ->
  sub_at Term p k l M=sub_at Term p k' l M.
Proof. intro H; unfold sub_at; now rewrite (native_sub_term_first_raw M p fs ft n k k' l H). Qed.

Theorem native_sub_at_other_depth_generic a p fs ft l ks kt M :
  scoped a (depth4 fs 0 ft l) p=true ->
  sub_at a p ks kt M = sub a p (selected_depth a (ks,kt)) M.
Proof.
  intro Hp. destruct a; cbn [sub selected_depth axis_eqb fst snd].
  - apply native_sub_stage_second.
  - exact (native_sub_term_first M p fs ft l ks 0 kt Hp).
Qed.

Print Assumptions native_sub_term_first.
Print Assumptions native_sub_at_other_depth_generic.

Definition single_sub_depth a k : LocalDepth :=
  (if axis_eqb a Stage then k else 0, if axis_eqb a Term then k else 0).
Lemma single_sub_depth_selected a k : selected_depth a (single_sub_depth a k)=k.
Proof. destruct a; reflexivity. Qed.

Definition SingleDepthImage a p :=
  forall k M, sub_at_pair a p k M=sub a p (selected_depth a k) M.
Lemma stage_single_depth_image p : SingleDepthImage Stage p.
Proof. intros [ks kt] M; exact (native_sub_stage_second M p ks kt 0). Qed.
Lemma locally_stage_closed_single_depth a p fs ft lt :
  scoped a (depth4 fs 0 ft lt) p=true -> SingleDepthImage a p.
Proof. intros H [ks kt] M; exact (native_sub_at_other_depth_generic a p fs ft lt ks kt M H). Qed.

Lemma native_sub_single_tail a p k sh M :
  SingleDepthImage a p ->
  sub_tail a p sh (single_sub_depth a k) M =
  if keep (shape_action sh) (Local a)
  then sub a p (k + increment (shape_action sh) (Local a)) M
  else checked (Some M).
Proof.
  intro HI. unfold sub_tail,advance_sub.
  destruct (keep (shape_action sh) (Local a)) eqn:E; [|reflexivity].
  change (sub_at_pair a p (advance_depth sh (single_sub_depth a k)) M =
      sub a p (k+increment (shape_action sh) (Local a)) M).
  rewrite HI,comprehension_advance_selected by exact E.
  now rewrite single_sub_depth_selected.
Qed.

Theorem native_sub_prepend_single a p k c M ys N :
  SingleDepthImage a p ->
  arity_ok (shape c) (length (args c))=true ->
  (keep (shape_action (shape c)) (Local a)=false -> structuralb M=true) ->
  map_opt (sub a p k) (args c)=Some ys ->
  (if keep (shape_action (shape c)) (Local a)
   then sub a p (k+increment (shape_action (shape c)) (Local a)) M
   else Some M)=Some N ->
  sub a p k (c |>> M)=Some (with_args ys c |>> N).
Proof.
  intros HI HA HM Hargs Hbody. destruct c as [sh xs]; cbn [shape args] in *.
  change (sub_at_pair a p (single_sub_depth a k) (mkCell sh xs |>> M)
     =Some (mkCell sh ys |>> N)).
  apply native_sub_at_prepend_intro; [exact HA| |].
  - change (map_opt (sub a p k) xs=Some ys); exact Hargs.
  - rewrite native_sub_single_tail by exact HI.
    destruct (keep (shape_action sh) (Local a)) eqn:E; [exact Hbody|].
    unfold checked,bind_opt. rewrite (HM eq_refl); exact Hbody.
Qed.

Theorem native_sub_prepend_single_inv a p k c M U :
  SingleDepthImage a p -> sub a p k (c |>> M)=Some U ->
  exists ys N,
  map_opt (sub a p k) (args c)=Some ys /\
  (if keep (shape_action (shape c)) (Local a)
   then sub a p (k+increment (shape_action (shape c)) (Local a)) M
   else Some M)=Some N /\ U=(with_args ys c |>> N).
Proof.
  intros HI E; destruct c as [sh xs]; cbn [shape args].
  change (sub_at_pair a p (single_sub_depth a k) (mkCell sh xs|>>M)=Some U) in E.
  destruct (native_sub_at_prepend_inv _ _ _ _ _ _ _ E)
    as [ys [N [Eys [EN ->]]]].
  exists ys,N; split; [exact Eys|split; [|reflexivity]].
  rewrite native_sub_single_tail in EN by exact HI.
  destruct (keep (shape_action sh) (Local a)) eqn:Ek; [exact EN|].
  exact (proj1 (checked_some_exact _ _ EN)).
Qed.
Print Assumptions native_sub_prepend_single.
Print Assumptions native_sub_prepend_single_inv.

(** Direct parallel congruence infrastructure for algebraic cells. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity NativeTypingScope NativeBoundary NativeComprehension NativeLiftAlgebra.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition ScopedPort a M := exists m n, scoped a (depth4 1 m 1 n) M=true.

Lemma port_lift a b k z M : ScopedPort b M -> ScopedPort b (lift a k z M).
Proof.
 intros [m [n H]]; destruct a.
 - exists (m+k),n. eapply native_lift_stage_scope_direct; eauto.
 - exists m,(n+k). eapply native_lift_term_scope_direct; eauto.
Qed.

Lemma port_step b M N : ScopedPort b M -> Step M N -> ScopedPort b N.
Proof. intros [m [n H]] HS; exists m,n; eauto using native_step_scope_direct. Qed.

Lemma port_structural b M : ScopedPort b M -> structuralb M=true.
Proof. intros [m [n H]]; eauto using scoped_structural. Qed.

Lemma port_refl b M : ScopedPort b M -> Step M M.
Proof.
 intros [m [n H]]; eapply scoped_reflexive_native; [|exact H].
 intros []; apply Nat.le_refl.
Qed.

Lemma side_cell_scope sh xs M : arity_ok sh (length xs)=true ->
 side_ok sh xs M -> ScopedPort Term (mkCell sh xs |>> M).
Proof. exact (native_cell_side_scoped sh xs M). Qed.

Lemma step_source_port M N : Step M N -> ScopedPort Term M \/ ScopedPort Stage M.
Proof.
 intros H; destruct (native_step_source_some_scope _ _ H) as [a [m [n HS]]];
 destruct a; [right|left]; exists m,n; exact HS.
Qed.

Lemma native_step_structural M N : Step M N -> structuralb M=true /\ structuralb N=true.
Proof.
 intros HS; destruct (step_source_port _ _ HS) as [HP|HP].
 all: split; [eapply port_structural; exact HP|eapply port_structural; eapply port_step; eauto].
Qed.

Lemma port_sub_at a b p M ks kt : ScopedPort a p -> ScopedPort b M ->
 exists U, sub_at a p ks kt M=Some U /\ ScopedPort b U.
Proof.
 intros [mp [np Hp]] [m [n HM]].
 destruct a.
 - set (x:=depth4 1 (mp+m+ks) 1 n).
   assert (Hspec:SubScopeSpec Stage p (ks,kt) x).
   { exists (mp+m); split; [reflexivity|].
     apply (scoped_stage_term_depth_irrel p 1 (mp+m) 1 np).
     eapply scoped_mono_native; [|exact Hp]; intros [[]|[]]; simpl; lia. }
   assert (Ht : scoped b (add_depth Stage 1 x) M=true).
   { eapply scoped_mono_native; [|exact HM]; intros [[]|[]]; unfold x,add_depth,depth4; simpl; lia. }
   destruct (native_scope_sub_at M Stage p (ks,kt) b x Hspec Ht) as [U [EU HU]].
   exists U; split; [exact EU|exists (mp+m+ks),n; exact HU].
 - set (x:=depth4 1 (mp+m+ks) 1 (np+n+kt)).
   assert (Hspec:SubScopeSpec Term p (ks,kt) x).
   { exists (mp+m),(np+n); repeat split; try reflexivity.
     eapply scoped_mono_native; [|exact Hp]; intros [[]|[]]; simpl; lia. }
   assert (Ht : scoped b (add_depth Term 1 x) M=true).
   { eapply scoped_mono_native; [|exact HM]; intros [[]|[]]; unfold x,add_depth,depth4; simpl; lia. }
   destruct (native_scope_sub_at M Term p (ks,kt) b x Hspec Ht) as [U [EU HU]].
   exists U; split; [exact EU|exists (mp+m+ks),(np+n+kt); exact HU].
Qed.

Lemma port_sub_at_preserve a b p M ks kt U : ScopedPort a p -> ScopedPort b M ->
 sub_at a p ks kt M=Some U -> ScopedPort b U.
Proof.
 intros HP HM E; destruct (port_sub_at _ _ _ _ ks kt HP HM) as [V [EV HV]]; congruence.
Qed.

Lemma sub_at_identity_absent a b p k l x M : scoped b x M=true ->
 x (Local a)<=selected_depth a (k,l) -> sub_at a p k l M=Some M.
Proof.
 intros HS HK; unfold sub_at,sub_at_raw.
 rewrite native_sub_edit_scope_identity with (b:=b) (x:=x) by assumption.
 unfold checked,bind_opt; rewrite (scoped_structural _ _ _ HS); reflexivity.
Qed.

Lemma peel_lift_guard a b k z M : peel b M<>None -> peel b (lift a k z M)<>None.
Proof.
 revert z; induction M as [hd|c M IHargs IH] using tape_ind; intros z E; [contradiction E; reflexivity|].
 rewrite peel_prepend in E; rewrite lift_prepend_native,peel_prepend; cbn [with_args shape].
 destruct (shape c); simpl in *.
 - destruct (seal_mask mode (Local a)); auto.
 - destruct r; [destruct (axis_eqb b (binder_axis b0)); congruence|contradiction].
 - contradiction.
Qed.

Lemma scoped_peel_lift a b k z M B x : scoped Term x M=true ->
 peel b M=Some B ->
 peel b (lift a k z M)=Some (lift a k (z+bit (axis_eqb a b)) B).
Proof.
 revert z B x; induction M as [hd|c M IHargs IH] using tape_ind; intros z B x Hs Ep; [discriminate|].
 rewrite scoped_prepend in Hs; apply andb_true_iff in Hs as [_ HM].
 rewrite peel_prepend in Ep; rewrite lift_prepend_native,peel_prepend; cbn [shape with_args].
 destruct (shape c) as [mode|binder role|ax] eqn:Ec; try discriminate.
 - destruct (keep (shape_action (Seal mode)) (Local a)) eqn:EK.
   + unfold shape_action in *; cbn [increment] in *.
     rewrite Nat.add_0_r. eapply IH; eauto.
   + rewrite Ep; f_equal; symmetry.
     eapply boundary_lift_absent; [eapply scoped_peel_native; eauto|].
     unfold add_depth,run_action; rewrite EK; cbn [shape_action increment Nat.mul_0_l Nat.add_0_l].
     destruct a,b; simpl; lia.
 - destruct role; try discriminate. destruct (axis_eqb b (binder_axis binder)) eqn:EB; [|discriminate].
   inversion Ep; subst B. destruct a,b,binder; try discriminate; simpl; reflexivity.
Qed.

Definition LiftBetaSquare : Prop :=
 forall a b p M U k z,
 ScopedPort b p -> structuralb M=true -> sub b p 0 M=Some U ->
 sub b (lift a k z p) 0 (lift a k (z+bit(axis_eqb a b)) M)=Some (lift a k z U).

(** Reduction is a congruence for lifts as soon as the local beta square
    has been established; the traversal handles all cell shapes at once. *)
Theorem native_parallel_lift_from_beta : LiftBetaSquare -> forall M N, Step M N ->
 forall a k z, Step (lift a k z M) (lift a k z N).
Proof.
 intros HB M N HS; induction HS as [hd|sh xs ys M N out HA Hside Hargs IHargs HM IHM Hr] using Step_ind_full; intros a k z.
 - apply step_leaf.
 - rewrite lift_prepend_native; cbn [args shape with_args].
   assert (Hside' : side_ok sh (map (lift a k z) xs)
      (if keep (shape_action sh) (Local a)
       then lift a k (z+increment (shape_action sh) (Local a)) M else M)).
   { assert (HS : ScopedPort Term (mkCell sh xs |>> M)) by now apply side_cell_scope.
     destruct (port_lift a Term k z _ HS) as [m [n Hs]].
     rewrite lift_prepend_native in Hs; cbn [args shape with_args] in Hs.
     exact (proj2 (scoped_cell_side_native (depth4 1 m 1 n) (mkCell sh (map (lift a k z) xs)) _ (fun b => match b with Stage => Nat.le_refl 1 | Term => Nat.le_refl 1 end) Hs)). }
   assert (Hargs' : Forall2 Step (map (lift a k z) xs) (map (lift a k z) ys)).
   { clear Hside Hargs HM IHM Hr HA Hside'. induction IHargs; cbn; constructor; auto. }
   assert (HM' : Step
      (if keep (shape_action sh) (Local a) then lift a k (z+increment (shape_action sh) (Local a)) M else M)
      (if keep (shape_action sh) (Local a) then lift a k (z+increment (shape_action sh) (Local a)) N else N)).
   { destruct (keep (shape_action sh) (Local a)); auto. }
   assert (HA' : arity_ok sh (length (map (lift a k z) xs))=true) by now rewrite length_map.
   eapply step_cell; try eassumption.
   destruct Hr as [->|[ [Hseal ->]|[b [p [q [B [Esh [Exs [Eys [Hp0 [Hp1 Hsub]]]]]]]]]]].
   + left; rewrite lift_prepend_native; reflexivity.
   + right; left. split; [exact Hseal|].
     destruct sh as [mode|bin r|ax]; try discriminate.
     destruct (keep (shape_action (Seal mode)) (Local a)) eqn:E.
     * simpl; now rewrite Nat.add_0_r.
     * destruct Hside as [_ [_ Hss]]. destruct (Hss eq_refl) as [ms Hs].
       apply (boundary_lift_absent N a Term (run_action (shape_action (Seal mode)) (depth4 1 ms 1 0)) k z).
       -- exact (native_step_scope_direct M N HM Term _ Hs).
       -- unfold run_action; rewrite E; cbn [shape_action increment]; simpl; lia.
   + subst sh xs ys. right; right.
     exists b,(lift a k z p),(lift a k z q),(lift a k (z+bit(axis_eqb a b)) B).
     cbn [shape_action keep increment Nat.add_0_r map].
     repeat split; try reflexivity.
     * now apply peel_lift_guard.
     * destruct Hside as [[m [n Hs]] _].
       rewrite Nat.add_0_r. eapply scoped_peel_lift; [eapply native_step_scope_direct; eauto|exact Hp1].
     * destruct Hside as [[m [n Hs]] [Hps _]].
       inversion Hargs; subst. inversion Hps; subst.
       apply HB; [| |exact Hsub].
       -- eapply (port_step b p q); [destruct b; exact H1|exact H2].
       -- apply (peel_structural_native b N B); [|exact Hp1].
          exact (scoped_structural N Term _ (native_step_scope_direct M N HM Term _ Hs)).
Qed.

Lemma lift_past_zero a k n z M :
 lift a n (z+k) (lift a k 0 M) = lift a k 0 (lift a n z M).
Proof.
 pose proof (native_lift_comm_same M a k n 0 z (Nat.le_0_l _)) as E.
 symmetry; exact E.
Qed.

(** Only a term lift crossing a stage insertion requires an atomic stage
    image, since [lift_image Stage] deliberately ignores the term depth.
    All term insertions and all stage lifts satisfy the algebraic square
    even for unscoped images. *)
Definition LiftSubCompatible a b p : Prop :=
 match a,b with Term,Stage => exists s,p=stage s | _,_ => True end.

Lemma port_lift_sub_compatible a b p : ScopedPort b p -> LiftSubCompatible a b p.
Proof.
 destruct a,b; simpl; auto. intros [m [n H]].
 eapply scoped_stage_atom_shape in H as [s [E _]]; eauto.
Qed.

Lemma splice_prepend_native hd c M :
 splice hd (c |>> M)=option_map (prepend c) (splice hd M).
Proof.
 destruct M as [cs h]; unfold splice,prepend; destruct (splice_coord hd h); reflexivity.
Qed.

Lemma splice_stage_lift_compat hd M :
 forall n z, option_map (lift Stage n z) (splice hd M) =
 splice hd (lift Stage n z M).
Proof.
 induction M as [h|c M IHargs IH] using tape_ind; intros n z.
 - destruct hd as [u s|v], h as [w t|x]; try destruct u; try destruct w;
   cbn [splice option_map splice_coord lift tape_para lift_coord lift_stage base offset];
   try reflexivity.
   + destruct (offset s =? 0); reflexivity.
 - rewrite splice_prepend_native, lift_prepend_native.
   destruct (keep (shape_action (shape c)) (Local Stage)) eqn:E.
   + rewrite splice_prepend_native, <- IH.
     destruct (splice hd M); [|reflexivity]. cbn [option_map].
     rewrite lift_prepend_native, E; reflexivity.
   + rewrite splice_prepend_native.
     destruct (splice hd M); [|reflexivity]. cbn [option_map].
     rewrite lift_prepend_native, E; reflexivity.
Qed.

Lemma lift_image_lift a b n z ks kt p : LiftSubCompatible a b p ->
 lift a n (z+selected_depth a (ks,kt)) (lift_image b p (ks,kt)) =
 lift_image b (lift a n z p) (ks,kt).
Proof.
 intros Hp. destruct a,b; unfold lift_image,selected_depth; cbn [fst snd].
 - apply lift_past_zero.
 - rewrite lift_past_zero. rewrite (native_lift_comm_distinct p Stage Term n kt z 0) by discriminate. reflexivity.
 - destruct Hp as [s ->]. destruct s; reflexivity.
 - rewrite (native_lift_comm_distinct _ Term Stage n ks (z+kt) 0) by discriminate.
   now rewrite lift_past_zero.
Qed.

Lemma lift_sub_leaf_square a b n z ks kt p hd :
 LiftSubCompatible a b p ->
 option_map (lift a n (z+selected_depth a (ks,kt))) (sub_leaf b p (ks,kt) hd) =
 sub_leaf b (lift a n z p) (ks,kt)
    (lift_coord a n (z + selected_depth a (ks,kt) + bit(axis_eqb a b)) hd).
Proof.
 intros Hp.
 destruct b.
 - destruct a.
   + destruct hd as [u [[r|[x|i]] off]|[x|i]];
     cbn [sub_leaf local_index selected_depth fst snd axis_eqb bit lift_coord lift_stage lift_ref base offset];
     try reflexivity.
     destruct (i <? ks) eqn:Elt.
     * assert (Ec : (z+ks <=? i)=false) by (apply Nat.leb_gt; apply Nat.ltb_lt in Elt; lia).
       assert (Ec' : (z+ks+1<=?i)=false) by (apply Nat.leb_gt; apply Nat.ltb_lt in Elt; lia).
       rewrite Ec'. simpl; rewrite Elt. cbn [lift Algebraic.tape_para lift_coord lift_stage lift_ref base offset]. unfold lift_stage; cbn [base offset lift_ref]; now rewrite Ec,Ec'.
     * destruct (i =? ks) eqn:Eeq.
       -- apply Nat.eqb_eq in Eeq; subst i.
          assert (Ec' : (z+ks+1<=?ks)=false) by (apply Nat.leb_gt; lia).
          rewrite Ec'. cbn [local_index]. fold (ks <? ks). rewrite Elt,Nat.eqb_refl.
          change (option_map (lift Stage n (z+ks))
             (splice (StageCoord u (mkStage (StageVar (BVar ks)) off)) (lift_image Stage p (ks,kt))) =
             splice (StageCoord u (mkStage (StageVar (BVar ks)) off))
               (lift_image Stage (lift Stage n z p) (ks,kt))).
          rewrite splice_stage_lift_compat. pose proof (lift_image_lift Stage Stage n z ks kt p Hp) as HE.
          cbn [selected_depth fst snd] in HE. now rewrite HE.
       -- assert (Hlt:ks<i) by (apply Nat.ltb_ge in Elt; apply Nat.eqb_neq in Eeq; lia).
          destruct (z+ks+1<=?i) eqn:EZ.
          ++ assert (EL : (i+n <? ks)=false) by (apply Nat.ltb_ge; lia).
             assert (EE : (i+n =? ks)=false) by (apply Nat.eqb_neq; lia).
             rewrite EL,EE. cbn [option_map lift Algebraic.tape_para lift_coord lift_stage lift_ref base offset set_local_index]; unfold lift_stage; cbn [base offset lift_ref].
             assert (EZ' : (z+ks<=?i-1)=true) by (apply Nat.leb_le; apply Nat.leb_le in EZ; lia).
             rewrite EZ'. replace (i-1+n) with (i+n-1) by lia; reflexivity.
          ++ rewrite Elt,Eeq. cbn [option_map lift Algebraic.tape_para lift_coord lift_stage lift_ref base offset set_local_index]; unfold lift_stage; cbn [base offset lift_ref].
             assert (EZ':(z+ks<=?i-1)=false) by (apply Nat.leb_gt; apply Nat.leb_gt in EZ; lia).
             now rewrite EZ'.
   + destruct Hp as [s ->].
     destruct hd as [u [[r|[x|i]] off]|[x|i]];
       cbn [sub_leaf local_index selected_depth fst snd axis_eqb bit lift_coord lift_stage lift_ref base offset];
       try reflexivity; try now rewrite Nat.add_0_r.
     destruct (i <? ks), (i =? ks); try reflexivity. destruct s,u; reflexivity.
 - destruct a,hd as [u [[r|[x|i]] off]|[x|i]];
     cbn [sub_leaf local_index selected_depth fst snd axis_eqb bit lift_coord lift_stage lift_ref base offset];
     try reflexivity; try (now rewrite Nat.add_0_r).
   + destruct (i <? kt), (i =? kt); try reflexivity.
     cbn [option_map]. change (option_map (lift Stage n (z+ks)) (splice (TermCoord (BVar i)) (lift_image Term p (ks,kt))) =
       splice (TermCoord (BVar i)) (lift_image Term (lift Stage n z p) (ks,kt))).
     destruct (lift_image Term p (ks,kt)) as [cs h] eqn:E.
     pose proof (lift_image_lift Stage Term n z ks kt p Hp) as HE.
     rewrite E in HE. destruct (lift_image Term (lift Stage n z p) (ks,kt)) as [cs' h'] eqn:E'; simpl in *; now rewrite HE.
   + destruct (i <? kt) eqn:Elt.
     * assert (Ec : (z+kt <=? i)=false) by (apply Nat.leb_gt; apply Nat.ltb_lt in Elt; lia).
       assert (Ec' : (z+kt+1<=?i)=false) by (apply Nat.leb_gt; apply Nat.ltb_lt in Elt; lia).
       rewrite Ec'. simpl; rewrite Elt. cbn [lift Algebraic.tape_para lift_coord lift_ref]. now rewrite Ec.
     * destruct (i =? kt) eqn:Eeq.
       -- apply Nat.eqb_eq in Eeq; subst i.
          assert (Ec' : (z+kt+1<=?kt)=false) by (apply Nat.leb_gt; lia).
          rewrite Ec'. cbn [local_index]; fold (kt <? kt); rewrite Elt,Nat.eqb_refl.
          cbn [option_map]. change (option_map (lift Term n (z+kt)) (splice (TermCoord (BVar kt)) (lift_image Term p (ks,kt))) =
            splice (TermCoord (BVar kt)) (lift_image Term (lift Term n z p) (ks,kt))).
          destruct (lift_image Term p (ks,kt)) as [cs h] eqn:E.
          pose proof (lift_image_lift Term Term n z ks kt p Hp) as HE.
          rewrite E in HE. destruct (lift_image Term (lift Term n z p) (ks,kt)) as [cs' h'] eqn:E'; simpl in *; now rewrite HE.
       -- assert (Hlt:kt<i) by (apply Nat.ltb_ge in Elt; apply Nat.eqb_neq in Eeq; lia).
          destruct (z+kt+1<=?i) eqn:EZ.
          ++ assert (EL : (i+n <? kt)=false) by (apply Nat.ltb_ge; lia).
             assert (EE : (i+n =? kt)=false) by (apply Nat.eqb_neq; lia).
             rewrite EL,EE. cbn [option_map lift Algebraic.tape_para lift_coord lift_ref set_local_index].
             assert (EZ' : (z+kt<=?i-1)=true) by (apply Nat.leb_le; apply Nat.leb_le in EZ; lia).
             rewrite EZ'. replace (i-1+n) with (i+n-1) by lia; reflexivity.
          ++ rewrite Elt,Eeq. cbn [option_map lift Algebraic.tape_para lift_coord lift_ref set_local_index].
             assert (EZ':(z+kt<=?i-1)=false) by (apply Nat.leb_gt; apply Nat.leb_gt in EZ; lia).
             now rewrite EZ'.
Qed.

Lemma map_opt_lift_square {A B C D : Type}
 (f:A->option B) (g:C->option D) (l:A->C) (h:B->D) xs :
 Forall (fun x=>option_map h (f x)=g (l x)) xs ->
 map_opt g (map l xs)=option_map (map h) (map_opt f xs).
Proof.
 induction 1; cbn [map map_opt]; [reflexivity|].
 rewrite <- H,IHForall. destruct (f x), (map_opt f l0); reflexivity.
Qed.

Lemma advance_sub_positive a binder r ks kt :
 advance_sub a (Positive binder r) (ks,kt) =
 Some (sub_under (binder_axis binder) (ks,kt)).
Proof.
 destruct a,binder; unfold advance_sub,sub_under,run_action,shape_action,depth4;
 cbn; repeat rewrite Nat.add_0_r; reflexivity.
Qed.
Lemma advance_sub_negative a b ks kt : advance_sub a (Negative b) (ks,kt)=Some (ks,kt).
Proof.
 destruct a; unfold advance_sub,run_action,shape_action,depth4; cbn; now rewrite !Nat.add_0_r.
Qed.
Lemma advance_sub_seal a mode ks kt :
 advance_sub a (Seal mode) (ks,kt) =
 if seal_mask mode (Local a)
 then Some (if seal_mask mode (Local Stage) then ks else 0,0)
 else None.
Proof.
 destruct mode as [[s t]|]; [destruct s,t|]; destruct a; unfold advance_sub,run_action,shape_action,depth4;
 simpl; now rewrite ?Nat.add_0_r.
Qed.

Theorem native_lift_sub_at_raw_square M :
 forall a b n z ks kt p, LiftSubCompatible a b p ->
 option_map (lift a n (z+selected_depth a (ks,kt))) (sub_at_raw b p ks kt M) =
 sub_at_raw b (lift a n z p) ks kt
 (lift a n (z+selected_depth a (ks,kt)+bit(axis_eqb a b)) M).
Proof.
 induction M as [hd|c M IHargs IH] using tape_ind; intros a b n z ks kt p Hp.
 - apply lift_sub_leaf_square; exact Hp.
 - unfold sub_at_raw at 1. rewrite edit_prepend.
   rewrite lift_prepend_native. unfold sub_at_raw at 1.
   rewrite edit_prepend. cbn [shape args with_args].
   assert (EA : map_opt (edit (advance_sub b) (sub_leaf b (lift a n z p)) (ks,kt))
       (map (lift a n (z+selected_depth a (ks,kt)+bit(axis_eqb a b))) (args c)) =
     option_map (map (lift a n (z+selected_depth a (ks,kt))))
        (map_opt (edit (advance_sub b) (sub_leaf b p) (ks,kt)) (args c))).
   { apply map_opt_lift_square,Forall_forall. intros u Hu.
     apply Forall_forall with (x:=u) in IHargs; [apply IHargs; exact Hp|exact Hu]. }
   rewrite EA. destruct (map_opt (edit (advance_sub b) (sub_leaf b p) (ks,kt)) (args c)) as [xs|]; [|reflexivity].
   cbn [option_map bind_opt].
   destruct (shape c) as [mode|binder r|ax] eqn:ES.
   + rewrite !advance_sub_seal.
     cbn [shape_action keep increment].
     destruct mode as [[s t]|]; [destruct s,t|]; destruct a,b;
       cbn [seal_mask selected_depth fst snd axis_eqb bit] in *;
       repeat rewrite Nat.add_0_r;
       try solve [cbn [option_map]; rewrite lift_prepend_native; cbn [with_args args shape]; rewrite ES; cbn [shape_action keep increment seal_mask]; now rewrite ?Nat.add_0_r].
     all: try solve [
       change (exists s,p=stage s) in Hp; destruct Hp as [s ->]; change (lift Term n z (stage s)) with (stage s);
       destruct (edit (advance_sub Stage) (sub_leaf Stage (stage s)) (ks,0) M); [|reflexivity];
       cbn [option_map]; rewrite lift_prepend_native; cbn [with_args args shape]; rewrite ES; cbn [shape_action keep increment seal_mask]; now rewrite ?Nat.add_0_r].
     all: specialize (IH Stage Stage n z ks 0 p Hp);
       unfold sub_at_raw in IH; cbn [selected_depth fst snd axis_eqb bit] in IH;
       rewrite <- IH;
       destruct (edit (advance_sub Stage) (sub_leaf Stage p) (ks,0) M); [|reflexivity];
       cbn [option_map]; rewrite lift_prepend_native; cbn [with_args args shape]; rewrite ES; cbn [shape_action keep increment seal_mask]; now rewrite ?Nat.add_0_r.
   + rewrite !advance_sub_positive.
     cbn [shape_action keep increment sub_under fst snd].
     specialize (IH a b n z (ks+bit(axis_eqb (binder_axis binder) Stage))
                           (kt+bit(axis_eqb (binder_axis binder) Term)) p Hp).
     unfold sub_at_raw in IH.
     assert (EE : z + selected_depth a (ks,kt) + bit(axis_eqb a b) +
            bit(scope_axis_eqb (Local a) (Local (binder_axis binder))) =
          z + selected_depth a
              (ks+bit(axis_eqb (binder_axis binder) Stage),
               kt+bit(axis_eqb (binder_axis binder) Term)) + bit(axis_eqb a b))
       by (destruct a,binder; cbn [selected_depth fst snd axis_eqb bit scope_axis_eqb binder_axis]; lia).
     unfold sub_under; cbn [fst snd]; rewrite EE, <- IH.
     destruct (edit (advance_sub b) (sub_leaf b p)
          (ks+bit(axis_eqb (binder_axis binder) Stage), kt+bit(axis_eqb (binder_axis binder) Term)) M);
       [|reflexivity].
     cbn [option_map]. rewrite lift_prepend_native; cbn [with_args args shape]; rewrite ES.
     f_equal. f_equal.
     destruct a,binder; cbn [selected_depth fst snd axis_eqb bit scope_axis_eqb binder_axis shape_action keep increment]; replace (z+ks+1) with (z+(ks+1)) by lia; replace (z+kt+1) with (z+(kt+1)) by lia; now rewrite ?Nat.add_0_r.
   + rewrite !advance_sub_negative. cbn [shape_action keep increment]; repeat rewrite Nat.add_0_r.
     specialize (IH a b n z ks kt p Hp); unfold sub_at_raw in IH. rewrite <- IH.
     destruct (edit (advance_sub b) (sub_leaf b p) (ks,kt) M); [|reflexivity].
     cbn [option_map]. rewrite lift_prepend_native; cbn [with_args args shape]; rewrite ES; simpl; now rewrite Nat.add_0_r.
Qed.

Lemma sub_at_checked_raw a p ks kt M U : sub_at a p ks kt M=Some U ->
 sub_at_raw a p ks kt M=Some U /\ structuralb U=true.
Proof.
 unfold sub_at,checked,bind_opt; destruct (sub_at_raw a p ks kt M) as [V|] eqn:E; [|discriminate].
 destruct (structuralb V) eqn:ES; [|discriminate].
 intros H; inversion H; subst; auto.
Qed.

Theorem native_lift_sub_at_checked_square a b p M U n z ks kt :
 LiftSubCompatible a b p -> sub_at b p ks kt M=Some U ->
 sub_at b (lift a n z p) ks kt (lift a n (z+selected_depth a (ks,kt)+bit(axis_eqb a b)) M)
 =Some (lift a n (z+selected_depth a (ks,kt)) U).
Proof.
 intros HP E. destruct (sub_at_checked_raw _ _ _ _ _ _ E) as [ER HU].
 pose proof (native_lift_sub_at_raw_square M a b n z ks kt p HP) as H.
 rewrite ER in H. cbn [option_map] in H.
 unfold sub_at,checked,bind_opt. rewrite <- H, (lift_structural_native _ _ _ _ HU); reflexivity.
Qed.

Theorem native_lift_beta_square_general a b p M U k z :
 LiftSubCompatible a b p -> sub b p 0 M=Some U ->
 sub b (lift a k z p) 0 (lift a k (z+bit(axis_eqb a b)) M)=Some (lift a k z U).
Proof.
 intros HP E.
 assert (H : sub_at b p 0 0 M=Some U) by (destruct b; exact E).
 destruct (sub_at_checked_raw _ _ _ _ _ _ H) as [ER HU].
 pose proof (native_lift_sub_at_raw_square M a b k z 0 0 p HP) as HS.
 replace (selected_depth a (0,0)) with 0 in HS by (destruct a; reflexivity).
 rewrite Nat.add_0_r,ER in HS. cbn [option_map] in HS.
 assert (H' : sub_at b (lift a k z p) 0 0
 (lift a k (z+bit (axis_eqb a b)) M)=Some (lift a k z U)).
 { unfold sub_at,checked,bind_opt. rewrite <- HS, (lift_structural_native _ _ _ _ HU); reflexivity. }
 destruct b; exact H'.
Qed.

Theorem native_lift_beta_square : LiftBetaSquare.
Proof.
 intros a b p M U k z HP _ E; apply native_lift_beta_square_general;
 auto using port_lift_sub_compatible.
Qed.

Theorem native_parallel_lift M N : Step M N ->
 forall a k z, Step (lift a k z M) (lift a k z N).
Proof. exact (native_parallel_lift_from_beta native_lift_beta_square M N). Qed.

Print Assumptions native_lift_beta_square.
Print Assumptions native_parallel_lift.

Lemma stage_port_step_id p q : ScopedPort Stage p -> Step p q -> q=p.
Proof.
 intros [m [n HP]] HS. destruct (scoped_stage_atom_shape _ _ HP) as [s [-> _]].
 inversion HS; [reflexivity|destruct m0; discriminate].
Qed.

Lemma scoped_sub_leaf_parallel a p q ks kt hd U V :
 ScopedPort a p -> Step p q ->
 sub_leaf a p (ks,kt) hd=Some U -> sub_leaf a q (ks,kt) hd=Some V ->
 Step U V.
Proof.
 intros HP HS.
 destruct a.
 - assert (q=p) by (eapply stage_port_step_id; eauto). subst q.
   intros E F; rewrite E in F; inversion F; subst.
   destruct HP as [m [n H]]; destruct (scoped_stage_atom_shape _ _ H) as [s [-> _]].
   destruct hd as [u [[r|[x|i]] off]|[x|i]];
    cbn [sub_leaf local_index selected_depth fst snd] in E;
    try (inversion E; apply step_leaf).
   destruct (i <? ks),(i =? ks); try (inversion E; apply step_leaf).
   destruct u,s; inversion E; apply step_leaf.
 - intros E F. destruct hd as [v s|[x|i]];
    cbn [sub_leaf local_index selected_depth fst snd] in E,F;
    try (inversion E; inversion F; apply step_leaf).
   destruct (i <? kt),(i =? kt);
     try (inversion E; inversion F; apply step_leaf).
   assert (EU : splice (TermCoord (BVar i)) (lift_image Term p (ks,kt)) = Some (lift_image Term p (ks,kt)))
     by (destruct (lift_image Term p (ks,kt)); reflexivity).
   assert (EV : splice (TermCoord (BVar i)) (lift_image Term q (ks,kt)) = Some (lift_image Term q (ks,kt)))
     by (destruct (lift_image Term q (ks,kt)); reflexivity).
   rewrite EU in E; rewrite EV in F. inversion E; inversion F; subst.
   unfold lift_image; cbn [fst snd].
   apply native_parallel_lift, native_parallel_lift, HS.
Qed.

Lemma native_parallel_sub_leaf a p q k hd U V :
 ScopedPort a p -> Step p q ->
 sub_at_pair a p k (Node [] hd)=Some U ->
 sub_at_pair a q k (Node [] hd)=Some V ->
 Step U V.
Proof.
 destruct k as [ks kt]; cbn [sub_at_pair fst snd].
 intros HP HS E F.
 destruct (sub_at_checked_raw _ _ _ _ _ _ E) as [ER _].
 destruct (sub_at_checked_raw _ _ _ _ _ _ F) as [FR _].
 exact (scoped_sub_leaf_parallel a p q ks kt hd U V HP HS ER FR).
Qed.

Lemma port_sub_pair a b p M k : ScopedPort a p -> ScopedPort b M ->
 exists U, sub_at_pair a p k M=Some U /\ ScopedPort b U.
Proof. apply port_sub_at. Qed.

Lemma native_parallel_sub_args a p q k b xs ys us :
 ScopedPort a q ->
 Forall (ScopedPort b) xs ->
 Forall2 Step xs ys ->
 Forall2 (fun M N => forall k U V,
   sub_at_pair a p k M=Some U -> sub_at_pair a q k N=Some V -> Step U V) xs ys ->
 map_opt (sub_at_pair a p k) xs=Some us ->
 exists vs, map_opt (sub_at_pair a q k) ys=Some vs /\ Forall2 Step us vs.
Proof.
 intros HP Hscope Hsteps IHargs; revert us Hscope Hsteps.
 induction IHargs; intros us Hscope Hsteps E.
 - inversion E; exists []; split; constructor.
 - inversion Hscope as [|? ? HX HXX]; subst; inversion Hsteps as [|? ? ? ? Hxy Hs]; subst.
   cbn [map_opt] in E.
   destruct (sub_at_pair a p k x) as [u|] eqn:EU; [|discriminate].
   destruct (map_opt (sub_at_pair a p k) l) as [us'|] eqn:Eus; [|discriminate].
   inversion E; subst.
   destruct (port_sub_pair a b q y k HP (port_step b x y HX Hxy)) as [v [EV _]].
   destruct (IHIHargs us' HXX Hs eq_refl) as [vs [Evs Hvs]].
   exists (v::vs); split; [cbn [map_opt]; now rewrite EV,Evs|constructor; eauto].
Qed.

Lemma native_parallel_sub_tail a p q sh k M N U :
 ScopedPort a q -> raw_wf M -> Step M N ->
 (forall k U V, sub_at_pair a p k M=Some U -> sub_at_pair a q k N=Some V -> Step U V) ->
 sub_tail a p sh k M=Some U ->
 exists V, sub_tail a q sh k N=Some V /\ Step U V.
Proof.
 intros HQ HM HS IH. unfold sub_tail.
 destruct (advance_sub a sh k) eqn:E.
 - intros HU; destruct (port_sub_pair a Term q N l HQ (port_step Term M N HM HS)) as [V [EV HV]].
   exists V; split; eauto.
 - intros H. destruct (checked_some_exact _ _ H) as [E' _]; inversion E'; subst.
   exists N; split; [unfold checked,bind_opt; rewrite (proj2 (native_step_structural _ _ HS)); reflexivity|exact HS].
Qed.

Lemma sub_tail_seal_result a p mode k M N V :
 Step M N -> side_ok (Seal mode) [] M ->
 sub_tail a p (Seal mode) k N=Some V ->
 sub_at_pair a p k N=Some V.
Proof.
 intros HS [_ [_ Hss]] H. destruct k as [ks kt].
 unfold sub_tail in H; rewrite advance_sub_seal in H.
 destruct (seal_mask mode (Local a)) eqn:HK.
 - assert (a=Stage) by (destruct a; auto; rewrite seal_mask_proper in HK; discriminate).
   subst a; rewrite HK in H. unfold sub_at_pair in *; cbn [fst snd] in *.
   rewrite (native_sub_stage_second N p ks kt 0); exact H.
 - destruct (checked_some_exact _ _ H) as [E _]; inversion E; subst V.
   destruct (Hss eq_refl) as [i Hscope].
   pose proof (native_step_scope_direct M N HS Term _ Hscope) as HT.
   apply (sub_at_identity_absent a Term p ks kt (run_action (shape_action (Seal mode)) (depth4 1 i 1 0)) N HT).
   unfold run_action; change (seal_mask mode (Local a)=false) in HK.
   simpl; rewrite HK; destruct a; simpl; lia.
Qed.

Definition SubstitutionBetaSquare : Prop :=
 forall a b p q B U T Q P ks kt,
 ScopedPort a p -> ScopedPort b q -> raw_wf B ->
 sub b q 0 B=Some U ->
 sub_at_pair a p (ks,kt) U=Some T ->
 sub_at_pair a p (ks,kt) q=Some Q ->
 sub_at_pair a p (sub_under b (ks,kt)) B=Some P ->
 sub b Q 0 P=Some T.

Theorem native_parallel_sub_from_beta : SubstitutionBetaSquare ->
 forall M N, Step M N -> forall a p q k U V,
 ScopedPort a p -> Step p q ->
 sub_at_pair a p k M=Some U -> sub_at_pair a q k N=Some V -> Step U V.
Proof.
 intros HB M N HS; induction HS as [hd|sh xs ys M N out HA Hside Hargs IHargs HM IHM Hr] using Step_ind_full;
 intros a p q k U V HP HS EU EV.
 - eapply native_parallel_sub_leaf; eauto.
 - pose proof (port_step a p q HP HS) as HQ.
   destruct (native_sub_at_prepend_inv _ _ _ _ _ _ _ EU) as [us [Mu [Eus [EMu ->]]]].
   assert (Hpa : Forall (ScopedPort (argument_sort sh)) xs) by exact (proj1 (proj2 Hside)).
   assert (IHargs' : Forall2 (fun M N=>forall k U V,
     sub_at_pair a p k M=Some U -> sub_at_pair a q k N=Some V -> Step U V) xs ys).
   { clear Hargs Hside Hpa HA Eus EMu EU EV HM IHM Hr. induction IHargs; constructor; auto.
     intros k0 U0 V0 E F; exact (H a p q k0 U0 V0 HP HS E F). }
   destruct (native_parallel_sub_args a p q k (argument_sort sh) xs ys us HQ Hpa Hargs IHargs' Eus)
      as [vs [Evs Hvs]].
   assert (IHM' : forall k U V, sub_at_pair a p k M=Some U -> sub_at_pair a q k N=Some V -> Step U V).
   { intros k0 U0 V0 E F; exact (IHM a p q k0 U0 V0 HP HS E F). }
   destruct (native_parallel_sub_tail a p q sh k M N Mu HQ (proj1 Hside) HM IHM' EMu)
      as [Nv [ENv HNv]].
   assert (Hside' : side_ok sh us Mu).
   { destruct (port_sub_at_preserve a Term p (mkCell sh xs |>> M) (fst k) (snd k)
        (mkCell sh us |>> Mu) HP (side_cell_scope sh xs M HA Hside) EU) as [m [n Hsc]].
     exact (proj2 (scoped_cell_side_native (depth4 1 m 1 n) (mkCell sh us) Mu
          (fun a=>match a with Stage=>Nat.le_refl 1|Term=>Nat.le_refl 1 end) Hsc)). }
   assert (HAus:arity_ok sh (length us)=true).
   { unfold sub_at_pair in Eus.
     change (map_opt (fun M => checked (sub_at_raw_pair a p k M)) xs=Some us) in Eus.
     destruct (map_opt_checked_some _ _ _ Eus) as [_ [_ El]]; now rewrite El. }
   assert (HAys:arity_ok sh (length ys)=true) by now rewrite <- (scoped_step_length _ _ Hargs).
   eapply step_cell; [exact HAus|exact Hside'|exact Hvs|exact HNv|].
   destruct Hr as [->|[[Hseal ->]|[b [P [Q [B [Esh [Exs [Eys [Hp0 [Hp1 Hsub]]]]]]]]]]].
   + left. pose proof (native_sub_at_prepend_intro _ _ _ _ _ _ _ _ HAys Evs ENv) as E.
     rewrite EV in E; congruence.
   + right; left. split; [exact Hseal|].
     destruct sh as [mode|bin r|ax]; try discriminate.
     destruct xs; [|discriminate].
     pose proof (sub_tail_seal_result a q mode k M N Nv HM Hside ENv) as E.
     rewrite EV in E; congruence.
   + subst sh xs ys. right; right.
     unfold sub_tail in EMu,ENv. destruct k as [ks kt].
     rewrite !advance_sub_negative in EMu,ENv.
     cbn [map_opt] in Eus,Evs.
     destruct (sub_at_pair a p (ks,kt) P) as [Pu|] eqn:EPu; [|discriminate].
     destruct (sub_at_pair a q (ks,kt) Q) as [Qv|] eqn:EQv; [|discriminate].
     inversion Eus; inversion Evs; subst us vs.
     assert (HqP : ScopedPort b Q).
     { inversion Hargs; subst. inversion Hpa; subst. destruct b; eapply port_step; eauto. }
     destruct (proj1 Hside) as [m [n HMsc]].
     pose proof (native_step_scope_direct _ _ HM _ _ HMsc) as HNsc.
     assert (HBsc : ScopedPort Term B).
     { exists (m+1),(n+1). eapply (scoped_mono_native B Term (add_depth b 1 (depth4 1 m 1 n))).
       - intros [[]|[]]; unfold add_depth,depth4; simpl; destruct b; simpl; lia.
       - exact (scoped_peel_native b N B _ HNsc Hp1). }
     destruct (port_sub_pair a Term q B (sub_under b (ks,kt)) HQ HBsc) as [Bv [EBv _]].
     exists b,Pu,Qv,Bv; repeat split; try reflexivity.
     * destruct (peel b M) as [B0|] eqn:EB0; [|contradiction].
       pose proof (native_peel_sub_at a b p M (ks,kt) Mu B0 (depth4 1 m 1 n) HMsc EB0 EMu) as E.
       assert (HB0sc : ScopedPort Term B0).
       { exists (m+1),(n+1). eapply (scoped_mono_native B0 Term (add_depth b 1 (depth4 1 m 1 n))).
         - intros [[]|[]]; unfold add_depth,depth4; simpl; destruct b; simpl; lia.
         - exact (scoped_peel_native b M B0 _ HMsc EB0). }
       destruct (port_sub_pair a Term p B0 (sub_under b (ks,kt)) HP HB0sc) as [B0u [E0 _]].
       rewrite E,E0; discriminate.
     * rewrite (native_peel_sub_at a b q N (ks,kt) Nv B (depth4 1 m 1 n) HNsc Hp1 ENv); exact EBv.
     * exact (HB a b q Q B out V Qv Bv ks kt HQ HqP HBsc Hsub EV EQv EBv).
Qed.
Print Assumptions native_parallel_sub_from_beta.

Lemma sub_under_single_selected a b k :
 selected_depth a (sub_under b (single_sub_depth a k))=k+bit(axis_eqb a b).
Proof. destruct a,b; reflexivity. Qed.

(** The ordinary one-cutoff exchange follows from the generic two-cutoff
    square, whenever the fixed substitution image admits the one-cutoff
    interface (in particular all local semantic images). *)
Theorem native_single_sub_beta_from_square : SubstitutionBetaSquare ->
 forall a b p q M k,
 ScopedPort a p -> SingleDepthImage a p -> ScopedPort b q -> raw_wf M ->
 bind_opt (sub b q 0 M) (sub a p k) =
 bind_opt (sub a p k q)
   (fun Q=>bind_opt (sub a p (k+bit(axis_eqb a b)) M) (sub b Q 0)).
Proof.
 intros Hbeta a b p q M k HP Hsingle HQ HM.
 destruct (port_sub_pair b Term q M (0,0) HQ HM) as [U [EU HU]].
 destruct (port_sub_pair a Term p U (single_sub_depth a k) HP HU) as [T [ET HT]].
 destruct (port_sub_pair a b p q (single_sub_depth a k) HP HQ) as [Q [EQ Hq]].
 destruct (port_sub_pair a Term p M (sub_under b (single_sub_depth a k)) HP HM) as [P [EP HPP]].
 assert (EU' : sub b q 0 M=Some U) by (destruct b; exact EU).
 destruct (single_sub_depth a k) as [ks kt] eqn:EK.
 pose proof (Hbeta a b p q M U T Q P ks kt HP HQ HM EU' ET EQ EP) as H.
 rewrite Hsingle in ET,EQ,EP.
 assert (E0:selected_depth a (ks,kt)=k) by (rewrite <- EK; apply single_sub_depth_selected).
 assert (E1:selected_depth a (sub_under b (ks,kt))=k+bit(axis_eqb a b))
   by (rewrite <- EK; apply sub_under_single_selected).
 rewrite E0 in ET,EQ; rewrite E1 in EP.
 rewrite EU', EQ; cbn [bind_opt]. rewrite ET,EP; cbn [bind_opt]. now rewrite H.
Qed.

Print Assumptions native_single_sub_beta_from_square.

(** Commutation of a weakening below the substituted slot with the
    substitution, directly on native tapes. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicity NativeLiftAlgebra.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma lift_ref_before_shift k n c z v :
  c<=z -> z<=c+k ->
  lift_ref n z (lift_ref k c v)=lift_ref (k+n) c v.
Proof.
  intros Hcz Hzk. destruct v as [x|i]; [reflexivity|].
  unfold lift_ref. destruct (c<=?i) eqn:E; cbn.
  - apply Nat.leb_le in E. assert (G:(z<=?i+k)=true) by (apply Nat.leb_le;lia).
    rewrite G. f_equal; lia.
  - apply Nat.leb_gt in E. assert (G:(z<=?i)=false) by (apply Nat.leb_gt;lia).
    now rewrite G.
Qed.
Lemma lift_coord_before_shift a k n c z h :
  c<=z -> z<=c+k ->
  lift_coord a n z (lift_coord a k c h)=lift_coord a (k+n) c h.
Proof.
  intros H G; destruct a,h as [u [[t|v] off]|v]; try reflexivity.
  - unfold lift_coord,lift_stage; cbn [base offset]; now rewrite lift_ref_before_shift.
  - cbn [lift_coord]; now rewrite lift_ref_before_shift.
Qed.
Theorem native_lift_before_shift M :
  forall a k n c z, c<=z -> z<=c+k ->
  lift a n z (lift a k c M)=lift a (k+n) c M.
Proof.
  induction M as [h|cell M Iargs IH] using tape_ind; intros a k n c z H G.
  - change (Node [] (lift_coord a n z (lift_coord a k c h))=
      Node [] (lift_coord a (k+n) c h)). now rewrite lift_coord_before_shift.
  - rewrite !lift_prepend_native; cbn [shape args with_args]. rewrite map_map.
    assert (E: map (fun u=>lift a n z (lift a k c u)) (args cell)=
      map (lift a (k+n) c) (args cell)).
    { apply map_ext_in; intros u Hu. apply Forall_forall with (x:=u) in Iargs; auto. }
    rewrite E; f_equal.
    destruct (keep (shape_action (shape cell)) (Local a)) eqn:K; [|reflexivity].
    apply IH; lia.
Qed.

Definition raised_local a n (k:LocalDepth) :=
  (fst k + (if axis_eqb a Stage then n else 0), snd k + (if axis_eqb a Term then n else 0)).
Lemma raise_depth_selected a b n k :
  selected_depth b (raised_local a n k)=
  selected_depth b k + (if axis_eqb a b then n else 0).
Proof. destruct a,b,k; reflexivity. Qed.

Lemma lift_image_before a b p n z k :
  LiftSubCompatible a b p -> z <= selected_depth a k ->
  lift a n z (lift_image b p k)=lift_image b p (raised_local a n k).
Proof.
  intros Hp Hz. destruct k as [ks kt]. destruct a,b; unfold lift_image,selected_depth,raised_local; cbn [selected_depth fst snd axis_eqb] in Hz; cbn [fst snd axis_eqb]; rewrite ?Nat.add_0_r.
  - eapply native_lift_before_shift; lia.
  - eapply native_lift_before_shift; lia.
  - destruct Hp as [s ->]. reflexivity.
  - rewrite (native_lift_comm_distinct _ Term Stage n ks z 0) by discriminate.
    f_equal; eapply native_lift_before_shift; lia.
Qed.

Lemma splice_term_exact v p : splice (TermCoord v) p=Some p.
Proof. destruct p; reflexivity. Qed.
Lemma splice_stage_target_index u k n off p :
  splice (StageCoord u (mkStage (StageVar (BVar k)) off)) p =
  splice (StageCoord u (mkStage (StageVar (BVar (k+n))) off)) p.
Proof. destruct p as [cs [v s|w]]; destruct u; try destruct v; reflexivity. Qed.

Lemma lift_sub_before_leaf a b n z ks kt p hd :
  LiftSubCompatible a b p ->
  z<=selected_depth a (ks,kt) ->
  option_map (lift a n z) (sub_leaf b p (ks,kt) hd) =
  sub_leaf b p (raised_local a n (ks,kt)) (lift_coord a n z hd).
Proof.
  intros Hp Hz.
  destruct b.
  - destruct a.
    + destruct hd as [u [[r|[x|i]] off]|[x|i]];
      cbn [sub_leaf local_index selected_depth raised_local fst snd axis_eqb lift_coord lift_stage lift_ref base offset]; cbn [selected_depth fst snd] in Hz;
      try reflexivity.
      destruct (i <? ks) eqn:Elt.
      * destruct (z<=?i) eqn:EZ;
        assert (G:(if z<=?i then i+n else i) <? ks+n=true)
           by (rewrite EZ; apply Nat.ltb_lt; apply Nat.ltb_lt in Elt; lia);
        rewrite EZ in G; rewrite G;
        cbn [option_map lift tape_para lift_coord lift_stage lift_ref base offset];
        unfold lift_stage; cbn [base offset lift_ref]; now rewrite EZ.
      * destruct (i=?ks) eqn:Eeq.
        -- apply Nat.eqb_eq in Eeq; subst.
           assert (EZ:(z<=?ks)=true) by (apply Nat.leb_le; cbn [selected_depth fst snd] in Hz; lia).
           rewrite EZ. simpl; rewrite Nat.ltb_irrefl,Nat.eqb_refl.
           change (option_map (lift Stage n z)
             (splice (StageCoord u (mkStage (StageVar (BVar ks)) off)) (lift_image Stage p (ks,kt))) =
             splice (StageCoord u (mkStage (StageVar (BVar (ks+n))) off))
               (lift_image Stage p (raised_local Stage n (ks,kt)))).
           rewrite splice_stage_lift_compat, lift_image_before by auto.
           apply splice_stage_target_index.
        -- assert (Hki:ks<i) by (apply Nat.ltb_ge in Elt; apply Nat.eqb_neq in Eeq; lia).
           assert (EZ:(z<=?i)=true) by (apply Nat.leb_le; lia).
           rewrite EZ.
           assert (E1:(i+n <? ks+n)=false) by (apply Nat.ltb_ge;lia).
           assert (E2:(i+n =? ks+n)=false) by (apply Nat.eqb_neq;lia).
           rewrite E1,E2.
           cbn [option_map lift tape_para lift_coord lift_stage lift_ref base offset set_local_index];
             unfold lift_stage; cbn [base offset lift_ref].
           assert (E3:(z<=?i-1)=true) by (apply Nat.leb_le;lia).
           rewrite E3; replace (i-1+n) with (i+n-1) by lia; reflexivity.
    + destruct Hp as [s ->].
      destruct hd as [u [[r|[x|i]] off]|[x|i]];
        cbn [sub_leaf local_index selected_depth raised_local fst snd axis_eqb lift_coord lift_stage lift_ref base offset]; try reflexivity.
      rewrite Nat.add_0_r. destruct (i <? ks),(i =? ks); try reflexivity. destruct s as [[r|v] off']; destruct u; try destruct v; unfold lift_image,raised_local; cbn [fst snd axis_eqb]; now rewrite ?Nat.add_0_r.
  - destruct a, hd as [u [[r|[x|i]] off]|[x|i]];
      cbn [sub_leaf local_index selected_depth raised_local fst snd axis_eqb lift_coord lift_stage lift_ref base offset]; cbn [selected_depth fst snd] in Hz;
      try reflexivity; try rewrite Nat.add_0_r.
    + destruct (i <? kt),(i =? kt); try reflexivity.
      change (option_map (lift Stage n z) (splice (TermCoord (BVar i)) (lift_image Term p (ks,kt))) =
        splice (TermCoord (BVar i)) (lift_image Term p (raised_local Stage n (ks,kt)))).
      rewrite !splice_term_exact; cbn [option_map]; f_equal.
      now apply lift_image_before.
    + destruct (i <? kt) eqn:Elt.
      * destruct (z<=?i) eqn:EZ;
        assert (G:(if z<=?i then i+n else i) <? kt+n=true)
           by (rewrite EZ; apply Nat.ltb_lt; apply Nat.ltb_lt in Elt; lia);
        rewrite EZ in G; rewrite G;
        cbn [option_map lift tape_para lift_coord lift_ref]; now rewrite EZ.
      * destruct (i=?kt) eqn:Eeq.
        -- apply Nat.eqb_eq in Eeq; subst.
           assert (EZ:(z<=?kt)=true) by (apply Nat.leb_le; lia).
           rewrite EZ. cbn [local_index]; rewrite Nat.ltb_irrefl,Nat.eqb_refl.
           change (option_map (lift Term n z)
             (splice (TermCoord (BVar kt)) (lift_image Term p (ks,kt))) =
             splice (TermCoord (BVar (kt+n))) (lift_image Term p (raised_local Term n (ks,kt)))).
           rewrite !splice_term_exact; cbn [option_map]; f_equal.
           now apply lift_image_before.
        -- assert (Hki:kt<i) by (apply Nat.ltb_ge in Elt; apply Nat.eqb_neq in Eeq; lia).
           assert (EZ:(z<=?i)=true) by (apply Nat.leb_le; lia).
           rewrite EZ.
           assert (E1:(i+n <? kt+n)=false) by (apply Nat.ltb_ge;lia).
           assert (E2:(i+n =? kt+n)=false) by (apply Nat.eqb_neq;lia).
           rewrite E1,E2.
           cbn [option_map lift tape_para lift_coord lift_ref set_local_index];
           assert (E3:(z<=?i-1)=true) by (apply Nat.leb_le;lia).
           rewrite E3; replace (i-1+n) with (i+n-1) by lia; reflexivity.
Qed.

Lemma advance_sub_raised a b sh n k :
  advance_sub b sh (raised_local a n k) =
  option_map (fun k' =>
    if keep (shape_action sh) (Local a) then raised_local a n k' else k')
    (advance_sub b sh k).
Proof.
  destruct k as [ks kt]. unfold advance_sub.
  destruct (keep (shape_action sh) (Local b)) eqn:Eb; [|reflexivity].
  unfold raised_local,run_action; cbn [fst snd option_map].
  destruct a; cbn [axis_eqb];
    destruct (keep (shape_action sh) (Local Stage)),
      (keep (shape_action sh) (Local Term)); cbn [bit depth4];
    f_equal; f_equal; lia.
Qed.
Lemma advance_sub_selected_any a b sh k k' :
  advance_sub b sh k=Some k' ->
  keep (shape_action sh) (Local a)=true ->
  selected_depth a k'=selected_depth a k+increment (shape_action sh) (Local a).
Proof.
  unfold advance_sub.
  destruct (keep (shape_action sh) (Local b)); [|discriminate].
  intros E H; inversion E; subst k'; destruct k as [ks kt],a;
    cbn [selected_depth fst snd]; unfold run_action; rewrite H; cbn [depth4 bit]; lia.
Qed.

Theorem native_lift_sub_before_raw M :
  forall a b n z ks kt p, LiftSubCompatible a b p ->
  z<=selected_depth a (ks,kt) ->
  option_map (lift a n z) (sub_at_raw b p ks kt M) =
  sub_at_raw_pair b p (raised_local a n (ks,kt)) (lift a n z M).
Proof.
  induction M as [hd|c M IHargs IH] using tape_ind; intros a b n z ks kt p Hp Hz.
  - exact (lift_sub_before_leaf a b n z ks kt p hd Hp Hz).
  - unfold sub_at_raw at 1. rewrite edit_prepend, lift_prepend_native.
    unfold sub_at_raw_pair,sub_at_raw. rewrite edit_prepend.
    cbn [shape args with_args].
    assert (EA : map_opt (edit (advance_sub b) (sub_leaf b p) (raised_local a n (ks,kt)))
      (map (lift a n z) (args c))=
      option_map (map (lift a n z))
      (map_opt (edit (advance_sub b) (sub_leaf b p) (ks,kt)) (args c))).
    { apply map_opt_lift_square,Forall_forall. intros u Hu.
      apply Forall_forall with (x:=u) in IHargs; [apply IHargs; assumption|exact Hu]. }
    assert (ER : (fst (raised_local a n (ks,kt)),snd (raised_local a n (ks,kt))) =
      raised_local a n (ks,kt)) by (destruct (raised_local a n (ks,kt)); reflexivity).
    rewrite ER.
    rewrite EA. destruct (map_opt (edit (advance_sub b) (sub_leaf b p) (ks,kt)) (args c)) as [xs|]; [|reflexivity].
    cbn [option_map bind_opt].
    rewrite advance_sub_raised.
    destruct (advance_sub b (shape c) (ks,kt)) as [k'|] eqn:Esub.
    + cbn [option_map].
      destruct (keep (shape_action (shape c)) (Local a)) eqn:Ek.
      * pose proof (advance_sub_selected_any a b _ _ _ Esub Ek) as Es.
        assert (Hz' : z+increment (shape_action (shape c)) (Local a)<=selected_depth a k') by lia.
        destruct k' as [s t].
        specialize (IH a b n (z+increment (shape_action (shape c)) (Local a)) s t p Hp Hz').
        unfold sub_at_raw_pair,sub_at_raw in IH.
        replace (fst (raised_local a n (s,t)), snd (raised_local a n (s,t))) with (raised_local a n (s,t)) in IH by (destruct (raised_local a n (s,t)); reflexivity).
        rewrite <- IH.
        destruct (edit (advance_sub b) (sub_leaf b p) (s,t) M); [|reflexivity].
        cbn [option_map]; rewrite lift_prepend_native; cbn [shape args with_args]; now rewrite Ek.
      * destruct (edit (advance_sub b) (sub_leaf b p) k' M); [|reflexivity].
        cbn [option_map]; rewrite lift_prepend_native; cbn [shape args with_args]; now rewrite Ek.
    + cbn [option_map]. rewrite lift_prepend_native. reflexivity.
Qed.

Theorem native_lift_sub_before_checked a b p M U n z ks kt :
  LiftSubCompatible a b p -> z<=selected_depth a (ks,kt) ->
  sub_at b p ks kt M=Some U ->
  sub_at_pair b p (raised_local a n (ks,kt)) (lift a n z M)=Some (lift a n z U).
Proof.
  intros H Hle E.
  destruct (sub_at_checked_raw _ _ _ _ _ _ E) as [ER HU].
  pose proof (native_lift_sub_before_raw M a b n z ks kt p H Hle) as HE.
  rewrite ER in HE; cbn [option_map] in HE.
  unfold sub_at_pair,sub_at,checked,bind_opt.
  unfold sub_at_raw_pair in HE; rewrite <- HE. now rewrite (lift_structural_native _ _ _ _ HU).
Qed.

Print Assumptions native_lift_before_shift.
Print Assumptions native_lift_sub_before_checked.

(** Scoped beta fusion via pointwise equality of composed assignments. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeTypingScope NativeComprehension NativeGradeScopedAssignment NativeAssignmentFusion.
Import Algebraic.

Lemma scoped_port_image a p : ScopedPort a p ->
 exists u:AssignmentImage a, image_as_tm a u=p.
Proof.
 intros HP; destruct a.
 - destruct HP as [m [n H]]. destruct (scoped_stage_atom_shape _ _ H) as [s [E _]]; exists s; symmetry; exact E.
 - exists p; reflexivity.
Qed.
Lemma add_depth_swap_le a b x :
 depth_le (add_depth a 1 (add_depth b 1 x)) (add_depth b 1 (add_depth a 1 x)).
Proof.
 intros [[]|[]]; destruct a,b; unfold add_depth; simpl; lia.
Qed.

Theorem cutoff_beta_scoped_from_images a b
  (p:AssignmentImage a) (q Q:AssignmentImage b) ds dt B :
 ScopedPort a (image_as_tm a p) -> ScopedPort b (image_as_tm b q) ->
 ScopedPort b (image_as_tm b Q) -> raw_wf B ->
 assignment_eq
   (assignment_compose (assignment_extend b assignment_identity q) (cutoff_assignment a p ds dt))
   (assignment_compose
     (cutoff_assignment a p (ds+bit(axis_eqb b Stage)) (dt+bit(axis_eqb b Term)))
     (assignment_extend b assignment_identity Q)) ->
 bind_opt (sub b (image_as_tm b q) 0 B) (sub_at a (image_as_tm a p) ds dt) =
 bind_opt
   (sub_at a (image_as_tm a p) (ds+bit(axis_eqb b Stage)) (dt+bit(axis_eqb b Term)) B)
   (sub b (image_as_tm b Q) 0).
Proof.
 intros HP HQ HR HB HE.
 destruct HP as [mp [np HP]], HQ as [mq [nq HQ]], HR as [mr [nr HR]], HB as [m [n HB]].
 set (z:=depth4 1 (mp+mq+mr+m+ds) 1 (np+nq+nr+n+dt)).
 assert (Hcut : (if axis_eqb a Stage then ds else dt)<=z (Local a))
   by (destruct a; unfold z,depth4; simpl; lia).
 assert (Himg : scoped a z (image_as_tm a (cutoff_image a p ds dt))=true).
 { rewrite cutoff_image_exact. unfold lift_image.
   destruct a; cbn [fst snd].
   - eapply (scoped_mono_native _ Stage (depth4 1 (mp+ds) 1 np)).
     + intros [[]|[]]; unfold z,depth4; simpl; lia.
     + exact (native_lift_stage_scope_direct _ _ _ _ _ _ _ _ HP).
   - eapply (scoped_mono_native _ Term (depth4 1 (mp+ds) 1 (np+dt))).
     + intros [[]|[]]; unfold z,depth4; simpl; lia.
     + exact (native_lift_stage_scope_direct _ _ _ _ _ _ _ _
            (native_lift_term_scope_direct _ _ _ _ _ _ _ _ HP)). }
 assert (HQ' : scoped b (add_depth a 1 z) (image_as_tm b q)=true).
 { eapply scoped_mono_native; [|exact HQ].
   intros [[]|[]]; destruct a; unfold z,add_depth,depth4; simpl; lia. }
 assert (HR' : scoped b z (image_as_tm b Q)=true).
 { eapply scoped_mono_native; [|exact HR].
   intros [[]|[]]; unfold z,depth4; simpl; lia. }
 assert (HBleft : scoped Term (add_depth b 1 (add_depth a 1 z)) B=true).
 { eapply scoped_mono_native; [|exact HB].
   intros [[]|[]]; destruct a,b; unfold z,add_depth,depth4; simpl; lia. }
 assert (HBright : scoped Term (add_depth a 1 (add_depth b 1 z)) B=true)
   by (eapply scoped_mono_native; [apply add_depth_swap_le|exact HBleft]).
 assert (Hcut' : (if axis_eqb a Stage then ds+bit(axis_eqb b Stage) else dt+bit(axis_eqb b Term))
    <= add_depth b 1 z (Local a)).
 { destruct a,b; unfold z,add_depth,depth4; simpl; lia. }
 assert (Himg' : scoped a (add_depth b 1 z)
    (image_as_tm a (cutoff_image a p (ds+bit(axis_eqb b Stage)) (dt+bit(axis_eqb b Term))))=true).
 { rewrite cutoff_image_one_more. exact (native_scope_lift _ _ _ _ _ _ Himg). }
 pose proof (grade_assignment_fusion _ _ _ _ _ Term B
      (grade_assignment_section (add_depth a 1 z) b q HQ')
      (grade_cutoff_assignment z a p ds dt Hcut Himg) HBleft) as L.
 pose proof (grade_assignment_fusion _ _ _ _ _ Term B
      (grade_cutoff_assignment (add_depth b 1 z) a p _ _ Hcut' Himg')
      (grade_assignment_section z b Q HR') HBright) as R.
 rewrite (assignment_apply_pointwise _ _ B HE) in L.
 rewrite <- R in L.
 unfold bind_opt in L |- *.
 rewrite assignment_extend_identity_sub, cutoff_assignment_exact in L.
 destruct (sub b (image_as_tm b q) 0 B) eqn:E1,
          (sub_at a (image_as_tm a p) (ds+bit(axis_eqb b Stage)) (dt+bit(axis_eqb b Term)) B) eqn:E2;
   try rewrite E1,E2 in L.
 all: try rewrite assignment_extend_identity_sub in L; try rewrite cutoff_assignment_exact in L; exact L.
Qed.

(** Exact local beta square for the genuine scoped ports of the parallel
    reduction rules. Both simultaneous cutoffs and both sort axes occur. *)
Theorem native_substitution_beta_square : SubstitutionBetaSquare.
Proof.
 intros a b p q B U T Q P ks kt HP HQ HB EU ET EQ EP.
 pose proof (port_sub_at_preserve a b p q ks kt Q HP HQ EQ) as HQv.
 destruct (scoped_port_image _ _ HP) as [pi Epi].
 destruct (scoped_port_image _ _ HQ) as [qi Eqi].
 destruct (scoped_port_image _ _ HQv) as [Qi EQi].
 subst p q Q.
 assert (HE : assignment_eq
   (assignment_compose (assignment_extend b assignment_identity qi) (cutoff_assignment a pi ks kt))
   (assignment_compose
     (cutoff_assignment a pi (ks+bit(axis_eqb b Stage)) (kt+bit(axis_eqb b Term)))
     (assignment_extend b assignment_identity Qi))).
 { apply cutoff_beta_composed_images.
   - exact (port_structural _ _ HP).
   - exact (port_structural _ _ HQv).
   - rewrite cutoff_assignment_exact; exact EQ. }
 pose proof (cutoff_beta_scoped_from_images a b pi qi Qi ks kt B HP HQ HQv HB HE) as H.
 unfold sub_at_pair,sub_under in ET,EP; cbn [fst snd] in ET,EP.
 rewrite EU in H; cbn [bind_opt] in H; rewrite ET in H.
 rewrite EP in H; cbn [bind_opt] in H; symmetry; exact H.
Qed.

Theorem native_parallel_sub a p q M N U V ds dt :
 ScopedPort a p -> Step p q -> Step M N ->
 sub_at a p ds dt M=Some U -> sub_at a q ds dt N=Some V -> Step U V.
Proof.
 intros HP Hpq HM EU EV.
 exact (native_parallel_sub_from_beta native_substitution_beta_square M N HM a p q (ds,dt) U V HP Hpq EU EV).
Qed.

Theorem native_single_sub_beta :
 forall a b p q M k,
 ScopedPort a p -> SingleDepthImage a p -> ScopedPort b q -> raw_wf M ->
 bind_opt (sub b q 0 M) (sub a p k) =
 bind_opt (sub a p k q)
   (fun Q=>bind_opt (sub a p (k+bit(axis_eqb a b)) M) (sub b Q 0)).
Proof. exact (native_single_sub_beta_from_square native_substitution_beta_square). Qed.

Print Assumptions native_substitution_beta_square.
Print Assumptions native_parallel_sub.
Print Assumptions native_single_sub_beta.

(** Compatibility interface for direct native substitution and Church-Rosser. *)
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
Import Algebraic.

Theorem native_parallel_sub_at_compat a p q M N U V ds dt :
  ScopedPort a p -> Step p q -> Step M N ->
  sub_at a p ds dt M=Some U -> sub_at a q ds dt N=Some V -> Step U V.
Proof. exact (native_parallel_sub a p q M N U V ds dt). Qed.
Theorem native_parallel_sub_compat a p q M N U V k :
  ScopedPort a p -> Step p q -> Step M N ->
  sub a p k M=Some U -> sub a q k N=Some V -> Step U V.
Proof.
  intros HP HPQ HM EU EV; destruct a;
    eapply native_parallel_sub_at_compat; eauto.
Qed.

Lemma native_scoped_substitution_step_compat : ScopedSubstitutionStep.
Proof.
  intros a p q b B u U x Hsmall Hp Hpq Hb Hstep Hu HU.
  eapply native_parallel_sub_compat; [|exact Hpq|exact Hstep|exact Hu|exact HU].
  exists (x (Local Stage)), (x (Local Term)).
  eapply scoped_mono_native; [|exact Hp].
  intros [[]|[]]; cbn [depth4]; auto using Hsmall.
Qed.

Theorem native_structural_confluence t u v :
  Steps t u -> Steps t v -> structuralb t=true ->
  exists w, Steps u w /\ Steps v w /\ structuralb w=true.
Proof. exact (native_structural_confluence_from_substitution native_scoped_substitution_step_compat t u v). Qed.

Theorem native_raw_confluence t u v :
  raw_wf t -> Steps t u -> Steps t v -> exists w, Steps u w /\ Steps v w.
Proof. exact (native_raw_confluence_from_substitution native_scoped_substitution_step_compat t u v). Qed.

Print Assumptions native_structural_confluence.
Print Assumptions native_raw_confluence.
