(** * Head canonical forms for the independent algebraic kernel.
    Head normality is a syntactic condition (no pending head beta redex
    or erasable seal), not an assumption of normalization. *)
From Stdlib Require Import List Arith Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Inductive HeadNormal : tm -> Prop :=
| hn_leaf h : HeadNormal (Node [] h)
| hn_positive b r xs M :
    HeadNormal (mkCell (Positive b r) xs |>> M)
| hn_negative a P M :
    HeadNormal M -> peel a M = None ->
    HeadNormal (cell_apply a P |>> M).

Lemma prepend_inj c d M N :
  c |>> M = d |>> N -> c = d /\ M = N.
Proof. destruct M,N; simpl; intro H; inversion H; auto. Qed.

Lemma headnormal_negative_inv a P M :
  HeadNormal (cell_apply a P |>> M) -> HeadNormal M /\ peel a M = None.
Proof.
  intro H; inversion H; subst.
  - destruct M; discriminate.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E _]; discriminate E end.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E F]; inversion E; subst; auto end.
Qed.

Lemma headnormal_seal_absurd mode M : ~ HeadNormal (cell_seal mode |>> M).
Proof.
  intro H; inversion H; subst.
  - destruct M; discriminate.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E _]; discriminate E end.
  - match goal with H_eq : _ |>> _ = _ |>> _ |- _ => apply prepend_inj in H_eq as [E _]; discriminate E end.
Qed.

Lemma peel_domain_lambda d M :
  peel (domain_axis d) (domain_cell Lambda d |>> M) = Some M.
Proof. rewrite peel_prepend; destruct d; reflexivity. Qed.

Section HeadForms.
  Variable UniverseLike : tm -> Prop.
  Variable PiLike : Axis -> tm -> Prop.
  Hypothesis univ_like : forall s, UniverseLike (univ s).
  Hypothesis pi_like : forall d B, PiLike (domain_axis d) (domain_cell Pi d |>> B).
  Hypothesis cumul_univ : forall C A B, Cumul C A B -> UniverseLike A -> UniverseLike B.
  Hypothesis cumul_pi : forall C a A B, Cumul C A B -> PiLike a A -> PiLike a B.
  Hypothesis distinct : forall d B, UniverseLike (domain_cell Pi d |>> B) -> False.
  Hypothesis pi_axis_unique : forall a d B, PiLike a (domain_cell Pi d |>> B) -> a = domain_axis d.

  Definition CanonicalHead (M T : tm) : Prop :=
    (exists s, M = univ s /\ UniverseLike T) \/
    (exists d B, M = domain_cell Pi d |>> B /\ UniverseLike T) \/
    (exists d B, M = domain_cell Lambda d |>> B /\ PiLike (domain_axis d) T).

  Theorem closed_head_forms_aux C M T :
    HasType C M T -> (forall s t, C = emp_ctx s t -> HeadNormal M -> CanonicalHead M T).
  Proof.
    intro H. induction H using hastype_ind with
      (P := fun _ _ => True) (P0 := fun _ _ _ _ => True);
      try exact I; intros sf tf EC Hn.
    - subst C. destruct hd as [[|] st|[x|i]]; simpl in h; try contradiction; try discriminate.
      + destruct h as [u [_ ->]]. left. exists st; split; auto.
      + destruct h as [_ Hbad]; discriminate.
    - right; right. exists d,M; split; auto.
    - right; left. exists d,B; split; auto.
    - exfalso. apply headnormal_negative_inv in Hn as [HM Hpeel].
      specialize (IHHasType sf tf EC HM).
      destruct IHHasType as [[u [E HU]]|[[dom [V [E HU]]]|[dom [V [E HP]]]]].
      + eapply distinct; exact HU.
      + eapply distinct; exact HU.
      + assert (Ax : domain_axis dom = domain_axis d).
        { eapply pi_axis_unique; exact HP. }
        subst M. rewrite <- Ax, peel_domain_lambda in Hpeel; discriminate.
    - exfalso. eapply headnormal_seal_absurd; exact Hn.
    - specialize (IHHasType1 sf tf EC Hn).
      destruct IHHasType1 as [[u [E HU]]|[[d [V [E HU]]]|[d [V [E HP]]]]].
      + left. exists u; split; auto; eapply cumul_univ; eauto.
      + right; left. exists d,V; split; auto; eapply cumul_univ; eauto.
      + right; right. exists d,V; split; auto; eapply cumul_pi; eauto.
  Qed.
End HeadForms.

Definition RawConfluence := forall t u v, raw_wf t -> Steps t u -> Steps t v ->
  exists w, Steps u w /\ Steps v w.
Definition NativeCanonicalHead := CanonicalHead reduces_universe (fun a T => reduces_pi T a).

Lemma syntactic_pi_not_universe d B : ~ reduces_universe (domain_cell Pi d |>> B).
Proof.
  intros [s H]. pose proof (steps_pi_axis _ _ _ H (pi_axis_domain d B)); discriminate.
Qed.
Lemma syntactic_pi_axis a d B : reduces_pi (domain_cell Pi d |>> B) a -> a = domain_axis d.
Proof.
  intros [N [H E]]. pose proof (steps_pi_axis _ _ _ H (pi_axis_domain d B)); congruence.
Qed.
Lemma syntactic_universe_not_pi a s : ~ reduces_pi (univ s) a.
Proof. intros [N [H E]]; apply steps_universe in H; subst; discriminate. Qed.

Theorem closed_head_forms (conf : RawConfluence) sf tf M T :
  HasType (emp_ctx sf tf) M T -> HeadNormal M -> NativeCanonicalHead M T.
Proof.
  intros HT HN.
  eapply (closed_head_forms_aux reduces_universe (fun a T => reduces_pi T a));
    eauto using syntactic_universe_reduces_universe, syntactic_pi_reduces_pi,
    syntactic_pi_not_universe, syntactic_pi_axis.
  - intros C A B; apply (cumul_preserves_reduces_universe conf).
  - intros C a A B; apply (cumul_preserves_reduces_pi conf).
  - exact syntactic_pi_not_universe.
Qed.

Theorem closed_head_universe (conf : RawConfluence) sf tf M s :
  HasType (emp_ctx sf tf) M (univ s) -> HeadNormal M ->
  (exists r, M = univ r) \/ (exists d B, M = domain_cell Pi d |>> B).
Proof.
  intros HT HN.
  destruct (closed_head_forms conf sf tf M (univ s) HT HN)
    as [[r [E _]]|[[d [B [E _]]]|[d [B [_ HP]]]]]; eauto.
  exfalso. exact (syntactic_universe_not_pi _ _ HP).
Qed.

Theorem closed_head_function (conf : RawConfluence) sf tf M d B :
  HasType (emp_ctx sf tf) M (domain_cell Pi d |>> B) -> HeadNormal M ->
  exists e N, M = domain_cell Lambda e |>> N /\ domain_axis e = domain_axis d.
Proof.
  intros HT HN.
  destruct (closed_head_forms conf sf tf M (domain_cell Pi d |>> B) HT HN)
    as [[r [_ HU]]|[[e [N [_ HU]]]|[e [N [E HP]]]]].
  - exfalso. exact (syntactic_pi_not_universe _ _ HU).
  - exfalso. exact (syntactic_pi_not_universe _ _ HU).
  - exists e,N; split; auto. now apply syntactic_pi_axis in HP.
Qed.

(** * Executable head reduction: partial substitution succeeds at
    compatible sorts, and scoped syntax either has head normal form or
    admits a head reduction. *)
From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma lift_structural_native t : forall a k c, structuralb t = true -> structuralb (lift a k c t) = true.
Proof.
 induction t as [hd|c m Hargs IHm] using tape_ind; intros a k z H.
 - reflexivity.
 - rewrite structuralb_prepend in H; rewrite lift_prepend_native, structuralb_prepend.
   apply andb_true_iff in H as [H Hm]; apply andb_true_iff in H as [Ha Hxs].
   cbn [shape args with_args]. rewrite length_map, Ha; simpl. apply andb_true_iff; split.
   + apply forallb_forall; intros v Hv. apply in_map_iff in Hv as [u [<- Hu]].
     eapply Forall_forall in Hargs; [|exact Hu]. apply Hargs. eapply forallb_forall; eauto.
   + change (structuralb (if keep (shape_action (shape c)) (Local a) then lift a k (z + increment (shape_action (shape c)) (Local a)) m else m) = true). destruct (keep (shape_action (shape c)) (Local a)); [apply IHm; exact Hm|exact Hm].
Qed.
Lemma map_opt_total_structural (f : tm -> option tm) xs :
 Forall (fun t => structuralb t = true -> exists u, f t = Some u /\ structuralb u = true) xs -> forallb structuralb xs = true ->
 exists ys, map_opt f xs = Some ys /\ length ys = length xs /\ forallb structuralb ys = true.
Proof.
 intros H; induction H; intros E.
 - exists []; repeat split; reflexivity.
 - simpl in E. apply andb_true_iff in E as [Ex Erest]. destruct (H Ex) as [u [Hu Hwu]].
   destruct (IHForall Erest) as [us [Hus [Hl Hws]]]. exists (u::us); simpl; rewrite Hu,Hus; simpl; rewrite Hl,Hwu,Hws; auto.
Qed.
Lemma edit_total_structural {S : Type} (advance : Shape -> S -> option S) (leaf : S -> Coord -> option tm) :
 (forall st hd, exists u, leaf st hd = Some u /\ structuralb u = true) ->
 forall t st, structuralb t = true -> exists u, edit advance leaf st t = Some u /\ structuralb u = true.
Proof.
 intros HL t; induction t as [hd|c m Hargs IHm] using tape_ind; intros st H.
 - simpl; apply HL.
 - rewrite structuralb_prepend in H; apply andb_true_iff in H as [H Hm]; apply andb_true_iff in H as [Ha Hxs].
   assert (Hargs' : Forall (fun t => structuralb t = true -> exists u, edit advance leaf st t = Some u /\ structuralb u = true) (args c)).
   { apply Forall_forall; intros t Ht. eapply Forall_forall in Hargs; eauto. }
   destruct (map_opt_total_structural _ _ Hargs' Hxs) as [xs [Ex [El Ews]]].
   rewrite edit_prepend, Ex. cbn [bind_opt]. destruct (advance (shape c) st) as [st'|] eqn:E.
   + destruct (IHm st' Hm) as [m' [Em Hwm]]. exists (with_args xs c |>> m'). rewrite Em. split; [reflexivity|].
     rewrite structuralb_prepend. cbn [shape args with_args]. now rewrite El,Ha,Ews,Hwm.
   + exists (with_args xs c |>> m). split; [reflexivity|]. rewrite structuralb_prepend. cbn [shape args with_args]. now rewrite El,Ha,Ews,Hm.
Qed.
Lemma sub_leaf_term_total p : structuralb p = true -> forall k hd, exists u, sub_leaf Term p k hd = Some u /\ structuralb u = true.
Proof.
 intros Hp k hd. unfold sub_leaf,local_index. destruct hd as [u s|[x|i]]; try (eexists; split; reflexivity).
 destruct (i <? selected_depth Term k)%nat; [eexists; split; reflexivity|].
 destruct (i =? selected_depth Term k)%nat; [|eexists; split; reflexivity].
 assert (E : structuralb (lift_image Term p k) = true). { unfold lift_image. apply lift_structural_native, lift_structural_native, Hp. }
 destruct (lift_image Term p k) as [cs h] eqn:Eh. exists (Node cs h); split; auto.
Qed.
Lemma sub_leaf_stage_total s k hd : exists u, sub_leaf Stage (stage s) k hd = Some u /\ structuralb u = true.
Proof.
 unfold sub_leaf,local_index. destruct hd as [u [[n|[x|i]] off]|v]; try (eexists; split; reflexivity).
 destruct (i <? selected_depth Stage k)%nat; [eexists; split; reflexivity|].
 destruct (i =? selected_depth Stage k)%nat; [|eexists; split; reflexivity]. destruct u; eexists; split; reflexivity.
Qed.
Lemma sub_structural_total a p t : (match a with Stage => exists s, p = stage s | Term => structuralb p = true end) -> structuralb t = true -> exists u, sub a p 0 t = Some u /\ structuralb u = true.
Proof.
 intros HP HT. unfold sub, sub_at, sub_at_raw.
 assert (Hleaf : forall st hd, exists u, sub_leaf a p st hd = Some u /\ structuralb u = true).
 { destruct a; [destruct HP as [s ->]; apply sub_leaf_stage_total|apply sub_leaf_term_total; exact HP]. }
 destruct (edit_total_structural (advance_sub a) (sub_leaf a p) Hleaf t (0,0) HT) as [u [Eu Hu]].
 exists u; unfold checked; replace (if axis_eqb a Stage then 0 else 0, if axis_eqb a Term then 0 else 0) with (0,0) by (destruct a; reflexivity); rewrite Eu; cbn [bind_opt]; rewrite Hu; auto.
Qed.
Lemma sub_scoped_raw_total a p t : (exists x, scoped a x p = true) -> raw_wf t -> exists u, sub a p 0 t = Some u /\ structuralb u = true.
Proof.
 intros [x H] [m [n Ht]]; apply sub_structural_total.
 - destruct a.
   + destruct p as [cs hd]; destruct cs; [|discriminate]. destruct hd as [[] s|v]; try discriminate. exists s; reflexivity.
   + eapply scoped_structural; eauto.
 - eapply scoped_structural; eauto.
Qed.

Lemma scoped_cell_side_native x c m : free_small x -> scoped Term x (c |>> m) = true -> arity_ok (shape c) (length (args c)) = true /\ side_ok (shape c) (args c) m.
Proof.
 intros Hfree H. rewrite scoped_prepend in H. apply andb_true_iff in H as [H Hm]. apply andb_true_iff in H as [Ha Hxs].
 destruct c as [sh xs]; cbn in *. split; [exact Ha|]. split.
 - eapply scoped_to_raw; [apply free_small_action; exact Hfree|exact Hm].
 - split.
   + apply Forall_forall. intros u Hu. exists (x (Local Stage)), (x (Local Term)).
     eapply scoped_mono_native; [|eapply forallb_forall; eauto]. intros [[]|[]]; cbn [depth4]; auto using Hfree.
   + intros Hseal. destruct sh as [mode|b r|b]; try discriminate. exists (x (Local Stage)).
     eapply scoped_mono_native; [|exact Hm]. intros [[]|[]]; unfold run_action,shape_action,depth4; simpl in *.
     all: specialize (Hfree Stage) as HS; specialize (Hfree Term) as HT; destruct mode as [[s t]|]; try destruct s,t; simpl; lia.
Qed.
Lemma scoped_application_native a p m x : scoped Term x (cell_apply a p |>> m) = true -> scoped a x p = true /\ scoped Term x m = true.
Proof.
 rewrite scoped_prepend; intros H. apply andb_true_iff in H as [H Hm]. apply andb_true_iff in H as [_ Hp].
 assert (Ep : scoped a x p && true = true) by (destruct a; exact Hp). clear Hp. rename Ep into Hp.
 rewrite andb_true_r in Hp. split; [exact Hp|]. eapply scoped_mono_native; [|exact Hm].
 intros b; change (run_action (shape_action (Negative a)) x b <= x b). rewrite negative_scope_identity. lia.
Qed.
Lemma peel_structural_native a m : forall b, structuralb m = true -> peel a m = Some b -> structuralb b = true.
Proof.
 induction m as [hd|c m Hargs IHm] using tape_ind; intros b HT Hp; [discriminate|].
 rewrite structuralb_prepend in HT. apply andb_true_iff in HT as [_ Hm]. rewrite peel_prepend in Hp.
 destruct (shape c) as [mode|bin r|ax]; try discriminate.
 - eapply IHm; eauto.
 - destruct r; try discriminate. destruct (axis_eqb a (binder_axis bin)); try discriminate. inversion Hp; subst; exact Hm.
Qed.
Inductive HeadStep : tm -> tm -> Prop :=
| hs_seal mode m : HeadStep (cell_seal mode |>> m) m
| hs_beta a p m b u : peel a m = Some b -> sub a p 0 b = Some u -> HeadStep (cell_apply a p |>> m) u
| hs_app a p m n : HeadStep m n -> HeadStep (cell_apply a p |>> m) (cell_apply a p |>> n).
Lemma headstep_sound t u : HeadStep t u -> forall x, free_small x -> scoped Term x t = true -> Step t u.
Proof.
 induction 1 as [mode m|a p m b u Hp Hsub|a p m n Hstep IH]; intros x Hsmall Hsc.
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hsc) as [Ha Hs].
   rewrite scoped_prepend in Hsc. apply andb_true_iff in Hsc as [_ Hm].
   eapply (step_cell (Seal mode) [] [] m m m); [exact Ha|exact Hs|constructor| |].
   + eapply scoped_reflexive_native; [apply free_small_action; exact Hsmall|exact Hm].
   + right; left; split; reflexivity.
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hsc) as [Ha Hs].
   apply scoped_application_native in Hsc as [Hps Hms].
   eapply (step_cell (Negative a) [p] [p] m m u); [exact Ha|exact Hs| | |].
   + constructor; [eapply scoped_reflexive_native; eauto|constructor].
   + eapply scoped_reflexive_native; eauto.
   + right; right. exists a,p,p,b. repeat split; auto. rewrite Hp; discriminate.
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hsc) as [Ha Hs].
   apply scoped_application_native in Hsc as [Hps Hms].
   eapply (step_cell (Negative a) [p] [p] m n (cell_apply a p |>> n)); [exact Ha|exact Hs| | |].
   + constructor; [eapply scoped_reflexive_native; eauto|constructor].
   + eapply IH; eauto.
   + left; reflexivity.
Qed.
Theorem scoped_head_progress t : forall x, free_small x -> scoped Term x t = true -> HeadNormal t \/ exists u, HeadStep t u.
Proof.
 induction t as [hd|c m Hargs IHm] using tape_ind; intros x Hsmall Hscope.
 - left; constructor.
 - destruct c as [sh xs]. destruct sh as [mode|b r|a].
   + assert (E : length xs = 0).
     { rewrite scoped_prepend in Hscope. apply andb_true_iff in Hscope as [H _]. apply andb_true_iff in H as [H _]. apply Nat.eqb_eq; exact H. }
     destruct xs; [|discriminate]. right; exists m; apply hs_seal.
   + left; constructor.
   + assert (E : length xs = 1).
     { rewrite scoped_prepend in Hscope. apply andb_true_iff in Hscope as [H _]. apply andb_true_iff in H as [H _]. apply Nat.eqb_eq; exact H. }
     destruct xs as [|p xs]; [discriminate|]. destruct xs as [|q xs]; [|discriminate].
     change (scoped Term x (cell_apply a p |>> m) = true) in Hscope. apply scoped_application_native in Hscope as [Hp Hm].
     destruct (peel a m) as [b|] eqn:Hpeel.
     * right. assert (HB : structuralb b = true).
       { eapply peel_structural_native; [eapply scoped_structural; eauto|exact Hpeel]. }
       assert (Harg : match a with Stage => exists s, p = stage s | Term => structuralb p = true end).
       { destruct a.
         - destruct p as [cs hd]; destruct cs; [|discriminate]. destruct hd as [[] s|v]; try discriminate. exists s; reflexivity.
         - eapply scoped_structural; eauto. }
       destruct (sub_structural_total a p b Harg HB) as [u [Hu _]]. exists u. eapply hs_beta; eauto.
     * destruct (IHm x Hsmall Hm) as [HN|[u HS]].
       -- left; apply hn_negative; auto.
       -- right; exists (cell_apply a p |>> u); apply hs_app; exact HS.
Qed.
Corollary raw_head_progress t : raw_wf t -> HeadNormal t \/ exists u, HeadStep t u.
Proof. intros [m [n H]]. apply (scoped_head_progress t (depth4 1 m 1 n)); [intros []; apply Nat.le_refl|exact H]. Qed.
Corollary raw_headstep_sound t u : raw_wf t -> HeadStep t u -> Step t u.
Proof. intros [m [n H]] E. apply (headstep_sound _ _ E (depth4 1 m 1 n)); [intros []; apply Nat.le_refl|exact H]. Qed.

Lemma headstep_not_headnormal t u : HeadStep t u -> ~ HeadNormal t.
Proof.
 induction 1 as [mode m|a p m b u Hb Hu|a p m n Hstep IH].
 - apply headnormal_seal_absurd.
 - intros HN. apply headnormal_negative_inv in HN as [_ E]. congruence.
 - intros HN. apply headnormal_negative_inv in HN as [E _]. contradiction.
Qed.
Corollary raw_headnormal_iff t : raw_wf t -> (HeadNormal t <-> forall u, ~ HeadStep t u).
Proof.
 intros H; split.
 - intros HN u HS. exact (headstep_not_headnormal _ _ HS HN).
 - intros Hnone. destruct (raw_head_progress t H) as [HN|[u HS]]; [exact HN|exfalso; exact (Hnone u HS)].
Qed.

(** A deterministic head strategy. It prioritizes beta over a seal-removal
    step when [peel] already exposes a lambda. *)
Fixpoint head_reduce_cells (cs : list (Cell tm)) (hd : Coord) : option tm :=
  match cs with
  | [] => None
  | c :: rest =>
      let m := Node rest hd in
      match shape c, args c with
      | Seal _, [] => Some m
      | Negative a, [p] =>
          match peel a m with
          | Some b => sub a p 0 b
          | None => option_map (prepend c) (head_reduce_cells rest hd)
          end
      | _, _ => None
      end
  end.
Definition head_reduce t :=
  match t with Node cs hd => head_reduce_cells cs hd end.
Lemma head_reduce_prepend c m :
  head_reduce (c |>> m) =
    match shape c, args c with
    | Seal _, [] => Some m
    | Negative a, [p] =>
        match peel a m with
        | Some b => sub a p 0 b
        | None => option_map (prepend c) (head_reduce m)
        end
    | _, _ => None
    end.
Proof. destruct m; reflexivity. Qed.

Theorem head_reduce_sound t : forall u, head_reduce t = Some u -> HeadStep t u.
Proof.
  induction t as [hd|[sh xs] m Hargs IH] using tape_ind; intros u H.
  - discriminate.
  - rewrite head_reduce_prepend in H; cbn [shape args] in H.
    destruct sh as [mode|b r|a].
    + destruct xs; [inversion H; subst; constructor|discriminate].
    + destruct r,xs; discriminate.
    + destruct xs as [|p [|q xs]]; try discriminate.
      destruct (peel a m) as [body|] eqn:E.
      * eapply hs_beta; eauto.
      * destruct (head_reduce m) as [m'|] eqn:F; cbn in H; try discriminate.
        inversion H; subst. apply hs_app, IH; reflexivity.
Qed.

Theorem head_reduce_done t : forall x,
    scoped Term x t = true -> head_reduce t = None -> HeadNormal t.
Proof.
  induction t as [hd|[sh xs] m Hargs IH] using tape_ind; intros x H Hred.
  - constructor.
  - rewrite head_reduce_prepend in Hred; cbn [shape args] in Hred.
    destruct sh as [mode|b r|a].
    + rewrite scoped_prepend in H. apply andb_true_iff in H as [H _].
      apply andb_true_iff in H as [H _]. apply Nat.eqb_eq in H.
      destruct xs; discriminate.
    + constructor.
    + assert (E : length xs = 1).
      { rewrite scoped_prepend in H; apply andb_true_iff in H as [H _].
        apply andb_true_iff in H as [H _]; apply Nat.eqb_eq; exact H. }
      destruct xs as [|p [|q xs]]; try discriminate.
      change (scoped Term x (cell_apply a p |>> m) = true) in H.
      apply scoped_application_native in H as [Hp Hm].
      destruct (peel a m) as [body|] eqn:Hpeel.
      * exfalso.
        assert (HB : structuralb body = true).
        { eapply peel_structural_native; [eapply scoped_structural; eauto|exact Hpeel]. }
        assert (Harg : match a with Stage => exists s, p = stage s | Term => structuralb p = true end).
        { destruct a.
          - destruct p as [cs hd]; destruct cs; [|discriminate].
            destruct hd as [[] s|v]; try discriminate. exists s; reflexivity.
          - eapply scoped_structural; eauto. }
        destruct (sub_structural_total a p body Harg HB) as [u [Hu _]]; congruence.
      * destruct (head_reduce m) eqn:Hr; [discriminate|].
        apply hn_negative; auto. eapply IH; eauto.
Qed.

Corollary raw_head_reduce_done t : raw_wf t -> head_reduce t = None -> HeadNormal t.
Proof. intros [m [n H]] E. eapply head_reduce_done; eauto. Qed.

Theorem head_reduce_none_iff t : raw_wf t -> (head_reduce t = None <-> HeadNormal t).
Proof.
  intro H; split; [apply raw_head_reduce_done; exact H|].
  intro HN; destruct (head_reduce t) as [u|] eqn:E; [|reflexivity].
  exfalso. eapply headstep_not_headnormal; [apply head_reduce_sound; exact E|exact HN].
Qed.

Fixpoint head_eval (fuel : nat) (t : tm) : option tm :=
  match head_reduce t with
  | None => Some t
  | Some u =>
      match fuel with 0 => None | S k => head_eval k u end
  end.

(** Only scope preservation is needed for the soundness of the evaluator.
    The proof does not claim that an arbitrary fuel budget is sufficient. *)
Theorem head_eval_sound
  (pres : forall t u, Step t u -> raw_wf t -> raw_wf u) fuel t u :
  raw_wf t -> head_eval fuel t = Some u -> Steps t u /\ raw_wf u /\ HeadNormal u.
Proof.
  revert t u; induction fuel; intros t u Hwf Hrun; simpl in Hrun;
    destruct (head_reduce t) as [v|] eqn:E.
  - discriminate.
  - inversion Hrun; subst. repeat split; auto using steps_refl, raw_head_reduce_done.
  - assert (Hstep : Step t v) by (eapply raw_headstep_sound; [exact Hwf|now apply head_reduce_sound]).
    destruct (IHfuel _ _ (pres _ _ Hstep Hwf) Hrun) as [Hsteps [Hraw HN]].
    repeat split; auto; eapply steps_next; eauto.
  - inversion Hrun; subst. repeat split; auto using steps_refl, raw_head_reduce_done.
Qed.

(** Accessibility of the contraction strategy, NOT of the reflexive Step. *)
Definition HeadNext (u t : tm) : Prop := head_reduce t = Some u.

Theorem head_accessible_iff_evaluates t :
  Acc HeadNext t <-> exists fuel u, head_eval fuel t = Some u.
Proof.
  split.
  - intros H; induction H as [t H IH].
    destruct (head_reduce t) as [u|] eqn:E.
    + destruct (IH u E) as [k [v Hv]].
      exists (S k),v; simpl; now rewrite E.
    + exists 0,t; simpl; now rewrite E.
  - intros [fuel [u H]]; revert t u H.
    induction fuel; intros t u H; simpl in H;
      destruct (head_reduce t) as [v|] eqn:E.
    + discriminate.
    + constructor. intros y Hy; unfold HeadNext in Hy; congruence.
    + constructor. intros y Hy; unfold HeadNext in Hy; rewrite E in Hy; inversion Hy; subst.
      eapply IHfuel; exact H.
    + constructor. intros y Hy; unfold HeadNext in Hy; congruence.
Qed.
