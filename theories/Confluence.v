(** * Confluence.v: Parallel Reduction Scope Preservation & Church-Rosser Confluence
      Verifies Acceptance Criterion 3 (Part 2) of Issue #1 without axioms:
      - Custom nested mutual induction [pstep_ind_full] for [pstep]
      - Scope preservation [pstep_H_scoped] / [msteps_H_scoped] and [pstep_refl]
      - Compatibility with lifting [pstep_lift] and substitution [pstep_sub_4]/[pstep_sub_2]
      - Tait-Martin-Lof Triangle Theorem [pstep_compl : pstep t u -> pstep u (compl t)]
      - Diamond property, Strip lemma, Church-Rosser [msteps_confluence], [conv_trans]
      - Universe injectivity ([~ Conv U_0 U_1]), Pi-Universe disjointness, and Pi-injectivity *)

From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Export ScopeSub.
Import ListNotations.

(** ** 1. Mutual Induction Principle for [pstep] and Basic Helpers *)

(** The primitive induction follows the two constructors. Nested list
    hypotheses are traversed directly, as for the original parallel judgment. *)
Section PstepNodeInd.
  Variable P : tm -> tm -> Prop.
  Hypothesis Hhead : forall hd, H_coord hd = 0 -> P (Node [] hd) (Node [] hd).
  Hypothesis Hnode : forall c c' m m' out,
    H_cell c = 0 -> cell_subsort_ok c m -> same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') ->
    Forall2 P (c_args c) (c_args c') ->
    pstep m m' -> P m m' ->
    CellResult c c' m m' out -> P (c |> m) out.

  Fixpoint pstep_ind_nodes (t u : tm) (H : pstep t u) {struct H} : P t u :=
    let fix go_list (xs ys : list tm) (Hlist : Forall2 pstep xs ys) {struct Hlist}
        : Forall2 P xs ys :=
      match Hlist with
      | @Forall2_nil _ _ _ => @Forall2_nil tm tm P
      | @Forall2_cons _ _ _ x y xs' ys' Hxy Hrest =>
          @Forall2_cons tm tm P x y xs' ys'
            (pstep_ind_nodes x y Hxy) (go_list xs' ys' Hrest)
      end
    in
    match H with
    | ps_head hd Hc => Hhead hd Hc
    | ps_node c c' m m' out Hc Hsub Hhdr Hargs Hm Ho =>
        Hnode c c' m m' out Hc Hsub Hhdr Hargs
              (go_list (c_args c) (c_args c') Hargs)
              Hm (pstep_ind_nodes m m' Hm) Ho
    end.
End PstepNodeInd.

Section PstepInd.
  Variable P : tm -> tm -> Prop.
  Hypothesis Hhead : forall hd, H_coord hd = 0 -> P (Node [] hd) (Node [] hd).
  Hypothesis Hcell : forall c c' m m',
    H_cell c = 0 ->
    cell_subsort_ok c m ->
    same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') ->
    Forall2 P (c_args c) (c_args c') ->
    pstep m m' -> P m m' ->
    P (c |> m) (c' |> m').
  Hypothesis Hseal : forall c m m',
    H_cell c = 0 ->
    is_seal_b c = true ->
    cell_subsort_ok c m ->
    pstep m m' -> P m m' ->
    P (c |> m) m'.
  Hypothesis Hbeta : forall c p p' m m' b',
    H_cell c = 0 ->
    is_neg_b c = true ->
    cell_subsort_ok c m ->
    c_args c = [p] ->
    pstep p p' -> P p p' ->
    pstep m m' -> P m m' ->
    peel_pos (neg_axis c) m <> None ->
    peel_pos (neg_axis c) m' = Some b' ->
    P (c |> m) (sub (neg_axis c) p' 0 b').

  (** The former four-branch induction principle is admissible. Keeping it
      avoids making the confluence proof depend on how results are represented. *)
  Lemma pstep_ind_full : forall t u, pstep t u -> P t u.
  Proof.
    apply pstep_ind_nodes; [exact Hhead |].
    intros c c' m m' out Hc Hsub Hhdr Ha IHa Hm IHm Ho.
    destruct Ho as [-> | [[Hs ->] | [Hneg [p [p' [b' [E [E' [Hp1 [Hp2 ->]]]]]]]]]].
    - eauto.
    - eauto.
    - rewrite E, E' in Ha, IHa.
      inversion Ha; subst. inversion IHa; subst.
      eapply Hbeta; eauto.
  Qed.
End PstepInd.

Lemma Forall2_length_eq {A B} {R : A -> B -> Prop} {xs ys} :
  Forall2 R xs ys -> length xs = length ys.
Proof. induction 1; simpl; lia. Qed.

Lemma Forall2_sing_inv {A B} {R : A -> B -> Prop} (x : A) (ys : list B) :
  Forall2 R [x] ys -> exists y, ys = [y] /\ R x y.
Proof.
  intros H; inversion H; subst.
  match goal with H0 : Forall2 R [] _ |- _ => inversion H0; subst end.
  eexists; split; [reflexivity | assumption].
Qed.

Lemma prepend_cell_inj c1 e1 c2 e2 :
  (c1 |> e1) = (c2 |> e2) -> c1 = c2 /\ e1 = e2.
Proof.
  destruct e1 as [cs1 hd1], e2 as [cs2 hd2]; simpl; intros H.
  injection H as -> -> ->; split; reflexivity.
Qed.

Lemma same_header_refl {T} (c : Cell T) : same_header c c.
Proof. unfold same_header; repeat split; reflexivity. Qed.

Lemma same_header_sym {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> same_header c2 c1.
Proof. unfold same_header; intuition symmetry; assumption. Qed.

Lemma same_header_trans {T1 T2 T3} (c1 : Cell T1) (c2 : Cell T2) (c3 : Cell T3) :
  same_header c1 c2 -> same_header c2 c3 -> same_header c1 c3.
Proof. unfold same_header; intuition congruence. Qed.

Lemma same_header_with_args {T} (args : list T) (c : Cell T) :
  same_header c (with_args args c).
Proof. unfold same_header, with_args; simpl; repeat split; reflexivity. Qed.

Lemma same_header_is_seal {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> is_seal_b c1 = is_seal_b c2.
Proof. intros [? [? [? [? [? [? [? ?]]]]]]]; unfold is_seal_b; congruence. Qed.

Lemma same_header_is_neg {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> is_neg_b c1 = is_neg_b c2.
Proof. intros [? [? [? [? [? [? [? ?]]]]]]]; unfold is_neg_b; congruence. Qed.

Lemma same_header_neg_axis {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> neg_axis c1 = neg_axis c2.
Proof. intros [_ [_ [_ [_ [_ [Eds _]]]]]]; unfold neg_axis; now rewrite Eds. Qed.

Lemma same_header_mask ax {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> cell_mask ax c1 = cell_mask ax c2.
Proof. intros [? [? [? [? [? [? [? ?]]]]]]]; unfold cell_mask; congruence. Qed.

Lemma same_header_delta ax {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> cell_delta ax c1 = cell_delta ax c2.
Proof. intros [_ [_ [_ [_ [_ [Eds [Edt _]]]]]]]; unfold cell_delta, cell_disp; now rewrite Eds, Edt. Qed.

Lemma same_header_disp ax {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 -> cell_disp ax c1 = cell_disp ax c2.
Proof. intros [_ [_ [_ [_ [_ [Eds [Edt _]]]]]]]; unfold cell_disp; now rewrite Eds, Edt. Qed.

(** ** 2. Scope Preservation, Well-Formedness, and Reflexivity of [pstep] *)

Lemma peel_pos_H_scoped ax m b :
  peel_pos ax m = Some b ->
  forall l1 m0 l3 n0,
    H_scoped 0 l1 m0 l3 n0 m = 0 ->
    (ax = 2 -> H_scoped 0 l1 (S m0) l3 n0 b = 0) /\
    (ax = 4 -> H_scoped 0 l1 m0 l3 (S n0) b = 0).
Proof.
  destruct m as [cs hd]; unfold peel_pos; revert b.
  induction cs as [|c rest IH]; intros b Hpeel l1 m0 l3 n0 Hm.
  - simpl in Hpeel; discriminate.
  - change (Node (c :: rest) hd) with (c |> Node rest hd) in Hm.
    rewrite H_scoped_prepend in Hm.
    assert (Hc : H_cell c = 0) by lia.
    assert (Hrest : H_scoped 0 (c_k1 c * l1) (c_k2 c * m0 + Z.to_nat (c_ds c))
                               (c_k3 c * l3) (c_k4 c * n0 + Z.to_nat (c_dt c))
                               (Node rest hd) = 0) by lia.
    cbn [peel_pos_cells] in Hpeel.
    destruct (is_seal_b c) eqn:Es.
    + destruct (H_cell_seal_inv c Hc Es) as [_ [_ [Eds [Edt _]]]].
      destruct (H_cell_birkhoff c Hc) as [B1 [B2 [B3 [B4 _]]]].
      rewrite Eds, Edt in Hrest; simpl in Hrest.
      assert (Hrest' : H_scoped 0 l1 m0 l3 n0 (Node rest hd) = 0).
      { eapply H_scoped_mono; [| | | | exact Hrest];
          destruct B1 as [E1 | E1], B2 as [E2 | E2], B3 as [E3 | E3], B4 as [E4 | E4];
          rewrite ?E1, ?E2, ?E3, ?E4; simpl; lia. }
      exact (IH b Hpeel l1 m0 l3 n0 Hrest').
    + destruct (andb (Nat.eqb (c_role c) 1) (Z.eqb (cell_disp ax c) 1%Z)) eqn:Epos;
        [injection Hpeel as <- | discriminate].
      apply andb_true_iff in Epos as [_ Edisp]; apply Z.eqb_eq in Edisp.
      destruct (H_cell_active_masks c Hc Es) as [K1 [K2 [K3 K4]]].
      destruct (H_cell_birkhoff c Hc) as [_ [_ [_ [_ [_ [_ [_ [_ ES]]]]]]]].
      rewrite K1, K2, K3, K4 in Hrest; rewrite K4 in ES; simpl in ES.
      apply z_sq_sum_one in ES.
      split; intros ->; unfold cell_disp in Edisp; simpl in Edisp.
      * assert (c_ds c = 1%Z /\ c_dt c = 0%Z) as [Eds Edt] by lia.
        rewrite Eds, Edt in Hrest.
        change (H_scoped 0 (l1+0) (m0+0+1) (l3+0) (n0+0+0) (Node rest hd) = 0) in Hrest.
        replace (m0+0+1) with (S m0) in Hrest by lia.
        repeat rewrite Nat.add_0_r in Hrest; exact Hrest.
      * assert (c_ds c = 0%Z /\ c_dt c = 1%Z) as [Eds Edt] by lia.
        rewrite Eds, Edt in Hrest.
        change (H_scoped 0 (l1+0) (m0+0+0) (l3+0) (n0+0+1) (Node rest hd) = 0) in Hrest.
        replace (n0+0+1) with (S n0) in Hrest by lia.
        repeat rewrite Nat.add_0_r in Hrest; exact Hrest.
Qed.

Lemma peel_pos_wf_struct ax m b :
  peel_pos ax m = Some b -> wf_struct m -> wf_struct b.
Proof.
  destruct m as [cs hd]; unfold peel_pos; revert b.
  induction cs as [|c rest IH]; intros b Hpeel Hw; [discriminate |].
  change (Node (c :: rest) hd) with (c |> Node rest hd) in Hw.
  apply wf_struct_prepend in Hw as [_ [_ Hrest]].
  cbn [peel_pos_cells] in Hpeel.
  destruct (is_seal_b c); [exact (IH b Hpeel Hrest) |].
  destruct (andb _ _); [injection Hpeel as <-; exact Hrest | discriminate].
Qed.

Lemma pstep_stage_eq t u :
  pstep t u ->
  forall l1 m l3 n, H_scoped 1 l1 m l3 n t = 0 -> u = t.
Proof.
  destruct 1; intros l1 m0 l3 n0 Hs; [reflexivity |];
    destruct m; cbn [prepend_cell H_scoped length] in Hs; lia.
Qed.

Theorem pstep_H_scoped t u :
  pstep t u ->
  forall sigma l1 m l3 n,
    H_scoped sigma l1 m l3 n t = 0 ->
    H_scoped sigma l1 m l3 n u = 0.
Proof.
  intros H; induction H as
    [ hd Hc
    | c c' m m' Hc Hsub Hhdr Hargs IHargs Hm IHm
    | c m m' Hc Hs Hsub Hm IHm
    | c p p' m m' b' Hc Hneg Hsub Eargs Hp IHp Hm IHm Hp1 Hp2 ]
    using pstep_ind_full;
    intros sigma l1 m0 l3 n0 Ht.
  - exact Ht.
  - destruct sigma as [|sig]; [| destruct m; cbn [prepend_cell H_scoped length] in Ht; lia].
    rewrite H_scoped_prepend in Ht |- *.
    pose proof (Forall2_length_eq Hargs) as Hlen.
    pose proof (H_cell_same_header c c' Hhdr Hlen) as Hcc'.
    destruct Hhdr as [Er [Ek1 [Ek2 [Ek3 [Ek4 [Eds [Edt Elim]]]]]]].
    rewrite <- Hcc', <- Ek1, <- Ek2, <- Ek3, <- Ek4, <- Eds, <- Edt.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m0 l3 n0 (c_args c) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 c * l1) (c_k2 c * m0 + Z.to_nat (c_ds c))
                            (c_k3 c * l3) (c_k4 c * n0 + Z.to_nat (c_dt c)) m = 0) by lia.
    pose proof (IHm 0 _ _ _ _ He) as He'.
    assert (Hl' : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m0 l3 n0 (c_args c') = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear Hargs; try clear Ht; try clear Hlen.
      induction IHargs as [|x y xs' ys' Hxy Hrest IH]; [constructor |].
      inversion Hl as [| ? ? Hx Hxs]; subst.
      constructor; [apply Hxy, Hx | exact (IH Hxs)]. }
    lia.
  - destruct sigma as [|sig]; [| destruct m; cbn [prepend_cell H_scoped length] in Ht; lia].
    rewrite H_scoped_prepend in Ht.
    destruct (H_cell_seal_inv c Hc Hs) as [_ [_ [Eds [Edt _]]]].
    destruct (H_cell_birkhoff c Hc) as [B1 [B2 [B3 [B4 _]]]].
    rewrite Eds, Edt in Ht; simpl in Ht.
    assert (He : H_scoped 0 (c_k1 c * l1) (c_k2 c * m0 + 0)
                            (c_k3 c * l3) (c_k4 c * n0 + 0) m = 0) by lia.
    pose proof (IHm 0 _ _ _ _ He) as He'.
    eapply H_scoped_mono; [| | | | exact He'];
      destruct B1 as [E1 | E1], B2 as [E2 | E2], B3 as [E3 | E3], B4 as [E4 | E4];
      rewrite ?E1, ?E2, ?E3, ?E4; simpl; lia.
  - destruct sigma as [|sig]; [| destruct m; cbn [prepend_cell H_scoped length] in Ht; lia].
    rewrite H_scoped_prepend in Ht.
    destruct (H_cell_neg_inv c Hc Hneg) as [_ [_ [K1 [K2 [K3 [K4 [_ Hdisp]]]]]]].
    rewrite K1, K2, K3, K4, Eargs in Ht; simpl in Ht.
    destruct Hdisp as [[Eds Edt] | [Eds Edt]];
      rewrite Eds, Edt in Ht; simpl in Ht;
      unfold neg_axis in Hp2 |- *; rewrite Eds in Hp2 |- *; simpl in Hp2 |- *;
      try change (PosDef.Pos.to_nat 1) with 1 in Ht; repeat rewrite Nat.add_0_r in Ht.
    + assert (Hp0 : H_scoped 1 l1 m0 l3 n0 p = 0) by lia.
      assert (Hm0 : H_scoped 0 l1 m0 l3 n0 m = 0) by lia.
      pose proof (IHp 1 l1 m0 l3 n0 Hp0) as Hp0'.
      pose proof (IHm 0 l1 m0 l3 n0 Hm0) as Hm0'.
      pose proof (proj1 (peel_pos_H_scoped 2 m' b' Hp2 l1 m0 l3 n0 Hm0') eq_refl) as Hb'.
      exact (H_scoped_sub_2 l1 m0 l3 n0 p' b' 0 Hp0' Hb').
    + assert (Hp0 : H_scoped 0 l1 m0 l3 n0 p = 0) by lia.
      assert (Hm0 : H_scoped 0 l1 m0 l3 n0 m = 0) by lia.
      pose proof (IHp 0 l1 m0 l3 n0 Hp0) as Hp0'.
      pose proof (IHm 0 l1 m0 l3 n0 Hm0) as Hm0'.
      pose proof (proj2 (peel_pos_H_scoped 4 m' b' Hp2 l1 m0 l3 n0 Hm0') eq_refl) as Hb'.
      exact (H_scoped_sub_4 l1 m0 l3 n0 p' b' 0 Hp0' Hb').
Qed.

Lemma pstep_wf_raw t u : pstep t u -> wf_raw t -> wf_raw u.
Proof.
  intros H [m [n Ht]]; exists m, n; exact (pstep_H_scoped t u H 0 1 m 1 n Ht).
Qed.

Lemma msteps_H_scoped t u :
  msteps t u ->
  forall sigma l1 m l3 n,
    H_scoped sigma l1 m l3 n t = 0 ->
    H_scoped sigma l1 m l3 n u = 0.
Proof.
  induction 1 as [t | t u v H1 H2 IH]; intros sigma l1 m l3 n Ht; [exact Ht |].
  apply IH; eapply pstep_H_scoped; [exact H1 | exact Ht].
Qed.

Lemma msteps_wf_raw t u : msteps t u -> wf_raw t -> wf_raw u.
Proof.
  intros H [m [n Ht]]; exists m, n; exact (msteps_H_scoped t u H 0 1 m 1 n Ht).
Qed.

Lemma Forall_scoped_max sig ts :
  Forall (fun u => exists m n, H_scoped sig 1 m 1 n u = 0) ts ->
  exists m n, H_scoped_list sig 1 m 1 n ts = 0.
Proof.
  induction 1 as [|u us [mu [nu Hu]] _ [ms [ns Hus]]].
  - exists 0, 0; reflexivity.
  - exists (Nat.max mu ms), (Nat.max nu ns); simpl.
    assert (Hu' : H_scoped sig 1 (Nat.max mu ms) 1 (Nat.max nu ns) u = 0)
      by (eapply H_scoped_mono; [| | | | exact Hu]; lia).
    assert (Hus' : H_scoped_list sig 1 (Nat.max mu ms) 1 (Nat.max nu ns) us = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hus.
      eapply Forall_impl; [| exact Hus]; intros x Hx.
      eapply H_scoped_mono; [| | | | exact Hx]; lia. }
    lia.
Qed.

Lemma cell_subsort_ok_wf_raw c m :
  H_cell c = 0 -> cell_subsort_ok c m -> wf_raw (c |> m).
Proof.
  intros Hc [[m1 [n1 Hm]] [Hargs Hseal]].
  destruct (Forall_scoped_max (Z.to_nat (c_ds c * c_ds c)) (c_args c) Hargs)
    as [m2 [n2 Hl]].
  destruct (is_seal_b c) eqn:Es.
  - destruct (Hseal eq_refl) as [m3 Hms].
    destruct (H_cell_seal_inv c Hc Es) as [_ [Ek4 [Eds [Edt _]]]].
    destruct (H_cell_birkhoff c Hc) as [B1 [_ [B3 _]]].
    exists (Nat.max m2 m3), n2; rewrite H_scoped_prepend, Hc, Ek4, Eds, Edt; simpl.
    rewrite !Nat.mul_1_r, !Nat.add_0_r.
    rewrite Eds in Hl; change (H_scoped_list 0 1 m2 1 n2 (c_args c) = 0) in Hl.
    assert (Hl' : H_scoped_list 0 1 (Nat.max m2 m3) 1 n2 (c_args c) = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear Hargs; try clear Ht; try clear Hlen.
      eapply Forall_impl; [| exact Hl]; intros x Hx; eapply H_scoped_mono; [| | | | exact Hx]; lia. }
    assert (He' : H_scoped 0 (c_k1 c) (c_k2 c * Nat.max m2 m3) (c_k3 c) 0 m = 0).
    { eapply H_scoped_mono; [| | | | exact Hms]; try lia.
      apply Nat.mul_le_mono_l; lia. }
    lia.
  - destruct (H_cell_active_masks c Hc Es) as [K1 [K2 [K3 K4]]].
    exists (Nat.max m1 m2), (Nat.max n1 n2).
    rewrite H_scoped_prepend, Hc, K1, K2, K3, K4; simpl; rewrite !Nat.add_0_r.
    assert (Hl' : H_scoped_list (Z.to_nat (c_ds c * c_ds c))
                                1 (Nat.max m1 m2) 1 (Nat.max n1 n2) (c_args c) = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear Hargs; try clear Ht; try clear Hlen.
      eapply Forall_impl; [| exact Hl]; intros x Hx; eapply H_scoped_mono; [| | | | exact Hx]; lia. }
    assert (He' : H_scoped 0 1 (Nat.max m1 m2 + Z.to_nat (c_ds c))
                             1 (Nat.max n1 n2 + Z.to_nat (c_dt c)) m = 0)
      by (eapply H_scoped_mono; [| | | | exact Hm]; lia).
    lia.
Qed.

Lemma pstep_source_class t u :
  pstep t u -> wf_raw t \/ (exists m, H_scoped 1 1 m 0 0 t = 0).
Proof.
  destruct 1 as [hd Hc | c c' m m' out Hc Hsub _ _ _ _].
  - destruct (H_coord_sort_inv hd Hc) as [Es | [Es | Es]].
    + right; exists (Z.to_nat (co_index hd) + 1).
      cbn [H_scoped length]; unfold H_bound; rewrite Es, Hc.
      destruct (H_coord_stage_axes hd Hc (or_introl Es)) as [-> | [-> | ->]];
        unfold eq_nat_ind; lia.
    + left; exists (Z.to_nat (co_index hd) + 1), 0.
      cbn [H_scoped length]; unfold H_bound; rewrite Es, Hc.
      destruct (H_coord_stage_axes hd Hc (or_intror Es)) as [-> | [-> | ->]];
        unfold eq_nat_ind; lia.
    + left; exists 0, (Z.to_nat (co_index hd) + 1).
      cbn [H_scoped length]; unfold H_bound; rewrite Es, Hc.
      destruct (proj1 (H_coord_tm_axes hd Hc Es)) as [-> | ->];
        unfold eq_nat_ind; lia.
  - left; exact (cell_subsort_ok_wf_raw c m Hc Hsub).
Qed.

Lemma pstep_wf_struct t u : pstep t u -> wf_struct t /\ wf_struct u.
Proof.
  intros H; destruct (pstep_source_class t u H) as [Hw | [m Hs]].
  - split; [exact (wf_raw_wf_struct t Hw)
           | exact (wf_raw_wf_struct u (pstep_wf_raw t u H Hw))].
  - pose proof (pstep_H_scoped t u H 1 1 m 0 0 Hs) as Hu.
    split; [eapply H_scoped_wf_struct; exact Hs | eapply H_scoped_wf_struct; exact Hu].
Qed.

Lemma cell_subsort_ok_pstep c c' m m' :
  same_header c c' ->
  cell_subsort_ok c m ->
  Forall2 pstep (c_args c) (c_args c') ->
  pstep m m' ->
  cell_subsort_ok c' m'.
Proof.
  intros Hhdr [Hwm [Hargs Hseal]] Hstep_args Hstep_m.
  pose proof (same_header_is_seal c c' Hhdr) as Eseal.
  destruct Hhdr as [Er [Ek1 [Ek2 [Ek3 [Ek4 [Eds [Edt Elim]]]]]]].
  split; [exact (pstep_wf_raw m m' Hstep_m Hwm) | split].
  - rewrite <- Eds.
    induction Hstep_args as [|x y xs' ys' Hxy Hrest IH]; [constructor |].
    inversion Hargs as [| ? ? [mx [nx Hx]] Hxs]; subst.
    constructor; [exists mx, nx; exact (pstep_H_scoped x y Hxy _ 1 mx 1 nx Hx)
                 | exact (IH Hxs)].
  - rewrite <- Eseal, <- Ek1, <- Ek2, <- Ek3.
    intros Hs; destruct (Hseal Hs) as [ms Hms].
    exists ms; exact (pstep_H_scoped m m' Hstep_m 0 _ _ _ 0 Hms).
Qed.

Lemma H_scoped_pstep_refl t :
  forall sigma l1 m l3 n,
    l1 <= 1 -> l3 <= 1 ->
    H_scoped sigma l1 m l3 n t = 0 ->
    pstep t t.
Proof.
  induction t as [hd | c e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n Hl1 Hl3 H.
  - cbn [H_scoped length] in H; apply ps_head; lia.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H.
    assert (Hc : H_cell c = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m l3 n (c_args c) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 c * l1) (c_k2 c * m + Z.to_nat (c_ds c))
                            (c_k3 c * l3) (c_k4 c * n + Z.to_nat (c_dt c)) e = 0) by lia.
    destruct (H_cell_birkhoff c Hc) as [B1 [B2 [B3 [B4 _]]]].
    apply H_scoped_list_iff in Hl.
    apply ps_cell; [exact Hc | | apply same_header_refl | |].
    + split.
      * exists (c_k2 c * m + Z.to_nat (c_ds c)), (c_k4 c * n + Z.to_nat (c_dt c)).
        eapply H_scoped_mono; [| | | | exact He];
          destruct B1 as [E1 | E1], B3 as [E3 | E3]; rewrite ?E1, ?E3; simpl; lia.
      * split.
        -- eapply Forall_impl; [| exact Hl]; intros u Hu.
           exists m, n; eapply H_scoped_mono; [| | | | exact Hu]; lia.
        -- intros Hs; destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 [Eds [Edt _]]]].
           rewrite Ek4, Eds, Edt in He; simpl in He; rewrite !Nat.add_0_r in He.
           exists m; eapply H_scoped_mono; [| | | | exact He];
             destruct B1 as [E1 | E1], B3 as [E3 | E3]; rewrite ?E1, ?E3; simpl; lia.
    + clear IHe He H; induction IHargs as [|u us IHu Htail IHus]; [constructor |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      constructor; [exact (IHu _ l1 m l3 n Hl1 Hl3 Hu) | exact (IHus Hus)].
    + eapply (IHe 0 (c_k1 c * l1) (c_k2 c * m + Z.to_nat (c_ds c))
                  (c_k3 c * l3) (c_k4 c * n + Z.to_nat (c_dt c)));
        [destruct B1 as [-> | ->]; simpl; lia
        | destruct B3 as [-> | ->]; simpl; lia
        | exact He].
Qed.

Theorem pstep_refl t : wf_raw t -> pstep t t.
Proof. intros [m [n H]]; eapply (H_scoped_pstep_refl t 0 1 m 1 n); [lia | lia | exact H]. Qed.

(** ** 3. Compatibility of [pstep] with [lift] *)

Lemma peel_pos_prepend ax c e :
  peel_pos ax (c |> e) =
    if is_seal_b c then peel_pos ax e
    else if andb (Nat.eqb (c_role c) 1) (Z.eqb (cell_disp ax c) 1%Z)
         then Some e else None.
Proof. destruct e; reflexivity. Qed.

Lemma peel_pos_lift_none ax_p ax k c m :
  peel_pos ax_p m <> None ->
  peel_pos ax_p (lift ax k c m) <> None.
Proof.
  revert c; destruct m as [cs hd]; induction cs as [|cell rest IH]; intros c Hne.
  - simpl in Hne; contradiction.
  - change (Node (cell :: rest) hd) with (cell |> Node rest hd) in *.
    rewrite lift_prepend.
    rewrite peel_pos_prepend in Hne |- *.
    rewrite <- (same_header_is_seal _ _ (same_header_with_args _ _)),
      <- (same_header_disp _ _ _ (same_header_with_args _ _)); cbn [with_args c_role].
    destruct (is_seal_b cell) eqn:Es.
    + destruct (Nat.eqb (cell_mask ax cell) 0); [exact Hne | apply IH, Hne].
    + destruct (andb (Nat.eqb (c_role cell) 1) (Z.eqb (cell_disp ax_p cell) 1%Z)); [discriminate | contradiction].
Qed.

Lemma peel_pos_lift_some ax_p ax k c m b :
  (ax_p = 2 \/ ax_p = 4) ->
  (ax = 2 \/ ax = 4) ->
  wf_raw m ->
  peel_pos ax_p m = Some b ->
  peel_pos ax_p (lift ax k c m) =
  Some (lift ax k (c + (if Nat.eqb ax ax_p then 1 else 0)) b).
Proof.
  intros Haxp Hax [m0 [n0 Hm]].
  revert c m0 n0 Hm b; destruct m as [cs hd].
  induction cs as [|cell rest IH]; intros c m0 n0 Hm b Hpeel; [discriminate |].
  change (Node (cell :: rest) hd) with (cell |> Node rest hd) in *.
  rewrite H_scoped_prepend in Hm.
  assert (Hc : H_cell cell = 0) by lia.
  assert (Hrest : H_scoped 0 (c_k1 cell * 1) (c_k2 cell * m0 + Z.to_nat (c_ds cell))
                             (c_k3 cell * 1) (c_k4 cell * n0 + Z.to_nat (c_dt cell))
                             (Node rest hd) = 0) by lia.
  rewrite !Nat.mul_1_r in Hrest.
  rewrite lift_prepend.
  rewrite peel_pos_prepend in Hpeel |- *.
  rewrite <- (same_header_is_seal _ _ (same_header_with_args _ _)),
      <- (same_header_disp _ _ _ (same_header_with_args _ _)); cbn [with_args c_role].
  destruct (is_seal_b cell) eqn:Es.
  - destruct (H_cell_seal_inv cell Hc Es) as [_ [Ek4 [Eds [Edt _]]]].
    destruct (H_cell_birkhoff cell Hc) as [B1 [_ [B3 _]]].
    rewrite Eds, Edt in Hrest; simpl in Hrest; rewrite !Nat.add_0_r in Hrest.
    destruct (Nat.eqb (cell_mask ax cell) 0) eqn:Em.
    + rewrite Hpeel; f_equal; symmetry.
      apply Nat.eqb_eq in Em.
      destruct Hax as [-> | ->].
      * rewrite cell_mask_2 in Em; rewrite Em in Hrest; simpl in Hrest.
        destruct Haxp as [-> | ->]; simpl.
        -- pose proof (proj1 (peel_pos_H_scoped 2 _ b Hpeel _ 0 _ _ Hrest) eq_refl) as Hb.
           eapply lift_2_scoped_id; [exact Hb | lia].
        -- pose proof (proj2 (peel_pos_H_scoped 4 _ b Hpeel _ 0 _ _ Hrest) eq_refl) as Hb.
           eapply lift_2_scoped_id; [exact Hb | lia].
      * rewrite cell_mask_4 in Em; rewrite Em in Hrest; simpl in Hrest.
        destruct Haxp as [-> | ->]; simpl.
        -- pose proof (proj1 (peel_pos_H_scoped 2 _ b Hpeel _ _ _ 0 Hrest) eq_refl) as Hb.
           eapply lift_4_scoped_id; [exact Hb | lia].
        -- pose proof (proj2 (peel_pos_H_scoped 4 _ b Hpeel _ _ _ 0 Hrest) eq_refl) as Hb.
           eapply lift_4_scoped_id; [exact Hb | lia].
    + assert (Hdel : cell_delta ax cell = 0)
        by (unfold cell_delta, cell_disp; rewrite Eds, Edt; destruct (Nat.eqb ax 2), (Nat.eqb ax 4); reflexivity).
      rewrite Hdel, Nat.add_0_r.
      assert (Hrest1 : H_scoped 0 1 (c_k2 cell * m0) 1 0 (Node rest hd) = 0)
        by (eapply H_scoped_mono; [| | | | exact Hrest]; lia).
      exact (IH c (c_k2 cell * m0) 0 Hrest1 b Hpeel).
  - destruct (andb (Nat.eqb (c_role cell) 1) (Z.eqb (cell_disp ax_p cell) 1%Z)) eqn:Epos;
      [injection Hpeel as <- | discriminate].
    apply andb_true_iff in Epos as [_ Edisp]; apply Z.eqb_eq in Edisp.
    destruct (H_cell_active_masks cell Hc Es) as [K1 [K2 [K3 K4]]].
    destruct (H_cell_birkhoff cell Hc) as [_ [_ [_ [_ [_ [_ [_ [_ ES]]]]]]]].
    rewrite K4 in ES; simpl in ES; apply z_sq_sum_one in ES.
    assert (Em : Nat.eqb (cell_mask ax cell) 0 = false)
      by (destruct Hax as [-> | ->]; [rewrite cell_mask_2, K2 | rewrite cell_mask_4, K4]; reflexivity).
    rewrite Em; f_equal; f_equal.
    destruct Haxp as [-> | ->]; destruct Hax as [-> | ->];
      unfold cell_disp in Edisp; cbn [Nat.eqb] in Edisp;
      destruct ES as [[Eds Edt] | [[Eds Edt] | [[Eds Edt] | [Eds Edt]]]];
      rewrite ?Eds, ?Edt in Edisp; try discriminate;
      unfold cell_delta, cell_disp; rewrite ?Eds, ?Edt; simpl; lia.
Qed.

Lemma cell_subsort_ok_lift ax k cutoff c m :
  (ax = 2 \/ ax = 4) ->
  H_cell c = 0 ->
  cell_subsort_ok c m ->
  cell_subsort_ok (with_args (map (lift ax k cutoff) (c_args c)) c)
                  (if Nat.eqb (cell_mask ax c) 0 then m
                   else lift ax k (cutoff + cell_delta ax c) m).
Proof.
  intros Hax Hc [Hwm [Hargs Hseal]].
  split.
  - destruct (Nat.eqb (cell_mask ax c) 0); [exact Hwm | apply wf_raw_lift; assumption].
  - split; simpl.
    + apply Forall_map; eapply Forall_impl; [| exact Hargs]; intros u [mu [nu Hu]].
      destruct Hax as [-> | ->];
        [exists (mu + k), nu; apply H_scoped_lift_2, Hu
        | exists mu, (nu + k); apply H_scoped_lift_4, Hu].
    + intros Hs; destruct (Hseal Hs) as [ms Hms].
      destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 [Eds [Edt _]]]].
      destruct (Nat.eqb (cell_mask ax c) 0) eqn:Em; [exists ms; exact Hms |].
      apply Nat.eqb_neq in Em.
      destruct Hax as [-> | ->].
      * rewrite cell_mask_2 in Em.
        destruct (H_cell_birkhoff c Hc) as [_ [Bk2 _]].
        assert (Ek2 : c_k2 c = 1) by lia.
        rewrite Ek2 in Hms |- *; simpl in Hms |- *; rewrite Nat.add_0_r in Hms.
        exists (ms + k); rewrite Nat.add_0_r; apply H_scoped_lift_2, Hms.
      * rewrite cell_mask_4, Ek4 in Em; congruence.
Qed.

Theorem pstep_lift t u :
  pstep t u ->
  forall ax k cutoff,
    (ax = 2 \/ ax = 4) ->
    pstep (lift ax k cutoff t) (lift ax k cutoff u).
Proof.
  intros H; induction H as
    [ hd Hc
    | c c' m m' Hc Hsub Hhdr Hargs IHargs Hm IHm
    | c m m' Hc Hs Hsub Hm IHm
    | c p p' m m' b' Hc Hneg Hsub Eargs Hp IHp Hm IHm Hp1 Hp2 ]
    using pstep_ind_full;
    intros ax k cutoff Hax.
  - pose proof (wf_struct_lift (Node [] hd) ax k cutoff Hax Hc) as Hc'.
    destruct (lift ax k cutoff (Node [] hd)) as [[|? ?] hd'] eqn:El.
    + cbn [wf_struct] in Hc'; apply ps_head; exact Hc'.
    + cbn [lift] in El; destruct (andb _ _); inversion El.
  - rewrite !lift_prepend.
    rewrite <- (same_header_mask ax c c' Hhdr), <- (same_header_delta ax c c' Hhdr).
    apply ps_cell.
    + rewrite H_cell_with_args by apply length_map; exact Hc.
    + exact (cell_subsort_ok_lift ax k cutoff c m Hax Hc Hsub).
    + unfold same_header, with_args in *; simpl in *; exact Hhdr.
    + simpl; clear IHm Hargs; induction IHargs as [|x y xs' ys' Hxy Hrest IH]; simpl; [constructor |].
      constructor; [apply Hxy; exact Hax | exact IH].
    + destruct (Nat.eqb (cell_mask ax c) 0); [exact Hm | apply IHm; exact Hax].
  - rewrite lift_prepend.
    destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 [Eds [Edt [_ Eargs_nil]]]]].
    destruct (Nat.eqb (cell_mask ax c) 0) eqn:Em.
    + apply Nat.eqb_eq in Em.
      pose proof Hsub as Hsub0; destruct Hsub as [_ [_ Hseal]]; destruct (Hseal Hs) as [ms Hms].
      pose proof (pstep_H_scoped m m' Hm 0 _ _ _ 0 Hms) as Hms'.
      assert (Em' : lift ax k cutoff m' = m').
      { destruct Hax as [-> | ->].
        - rewrite cell_mask_2 in Em; rewrite Em in Hms'; simpl in Hms'.
          eapply lift_2_scoped_id; [exact Hms' | lia].
        - eapply lift_4_scoped_id; [exact Hms' | lia]. }
      rewrite Em'.
      replace (map (lift ax k cutoff) (c_args c)) with (c_args c) by (rewrite Eargs_nil; reflexivity).
      rewrite with_args_same.
      exact (ps_seal_out c m m' Hc Hs Hsub0 Hm).
    + assert (Hdel : cell_delta ax c = 0)
        by (unfold cell_delta, cell_disp; rewrite Eds, Edt; destruct (Nat.eqb ax 2), (Nat.eqb ax 4); reflexivity).
      rewrite Hdel, Nat.add_0_r.
      eapply ps_seal_out.
      * rewrite H_cell_with_args by apply length_map; exact Hc.
      * exact Hs.
      * pose proof (cell_subsort_ok_lift ax k cutoff c m Hax Hc Hsub) as Hok.
        rewrite Em, Hdel, Nat.add_0_r in Hok; exact Hok.
      * apply IHm; exact Hax.
  - destruct (H_cell_neg_inv c Hc Hneg) as [Es [Er [K1 [K2 [K3 [K4 [_ Hdisp]]]]]]].
    rewrite lift_prepend.
    assert (Em : Nat.eqb (cell_mask ax c) 0 = false)
      by (destruct Hax as [-> | ->]; [rewrite cell_mask_2, K2 | rewrite cell_mask_4, K4]; reflexivity).
    assert (Hdel : cell_delta ax c = 0)
      by (unfold cell_delta, cell_disp; destruct Hdisp as [[-> ->] | [-> ->]];
          destruct (Nat.eqb ax 2), (Nat.eqb ax 4); reflexivity).
    rewrite Em, Hdel, Nat.add_0_r, Eargs; simpl.
    assert (Haxp : neg_axis c = 2 \/ neg_axis c = 4)
      by (unfold neg_axis; destruct (Z.eqb (c_ds c) (-1)%Z); auto).
    destruct Hsub as [Hwm [Hargs_ok Hseal_ok]].
    pose proof (pstep_wf_raw m m' Hm Hwm) as Hwm'.
    pose proof (peel_pos_wf_struct _ _ _ Hp2 (wf_raw_wf_struct m' Hwm')) as Hwb'.
    pose proof (peel_pos_lift_none (neg_axis c) ax k cutoff m Hp1) as Hpeel1'.
    pose proof (peel_pos_lift_some (neg_axis c) ax k cutoff m' b' Haxp Hax Hwm' Hp2) as Hpeel2'.
    assert (Heq_rhs :
      lift ax k cutoff (sub (neg_axis c) p' 0 b') =
      sub (neg_axis c) (lift ax k cutoff p') 0
          (lift ax k (cutoff + (if Nat.eqb ax (neg_axis c) then 1 else 0)) b')).
    { pose proof Hargs_ok as Hargs_p; rewrite Eargs in Hargs_p.
      destruct Hdisp as [[Eds Edt] | [Eds Edt]];
        unfold neg_axis in *; rewrite Eds in *; simpl in *.
      - inversion Hargs_p as [| ? ? [mp [np Hp_sc]] _]; subst.
        pose proof (pstep_H_scoped p p' Hp 1 1 mp 1 np Hp_sc) as Hp'_sc.
        apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in Hp'_sc.
        destruct Hax as [-> | ->]; simpl.
        + rewrite !sub_2_eq, lift_sub_at_2_ge by (exact Hwb' || lia).
          rewrite Nat.sub_0_r; replace (cutoff + 1) with (S cutoff) by lia; reflexivity.
        + rewrite !sub_2_eq, (lift_4_stage_id _ _ _ _ k cutoff p' Hp'_sc).
          rewrite (lift_4_sub_at_2 p' 1 mp b' Hp'_sc Hwb'), Nat.add_0_r; reflexivity.
      - destruct Hax as [-> | ->]; simpl.
        + rewrite !sub_4_eq, lift_2_sub_at_4_ge by (exact Hwb' || lia).
          rewrite Nat.sub_0_r, Nat.add_0_r; reflexivity.
        + rewrite !sub_4_eq, lift_sub_at_4_ge by (exact Hwb' || lia).
          rewrite Nat.sub_0_r; replace (cutoff + 1) with (S cutoff) by lia; reflexivity. }
    rewrite Heq_rhs.
    eapply (ps_beta (with_args [lift ax k cutoff p] c)
                 (lift ax k cutoff p) (lift ax k cutoff p')
                 (lift ax k cutoff m) (lift ax k cutoff m')
                 (lift ax k (cutoff + (if Nat.eqb ax (neg_axis c) then 1 else 0)) b')).
    + replace [lift ax k cutoff p] with (map (lift ax k cutoff) (c_args c)) by (rewrite Eargs; reflexivity).
      rewrite H_cell_with_args by apply length_map; exact Hc.
    + exact Hneg.
    + pose proof (cell_subsort_ok_lift ax k cutoff c m Hax Hc (conj Hwm (conj Hargs_ok Hseal_ok))) as Hok.
      rewrite Em, Hdel, Nat.add_0_r, Eargs in Hok; exact Hok.
    + reflexivity.
    + apply IHp; exact Hax.
    + apply IHm; exact Hax.
    + exact Hpeel1'.
    + change (neg_axis (with_args [lift ax k cutoff p] c)) with (neg_axis c); exact Hpeel2'.
Qed.

(** ** 4. Compatibility of [pstep] with [sub_at] and [sub] *)

Lemma peel_pos_sub_none ax_p ax q d2 d4 m :
  peel_pos ax_p m <> None ->
  peel_pos ax_p (sub_at ax q d2 d4 m) <> None.
Proof.
  revert d2 d4; destruct m as [cs hd]; induction cs as [|cell rest IH]; intros d2 d4 Hne.
  - simpl in Hne; contradiction.
  - change (Node (cell :: rest) hd) with (cell |> Node rest hd) in *.
    rewrite sub_at_prepend.
    rewrite peel_pos_prepend in Hne |- *.
    rewrite <- (same_header_is_seal _ _ (same_header_with_args _ _)),
      <- (same_header_disp _ _ _ (same_header_with_args _ _)); cbn [with_args c_role].
    destruct (is_seal_b cell) eqn:Es.
    + destruct (Nat.eqb (cell_mask ax cell) 0); [exact Hne | apply IH, Hne].
    + destruct (andb (Nat.eqb (c_role cell) 1) (Z.eqb (cell_disp ax_p cell) 1%Z)); [discriminate | contradiction].
Qed.

Lemma peel_pos_sub_4_some ax_p q d2 d4 m b :
  (ax_p = 2 \/ ax_p = 4) ->
  wf_raw m ->
  peel_pos ax_p m = Some b ->
  peel_pos ax_p (sub_at 4 q d2 d4 m) =
  Some (sub_at 4 q (d2 + (if Nat.eqb ax_p 2 then 1 else 0))
                   (d4 + (if Nat.eqb ax_p 4 then 1 else 0)) b).
Proof.
  intros Haxp [m0 [n0 Hm]].
  revert d2 d4 m0 n0 Hm b; destruct m as [cs hd].
  induction cs as [|cell rest IH]; intros d2 d4 m0 n0 Hm b Hpeel; [discriminate |].
  change (Node (cell :: rest) hd) with (cell |> Node rest hd) in *.
  rewrite H_scoped_prepend in Hm.
  assert (Hc : H_cell cell = 0) by lia.
  assert (Hrest : H_scoped 0 (c_k1 cell * 1) (c_k2 cell * m0 + Z.to_nat (c_ds cell))
                             (c_k3 cell * 1) (c_k4 cell * n0 + Z.to_nat (c_dt cell))
                             (Node rest hd) = 0) by lia.
  rewrite !Nat.mul_1_r in Hrest.
  rewrite sub_at_prepend, cell_mask_4.
  rewrite peel_pos_prepend in Hpeel |- *.
  rewrite <- (same_header_is_seal _ _ (same_header_with_args _ _)),
      <- (same_header_disp _ _ _ (same_header_with_args _ _)); cbn [with_args c_role].
  destruct (is_seal_b cell) eqn:Es.
  - destruct (H_cell_seal_inv cell Hc Es) as [_ [Ek4 [Eds [Edt _]]]].
    rewrite Ek4, Eds, Edt in Hrest |- *.
    change (H_scoped 0 (c_k1 cell) (c_k2 cell * m0 + 0) (c_k3 cell) 0 (Node rest hd) = 0) in Hrest.
    rewrite Nat.add_0_r in Hrest; cbn [Nat.eqb].
    rewrite Hpeel; f_equal; symmetry.
    destruct Haxp as [-> | ->]; simpl.
    + pose proof (proj1 (peel_pos_H_scoped 2 _ b Hpeel _ _ _ 0 Hrest) eq_refl) as Hb.
      eapply sub_at_4_scoped_id; [exact Hb | lia].
    + pose proof (proj2 (peel_pos_H_scoped 4 _ b Hpeel _ _ _ 0 Hrest) eq_refl) as Hb.
      eapply sub_at_4_scoped_id; [exact Hb | lia].
  - destruct (andb (Nat.eqb (c_role cell) 1) (Z.eqb (cell_disp ax_p cell) 1%Z)) eqn:Epos;
      [injection Hpeel as <- | discriminate].
    apply andb_true_iff in Epos as [_ Edisp]; apply Z.eqb_eq in Edisp.
    destruct (H_cell_active_masks cell Hc Es) as [K1 [K2 [K3 K4]]].
    destruct (H_cell_birkhoff cell Hc) as [_ [_ [_ [_ [_ [_ [_ [_ ES]]]]]]]].
    rewrite K4 in ES; rewrite K2, K4; simpl in ES |- *; rewrite !Nat.add_0_r.
    apply z_sq_sum_one in ES.
    f_equal; destruct Haxp as [-> | ->]; unfold cell_disp in Edisp; cbn [Nat.eqb] in Edisp;
      [assert (c_ds cell = 1%Z /\ c_dt cell = 0%Z) as [-> ->] by lia
      | assert (c_ds cell = 0%Z /\ c_dt cell = 1%Z) as [-> ->] by lia];
      reflexivity.
Qed.

Lemma peel_pos_sub_2_some ax_p q d2 d4 m b :
  (ax_p = 2 \/ ax_p = 4) ->
  wf_raw m ->
  peel_pos ax_p m = Some b ->
  peel_pos ax_p (sub_at 2 q d2 d4 m) =
  Some (sub_at 2 q (d2 + (if Nat.eqb ax_p 2 then 1 else 0)) d4 b).
Proof.
  intros Haxp [m0 [n0 Hm]].
  revert d2 d4 m0 n0 Hm b; destruct m as [cs hd].
  induction cs as [|cell rest IH]; intros d2 d4 m0 n0 Hm b Hpeel; [discriminate |].
  change (Node (cell :: rest) hd) with (cell |> Node rest hd) in *.
  rewrite H_scoped_prepend in Hm.
  assert (Hc : H_cell cell = 0) by lia.
  assert (Hrest : H_scoped 0 (c_k1 cell * 1) (c_k2 cell * m0 + Z.to_nat (c_ds cell))
                             (c_k3 cell * 1) (c_k4 cell * n0 + Z.to_nat (c_dt cell))
                             (Node rest hd) = 0) by lia.
  rewrite !Nat.mul_1_r in Hrest.
  rewrite sub_at_prepend, cell_mask_2.
  rewrite peel_pos_prepend in Hpeel |- *.
  rewrite <- (same_header_is_seal _ _ (same_header_with_args _ _)),
      <- (same_header_disp _ _ _ (same_header_with_args _ _)); cbn [with_args c_role].
  destruct (is_seal_b cell) eqn:Es.
  - destruct (H_cell_seal_inv cell Hc Es) as [_ [Ek4 [Eds [Edt _]]]].
    destruct (H_cell_birkhoff cell Hc) as [B1 [Bk2 [B3 _]]].
    rewrite Ek4, Eds, Edt in Hrest |- *.
    change (H_scoped 0 (c_k1 cell) (c_k2 cell * m0 + 0) (c_k3 cell) 0 (Node rest hd) = 0) in Hrest.
    rewrite Nat.add_0_r in Hrest; cbn [Nat.mul Nat.add].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2 in Hrest |- *; cbn [Nat.eqb Nat.mul Nat.add] in Hrest |- *.
    + rewrite Hpeel; f_equal; symmetry.
      destruct Haxp as [-> | ->]; simpl.
      * pose proof (proj1 (peel_pos_H_scoped 2 _ b Hpeel _ 0 _ 0 Hrest) eq_refl) as Hb.
        eapply sub_at_2_scoped_id; [exact Hb | lia].
      * pose proof (proj2 (peel_pos_H_scoped 4 _ b Hpeel _ 0 _ 0 Hrest) eq_refl) as Hb.
        eapply sub_at_2_scoped_id; [exact Hb | lia].
    + try rewrite Nat.add_0_r in Hrest; repeat rewrite Nat.add_0_r.
      assert (Hrest1 : H_scoped 0 1 m0 1 0 (Node rest hd) = 0)
        by (eapply H_scoped_mono; [| | | | exact Hrest]; lia).
      change (Z.to_nat 0) with 0; rewrite (IH d2 0 m0 0 Hrest1 b Hpeel); f_equal.
      apply sub_at_2_d4_irrel.
  - destruct (andb (Nat.eqb (c_role cell) 1) (Z.eqb (cell_disp ax_p cell) 1%Z)) eqn:Epos;
      [injection Hpeel as <- | discriminate].
    apply andb_true_iff in Epos as [_ Edisp]; apply Z.eqb_eq in Edisp.
    destruct (H_cell_active_masks cell Hc Es) as [K1 [K2 [K3 K4]]].
    destruct (H_cell_birkhoff cell Hc) as [_ [_ [_ [_ [_ [_ [_ [_ ES]]]]]]]].
    rewrite K4 in ES; rewrite K2, K4; simpl in ES |- *; rewrite !Nat.add_0_r.
    apply z_sq_sum_one in ES.
    f_equal; destruct Haxp as [-> | ->]; unfold cell_disp in Edisp; cbn [Nat.eqb] in Edisp;
      [assert (c_ds cell = 1%Z /\ c_dt cell = 0%Z) as [-> ->] by lia
      | assert (c_ds cell = 0%Z /\ c_dt cell = 1%Z) as [-> ->] by lia];
      cbn [Nat.eqb]; try change (Z.to_nat 1) with 1; try change (Z.to_nat 0) with 0; repeat rewrite Nat.add_0_r; try reflexivity;
      change (sub_at 2 q d2 (d4 + 1) (Node rest hd) = sub_at 2 q d2 d4 (Node rest hd)); apply sub_at_2_d4_irrel.
Qed.

Lemma cell_subsort_ok_sub_at_4 p d2 d4 c m :
  wf_raw p ->
  H_cell c = 0 ->
  cell_subsort_ok c m ->
  cell_subsort_ok (with_args (map (sub_at 4 p d2 d4) (c_args c)) c)
                  (if Nat.eqb (cell_mask 4 c) 0 then m
                   else sub_at 4 p (c_k2 c * d2 + Z.to_nat (c_ds c))
                                   (c_k4 c * d4 + Z.to_nat (c_dt c)) m).
Proof.
  intros Hwp Hc [Hwm [Hargs Hseal]].
  split.
  - destruct (Nat.eqb (cell_mask 4 c) 0); [exact Hwm | apply wf_raw_sub_at_4; assumption].
  - split; simpl.
    + destruct Hwp as [mp [np Hp]].
      apply Forall_map; eapply Forall_impl; [| exact Hargs]; intros u [mu [nu Hu]].
      eexists; eexists; exact (H_scoped_sub_at_4 p 1 mp 1 np Hp u _ d2 d4 mu nu Hu).
    + intros Hs; destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 _]].
      rewrite cell_mask_4, Ek4; simpl; exact (Hseal Hs).
Qed.

Lemma cell_subsort_ok_sub_at_2 p mp d2 d4 c m :
  H_scoped 1 1 mp 0 0 p = 0 ->
  H_cell c = 0 ->
  cell_subsort_ok c m ->
  cell_subsort_ok (with_args (map (sub_at 2 p d2 d4) (c_args c)) c)
                  (if Nat.eqb (cell_mask 2 c) 0 then m
                   else sub_at 2 p (c_k2 c * d2 + Z.to_nat (c_ds c))
                                   (c_k4 c * d4 + Z.to_nat (c_dt c)) m).
Proof.
  intros Hp Hc [Hwm [Hargs Hseal]].
  split.
  - destruct (Nat.eqb (cell_mask 2 c) 0); [exact Hwm | eapply wf_raw_sub_at_2; eauto].
  - split; simpl.
    + apply Forall_map; eapply Forall_impl; [| exact Hargs]; intros u [mu [nu Hu]].
      eexists; eexists; exact (H_scoped_sub_at_2 p 1 mp Hp u _ d2 d4 mu 1 nu Hu).
    + intros Hs; destruct (Hseal Hs) as [ms Hms].
      destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 [Eds [Edt _]]]].
      rewrite cell_mask_2.
      destruct (H_cell_birkhoff c Hc) as [Bk1 [Bk2 [_ [_ [L21 _]]]]].
      destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2 in Hms |- *; simpl in Hms |- *; [exists ms; exact Hms |].
      assert (Ek1 : c_k1 c = 1) by lia.
      rewrite Ek1 in Hms |- *; simpl in Hms |- *; rewrite !Nat.add_0_r in Hms |- *.
      exists (Nat.max (ms - 1) (mp + d2)).
      rewrite Nat.add_0_r, Eds, Edt, Ek4; cbn [Nat.mul Nat.add Z.to_nat]; repeat rewrite Nat.add_0_r.
      exact (H_scoped_sub_at_2 p 1 mp Hp m 0 d2 0 ms (c_k3 c) 0 Hms).
Qed.

Theorem pstep_sub_at_4 p1 p2 :
  wf_raw p1 ->
  pstep p1 p2 ->
  forall t1 t2,
    pstep t1 t2 ->
    forall d2 d4,
      pstep (sub_at 4 p1 d2 d4 t1) (sub_at 4 p2 d2 d4 t2).
Proof.
  intros Hwp1 Hp t1 t2 Ht;
    pose proof (pstep_wf_raw p1 p2 Hp Hwp1) as Hwp2;
    pose proof (wf_raw_wf_struct p2 Hwp2) as Hws_p2.
  induction Ht as
    [ hd Hc
    | c c' m m' Hc Hsub Hhdr Hargs IHargs Hm IHm
    | c m m' Hc Hs Hsub Hm IHm
    | c q q' m m' b' Hc Hneg Hsub Eargs Hq IHq Hm IHm Hp1 Hp2 ]
    using pstep_ind_full;
    intros d2 d4.
  - cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; [| apply ps_head, Hc].
    apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
    destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt; [apply ps_head, Hc |].
    destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
    + rewrite !splice_tm_axis4_id by assumption.
      apply pstep_lift; [| auto].
      apply pstep_lift; [exact Hp | auto].
    + apply Z.ltb_ge in Elt; apply Z.eqb_neq in Eeq.
      apply ps_head, H_coord_set_index; [exact Hc | auto | lia].
  - rewrite !sub_at_prepend.
    destruct Hhdr as [Er [Ek1 [Ek2 [Ek3 [Ek4 [Eds [Edt Elim]]]]]]].
    rewrite !cell_mask_4, <- Ek4, <- Ek2, <- Eds, <- Edt.
    apply ps_cell.
    + rewrite H_cell_with_args by apply length_map; exact Hc.
    + pose proof (cell_subsort_ok_sub_at_4 p1 d2 d4 c m Hwp1 Hc Hsub) as Hok; rewrite cell_mask_4 in Hok; exact Hok.
    + unfold same_header, with_args; simpl; repeat split; assumption.
    + simpl; clear IHm Hargs; induction IHargs as [|x y xs' ys' Hxy Hrest IH]; simpl; [constructor |].
      constructor; [apply Hxy | exact IH].
    + destruct (Nat.eqb (c_k4 c) 0) eqn:Em; [exact Hm | apply IHm].
  - rewrite sub_at_prepend, cell_mask_4.
    destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 [_ [_ [_ Eargs_nil]]]]].
    rewrite Ek4; cbn [Nat.eqb].
    replace (map (sub_at 4 p1 d2 d4) (c_args c)) with (c_args c) by (rewrite Eargs_nil; reflexivity).
    rewrite with_args_same.
    pose proof Hsub as Hsub0; destruct Hsub as [_ [_ Hseal]]; destruct (Hseal Hs) as [ms Hms].
    pose proof (pstep_H_scoped m m' Hm 0 _ _ _ 0 Hms) as Hms'.
    rewrite (sub_at_4_scoped_id p2 m' 0 _ _ _ 0 d2 d4 Hms' (Nat.le_0_l d4)).
    exact (ps_seal_out c m m' Hc Hs Hsub0 Hm).
  - destruct (H_cell_neg_inv c Hc Hneg) as [Es [Er [K1 [K2 [K3 [K4 [_ Hdisp]]]]]]].
    rewrite sub_at_prepend, cell_mask_4, K4, K2, Eargs; simpl.
    assert (Ed2 : d2 + 0 + Z.to_nat (c_ds c) = d2) by (destruct Hdisp as [[Eds Edt] | [Eds Edt]]; rewrite ?Eds, ?Edt; simpl; lia).
    assert (Ed4 : d4 + 0 + Z.to_nat (c_dt c) = d4) by (destruct Hdisp as [[Eds Edt] | [Eds Edt]]; rewrite ?Eds, ?Edt; simpl; lia).
    rewrite Ed2, Ed4.
    assert (Haxp : neg_axis c = 2 \/ neg_axis c = 4)
      by (unfold neg_axis; destruct (Z.eqb (c_ds c) (-1)%Z); auto).
    destruct Hsub as [Hwm [Hargs_ok Hseal_ok]].
    pose proof (pstep_wf_raw m m' Hm Hwm) as Hwm'.
    pose proof (peel_pos_wf_struct _ _ _ Hp2 (wf_raw_wf_struct m' Hwm')) as Hwb'.
    pose proof (peel_pos_sub_none (neg_axis c) 4 p1 d2 d4 m Hp1) as Hpeel1'.
    pose proof (peel_pos_sub_4_some (neg_axis c) p2 d2 d4 m' b' Haxp Hwm' Hp2) as Hpeel2'.
    assert (Heq_rhs :
      sub_at 4 p2 d2 d4 (sub (neg_axis c) q' 0 b') =
      sub (neg_axis c) (sub_at 4 p2 d2 d4 q') 0
          (sub_at 4 p2 (d2 + (if Nat.eqb (neg_axis c) 2 then 1 else 0))
                       (d4 + (if Nat.eqb (neg_axis c) 4 then 1 else 0)) b')).
    { pose proof Hargs_ok as Hargs_q; rewrite Eargs in Hargs_q.
      destruct Hdisp as [[Eds Edt] | [Eds Edt]];
        unfold neg_axis in *; rewrite Eds in *; simpl in *.
      - inversion Hargs_q as [| ? ? [mq [nq Hq_sc]] _]; subst.
        pose proof (pstep_H_scoped q q' Hq 1 1 mq 1 nq Hq_sc) as Hq'_sc.
        apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in Hq'_sc.
        replace (d2 + 1) with (S d2) by lia; rewrite Nat.add_0_r.
        exact (sub_at_sub_zero_4_2 p2 q' 1 mq b' d2 d4 Hws_p2 Hq'_sc Hwb').
      - pose proof (proj2 (pstep_wf_struct q q' Hq)) as Hws_q'.
        rewrite Nat.add_0_r; replace (d4 + 1) with (S d4) by lia.
        exact (sub_at_sub_zero_4_4 p2 q' b' d2 d4 Hws_p2 Hws_q' Hwb'). }
    rewrite Heq_rhs.
    eapply (ps_beta (with_args [sub_at 4 p1 d2 d4 q] c)
                  (sub_at 4 p1 d2 d4 q) (sub_at 4 p2 d2 d4 q')
                  (sub_at 4 p1 d2 d4 m) (sub_at 4 p2 d2 d4 m')
                  (sub_at 4 p2 (d2 + (if Nat.eqb (neg_axis c) 2 then 1 else 0))
                               (d4 + (if Nat.eqb (neg_axis c) 4 then 1 else 0)) b')).
    + replace [sub_at 4 p1 d2 d4 q] with (map (sub_at 4 p1 d2 d4) (c_args c)) by (rewrite Eargs; reflexivity).
      rewrite H_cell_with_args by apply length_map; exact Hc.
    + exact Hneg.
    + pose proof (cell_subsort_ok_sub_at_4 p1 d2 d4 c m Hwp1 Hc (conj Hwm (conj Hargs_ok Hseal_ok))) as Hok.
      rewrite cell_mask_4, K4, K2 in Hok; cbn [Nat.eqb Nat.mul] in Hok; rewrite Ed2, Ed4, Eargs in Hok; exact Hok.
    + reflexivity.
    + apply IHq.
    + apply IHm.
    + exact Hpeel1'.
    + change (neg_axis (with_args [sub_at 4 p1 d2 d4 q] c)) with (neg_axis c); exact Hpeel2'.
Qed.

Theorem pstep_sub_at_2 p mp :
  H_scoped 1 1 mp 0 0 p = 0 ->
  forall t1 t2,
    pstep t1 t2 ->
    forall d2 d4,
      pstep (sub_at 2 p d2 d4 t1) (sub_at 2 p d2 d4 t2).
Proof.
  intros Hp t1 t2 Ht; induction Ht as
    [ hd Hc
    | c c' m m' Hc Hsub Hhdr Hargs IHargs Hm IHm
    | c m m' Hc Hs Hsub Hm IHm
    | c q q' m m' b' Hc Hneg Hsub Eargs Hq IHq Hm IHm Hp1 Hp2 ]
    using pstep_ind_full;
    intros d2 d4.
  - pose proof (wf_struct_sub_at_2 p 1 mp (Node [] hd) Hp Hc d2 d4) as Hw'.
    cbn [sub_at] in Hw' |- *.
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; [| apply ps_head, Hc].
    cbn [Nat.eqb] in Hw' |- *.
    destruct (Z.ltb _ _); [apply ps_head, Hc |].
    destruct (Z.eqb _ _).
    + destruct (H_scoped_stage_inv 1 1 (mp + d2) 0 0 _ eq_refl
                  (H_scoped_lift_2 p 1 1 mp 0 0 d2 0 Hp)) as [hd_p [Ehp _]].
      rewrite Ehp in Hw' |- *; cbn [splice_tm wf_struct] in Hw' |- *; apply ps_head, Hw'.
    + cbn [wf_struct] in Hw'; apply ps_head, Hw'.
  - rewrite !sub_at_prepend.
    destruct Hhdr as [Er [Ek1 [Ek2 [Ek3 [Ek4 [Eds [Edt Elim]]]]]]].
    rewrite !cell_mask_2, <- Ek2, <- Ek4, <- Eds, <- Edt.
    apply ps_cell.
    + rewrite H_cell_with_args by apply length_map; exact Hc.
    + pose proof (cell_subsort_ok_sub_at_2 p mp d2 d4 c m Hp Hc Hsub) as Hok; rewrite cell_mask_2 in Hok; exact Hok.
    + unfold same_header, with_args; simpl; repeat split; assumption.
    + simpl; clear IHm Hargs; induction IHargs as [|x y xs' ys' Hxy Hrest IH]; simpl; [constructor |].
      constructor; [apply Hxy | exact IH].
    + destruct (Nat.eqb (c_k2 c) 0); [exact Hm | apply IHm].
  - rewrite sub_at_prepend, cell_mask_2.
    destruct (H_cell_seal_inv c Hc Hs) as [_ [Ek4 [Eds [Edt [_ Eargs_nil]]]]].
    destruct (H_cell_birkhoff c Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl.
    + replace (map (sub_at 2 p d2 d4) (c_args c)) with (c_args c) by (rewrite Eargs_nil; reflexivity).
      rewrite with_args_same.
      pose proof Hsub as Hsub0; destruct Hsub as [_ [_ Hseal]]; destruct (Hseal Hs) as [ms Hms].
      rewrite Ek2 in Hms; simpl in Hms.
      pose proof (pstep_H_scoped m m' Hm 0 _ 0 _ 0 Hms) as Hms'.
      rewrite (sub_at_2_scoped_id p m' 0 _ 0 _ 0 d2 d4 Hms' (Nat.le_0_l d2)).
      exact (ps_seal_out c m m' Hc Hs Hsub0 Hm).
    + rewrite Eds, Edt, Ek4, !Nat.add_0_r.
      rewrite (sub_at_2_d4_irrel p m' d2 d4 0).
      eapply ps_seal_out.
      * rewrite H_cell_with_args by apply length_map; exact Hc.
      * exact Hs.
      * pose proof (cell_subsort_ok_sub_at_2 p mp d2 d4 c m Hp Hc Hsub) as Hok.
        rewrite cell_mask_2, Ek2, Eds, Edt, Ek4 in Hok; simpl in Hok;
          rewrite !Nat.add_0_r in Hok; exact Hok.
      * apply IHm.
  - destruct (H_cell_neg_inv c Hc Hneg) as [Es [Er [K1 [K2 [K3 [K4 [_ Hdisp]]]]]]].
    rewrite sub_at_prepend, cell_mask_2, K2, K4, Eargs; simpl.
    assert (Ed2 : d2 + 0 + Z.to_nat (c_ds c) = d2) by (destruct Hdisp as [[Eds Edt] | [Eds Edt]]; rewrite ?Eds, ?Edt; simpl; lia).
    assert (Ed4 : d4 + 0 + Z.to_nat (c_dt c) = d4) by (destruct Hdisp as [[Eds Edt] | [Eds Edt]]; rewrite ?Eds, ?Edt; simpl; lia).
    rewrite Ed2, Ed4.
    assert (Haxp : neg_axis c = 2 \/ neg_axis c = 4)
      by (unfold neg_axis; destruct (Z.eqb (c_ds c) (-1)%Z); auto).
    destruct Hsub as [Hwm [Hargs_ok Hseal_ok]].
    pose proof (pstep_wf_raw m m' Hm Hwm) as Hwm'.
    pose proof (peel_pos_wf_struct _ _ _ Hp2 (wf_raw_wf_struct m' Hwm')) as Hwb'.
    pose proof (peel_pos_sub_none (neg_axis c) 2 p d2 d4 m Hp1) as Hpeel1'.
    pose proof (peel_pos_sub_2_some (neg_axis c) p d2 d4 m' b' Haxp Hwm' Hp2) as Hpeel2'.
    assert (Heq_rhs :
      sub_at 2 p d2 d4 (sub (neg_axis c) q' 0 b') =
      sub (neg_axis c) (sub_at 2 p d2 d4 q') 0
          (sub_at 2 p (d2 + (if Nat.eqb (neg_axis c) 2 then 1 else 0)) d4 b')).
    { pose proof Hargs_ok as Hargs_q; rewrite Eargs in Hargs_q.
      destruct Hdisp as [[Eds Edt] | [Eds Edt]];
        unfold neg_axis in *; rewrite Eds in *; simpl in *.
      - inversion Hargs_q as [| ? ? [mq [nq Hq_sc]] _]; subst.
        pose proof (pstep_H_scoped q q' Hq 1 1 mq 1 nq Hq_sc) as Hq'_sc.
        apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in Hq'_sc.
        replace (d2 + 1) with (S d2) by lia.
        exact (sub_at_sub_zero_2_2 p 1 mp q' 1 mq b' d2 d4 Hp Hq'_sc Hwb').
      - pose proof (proj2 (pstep_wf_struct q q' Hq)) as Hws_q'.
        rewrite Nat.add_0_r.
        exact (sub_at_sub_zero_2_4 p 1 mp q' b' d2 d4 Hp Hws_q' Hwb'). }
    rewrite Heq_rhs.
    eapply (ps_beta (with_args [sub_at 2 p d2 d4 q] c)
                  (sub_at 2 p d2 d4 q) (sub_at 2 p d2 d4 q')
                  (sub_at 2 p d2 d4 m) (sub_at 2 p d2 d4 m')
                  (sub_at 2 p (d2 + (if Nat.eqb (neg_axis c) 2 then 1 else 0)) d4 b')).
    + replace [sub_at 2 p d2 d4 q] with (map (sub_at 2 p d2 d4) (c_args c)) by (rewrite Eargs; reflexivity).
      rewrite H_cell_with_args by apply length_map; exact Hc.
    + exact Hneg.
    + pose proof (cell_subsort_ok_sub_at_2 p mp d2 d4 c m Hp Hc (conj Hwm (conj Hargs_ok Hseal_ok))) as Hok.
      rewrite cell_mask_2, K2, K4 in Hok; cbn [Nat.eqb Nat.mul] in Hok; rewrite Ed2, Ed4, Eargs in Hok; exact Hok.
    + reflexivity.
    + apply IHq.
    + apply IHm.
    + exact Hpeel1'.
    + change (neg_axis (with_args [sub_at 2 p d2 d4 q] c)) with (neg_axis c); exact Hpeel2'.
Qed.

Corollary pstep_sub_4 p1 p2 c t1 t2 :
  wf_raw p1 -> pstep p1 p2 -> pstep t1 t2 ->
  pstep (sub 4 p1 c t1) (sub 4 p2 c t2).
Proof.
  intros Hwp Hp Ht; rewrite !sub_4_eq; exact (pstep_sub_at_4 p1 p2 Hwp Hp t1 t2 Ht 0 c).
Qed.

Corollary pstep_sub_2 p1 p2 mp c t1 t2 :
  H_scoped 1 1 mp 0 0 p1 = 0 -> pstep p1 p2 -> pstep t1 t2 ->
  pstep (sub 2 p1 c t1) (sub 2 p2 c t2).
Proof.
  intros Hp1 Hp Ht; rewrite (pstep_stage_eq p1 p2 Hp 1 mp 0 0 Hp1), !sub_2_eq.
  exact (pstep_sub_at_2 p1 mp Hp1 t1 t2 Ht c 0).
Qed.

(** ** 5. Tait-Martin-Lof Triangle Theorem and Church-Rosser Confluence *)

Lemma compl_prepend c m :
  compl (c |> m) =
  let c' := with_args (map compl (c_args c)) c in
  let cm := compl m in
  if is_seal_b c then cm
  else if is_neg_b c then
    let ax := neg_axis c in
    match peel_pos ax m, c_args c', peel_pos ax cm with
    | Some _, [p'], Some body' => sub ax p' 0 body'
    | _, _, _ => c' |> cm
    end
  else c' |> cm.
Proof.
  destruct m as [rest hd]; cbn [prepend_cell compl].
  assert (E : (fix go_list (ts : list tm) : list tm :=
                 match ts with [] => [] | u :: us => compl u :: go_list us end)
                (c_args c) = map compl (c_args c)).
  { induction (c_args c) as [|u us IH]; simpl; [reflexivity | f_equal; exact IH]. }
  rewrite E; reflexivity.
Qed.

Lemma pstep_peel_pos ax m m' b :
  pstep m m' ->
  peel_pos ax m = Some b ->
  exists b', peel_pos ax m' = Some b' /\ pstep b b'.
Proof.
  intros H; revert b; induction H as
    [ hd Hc
    | c c' e e' Hc Hsub Hhdr Hargs IHargs He IHe
    | c e e' Hc Hs Hsub He IHe
    | c p p' e e' b0 Hc Hneg Hsub Eargs Hp IHp He IHe Hp1 Hp2 ]
    using pstep_ind_full;
    intros b Hpeel.
  - simpl in Hpeel; discriminate.
  - destruct e as [cs_e hd_e], e' as [cs_e' hd_e'].
    cbn [prepend_cell peel_pos peel_pos_cells] in Hpeel |- *.
    rewrite <- (same_header_is_seal c c' Hhdr).
    destruct (is_seal_b c) eqn:Es.
    + exact (IHe b Hpeel).
    + pose proof (same_header_disp ax c c' Hhdr) as Edisp'.
      destruct Hhdr as [Er [_ [_ [_ [_ [_ [_ _]]]]]]].
      rewrite <- Er, <- Edisp'.
      destruct (andb (Nat.eqb (c_role c) 1) (Z.eqb (cell_disp ax c) 1%Z));
        [injection Hpeel as <-; exists (Node cs_e' hd_e'); split; [reflexivity | exact He]
        | discriminate].
  - destruct e as [cs_e hd_e]; cbn [prepend_cell peel_pos peel_pos_cells] in Hpeel.
    rewrite Hs in Hpeel; exact (IHe b Hpeel).
  - destruct (H_cell_neg_inv c Hc Hneg) as [Es [_ [_ [_ [_ [_ [_ Hdisp]]]]]]].
    destruct e as [cs_e hd_e]; cbn [prepend_cell peel_pos peel_pos_cells] in Hpeel.
    rewrite Es in Hpeel.
    assert (Edisp : Z.eqb (cell_disp ax c) 1%Z = false)
      by (unfold cell_disp; destruct Hdisp as [[-> ->] | [-> ->]];
          destruct (Nat.eqb ax 2), (Nat.eqb ax 4); reflexivity).
    rewrite Edisp, Bool.andb_false_r in Hpeel; discriminate.
Qed.

Lemma peel_pos_compl ax m b :
  wf_struct m ->
  peel_pos ax m = Some b ->
  peel_pos ax (compl m) = Some (compl b).
Proof.
  destruct m as [cs hd]; revert b; induction cs as [|c rest IH]; intros b Hw Hpeel.
  - simpl in Hpeel; discriminate.
  - change (Node (c :: rest) hd) with (c |> Node rest hd) in *.
    apply wf_struct_prepend in Hw as [Hc [_ Hrest]].
    rewrite compl_prepend; cbn zeta.
    rewrite peel_pos_prepend in Hpeel.
    destruct (is_seal_b c) eqn:Es.
    + exact (IH b Hrest Hpeel).
    + destruct (andb (Nat.eqb (c_role c) 1) (Z.eqb (cell_disp ax c) 1%Z)) eqn:Epos;
        [injection Hpeel as <- | discriminate].
      assert (Eneg : is_neg_b c = false).
      { destruct (is_neg_b c) eqn:En; [| reflexivity].
        destruct (H_cell_neg_inv c Hc En) as [_ [_ [_ [_ [_ [_ [_ Hdisp]]]]]]].
        apply andb_true_iff in Epos as [_ Ed]; apply Z.eqb_eq in Ed.
        unfold cell_disp in Ed; destruct Hdisp as [[Eds Edt] | [Eds Edt]];
          rewrite Eds, Edt in Ed; destruct (Nat.eqb ax 2), (Nat.eqb ax 4); discriminate. }
      rewrite Eneg.
      rewrite peel_pos_prepend.
      rewrite <- (same_header_is_seal _ _ (same_header_with_args _ _)),
              <- (same_header_disp _ _ _ (same_header_with_args _ _)).
      cbn [with_args c_role]; rewrite Es, Epos; reflexivity.
Qed.

(** Tait-Martin-Lof Triangle Theorem *)
Theorem pstep_compl t u :
  pstep t u -> pstep u (compl t).
Proof.
  intros H; induction H as
    [ hd Hc
    | c c' m m' Hc Hsub Hhdr Hargs IHargs Hm IHm
    | c m m' Hc Hs Hsub Hm IHm
    | c p p' m m' b' Hc Hneg Hsub Eargs Hp IHp Hm IHm Hp1 Hp2 ]
    using pstep_ind_full.
  - cbn [compl]; apply ps_head, Hc.
  - rewrite compl_prepend; cbn zeta.
    pose proof (Forall2_length_eq Hargs) as Hlen.
    pose proof (H_cell_same_header c c' Hhdr Hlen) as Hcc'.
    pose proof Hc as Hc_orig; rewrite Hcc' in Hc.
    pose proof (cell_subsort_ok_pstep c c' m m' Hhdr Hsub Hargs Hm) as Hsub'.
    assert (Hargs_compl : Forall2 pstep (c_args c') (map compl (c_args c))).
    { clear IHm Hargs Hlen; induction IHargs as [|x y xs' ys' Hxy Hrest IH]; simpl; [constructor |].
      constructor; [exact Hxy | exact IH]. }
    destruct (is_seal_b c) eqn:Es.
    + assert (Es' : is_seal_b c' = true) by (rewrite <- (same_header_is_seal c c' Hhdr); exact Es).
      exact (ps_seal_out c' m' (compl m) Hc Es' Hsub' IHm).
    + destruct (is_neg_b c) eqn:Eneg.
      * destruct (peel_pos (neg_axis c) m) as [b |] eqn:Epm.
        -- destruct (H_cell_neg_inv c Hc_orig Eneg)
             as [_ [_ [_ [_ [_ [_ [Hlen1 _]]]]]]].
           destruct (c_args c) as [|p0 [|? ?]] eqn:Ec_args;
             [discriminate | | simpl in Hlen1; discriminate].
           try rewrite Ec_args in Hargs; try rewrite Ec_args in Hargs_compl.
           destruct (Forall2_sing_inv p0 (c_args c') Hargs) as [p0' [Ec'_args Hp0]].
           rewrite Ec'_args in Hargs_compl.
           inversion Hargs_compl; subst.
           simpl.
           pose proof (proj1 (pstep_wf_struct m m' Hm)) as Hws_m.
           rewrite (peel_pos_compl (neg_axis c) m b Hws_m Epm).
           destruct (pstep_peel_pos (neg_axis c) m m' b Hm Epm) as [b' [Epm' _]].
           pose proof (same_header_is_neg c c' Hhdr) as Eneg'.
           pose proof (same_header_neg_axis c c' Hhdr) as Eax'.
           rewrite Eax' in Epm' |- *.
           eapply ps_beta with (p := p0') (p' := compl p0) (m' := compl m) (b' := compl b).
           ++ exact Hc.
           ++ congruence.
           ++ exact Hsub'.
           ++ exact Ec'_args.
           ++ assumption.
           ++ exact IHm.
           ++ rewrite Epm'; discriminate.
           ++ rewrite <- Eax'; exact (peel_pos_compl (neg_axis c) m b Hws_m Epm).
        -- apply ps_cell; [exact Hc | exact Hsub' | | exact Hargs_compl | exact IHm].
           eapply same_header_trans; [exact (same_header_sym c c' Hhdr) | apply same_header_with_args].
      * apply ps_cell; [exact Hc | exact Hsub' | | exact Hargs_compl | exact IHm].
        eapply same_header_trans; [exact (same_header_sym c c' Hhdr) | apply same_header_with_args].
  - rewrite compl_prepend; cbn zeta; rewrite Hs; exact IHm.
  - rewrite compl_prepend; cbn zeta.
    destruct (H_cell_neg_inv c Hc Hneg) as [Es [_ [_ [_ [_ [_ [_ Hdisp]]]]]]].
    rewrite Es, Hneg, Eargs; simpl.
    destruct (peel_pos (neg_axis c) m) as [b |] eqn:Epm; [| contradiction].
    pose proof (proj1 (pstep_wf_struct m m' Hm)) as Hws_m.
    pose proof (peel_pos_compl (neg_axis c) m b Hws_m Epm) as Ecompl_m.
    rewrite Ecompl_m.
    destruct (pstep_peel_pos (neg_axis c) m' (compl m) b' IHm Hp2) as [b2 [Eb2 Hb']].
    rewrite Ecompl_m in Eb2; injection Eb2 as <-.
    destruct Hsub as [_ [Hargs_ok _]]; rewrite Eargs in Hargs_ok.
    inversion Hargs_ok as [| ? ? [mp [np Hp_sc]] _]; subst.
    destruct Hdisp as [[Eds Edt] | [Eds Edt]];
      unfold neg_axis in *; rewrite Eds in *; simpl in *.
    + pose proof (pstep_H_scoped p p' Hp 1 1 mp 1 np Hp_sc) as Hp'_sc.
      apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in Hp'_sc.
      exact (pstep_sub_2 p' (compl p) mp 0 b' (compl b) Hp'_sc IHp Hb').
    + assert (Hwp' : wf_raw p')
        by (exists mp, np; exact (pstep_H_scoped p p' Hp 0 1 mp 1 np Hp_sc)).
      exact (pstep_sub_4 p' (compl p) 0 b' (compl b) Hwp' IHp Hb').
Qed.

Corollary pstep_diamond t u v :
  pstep t u -> pstep t v -> exists w, pstep u w /\ pstep v w.
Proof.
  intros Hu Hv; exists (compl t); split; [apply pstep_compl, Hu | apply pstep_compl, Hv].
Qed.

Lemma msteps_trans t u v : msteps t u -> msteps u v -> msteps t v.
Proof.
  induction 1 as [t | t x u H1 H2 IH]; intros Huv; [exact Huv | eapply ms_step; eauto].
Qed.

Lemma msteps_one t u : pstep t u -> msteps t u.
Proof. intros H; eapply ms_step; [exact H | apply ms_refl]. Qed.

Lemma msteps_strip t u v :
  pstep t u -> msteps t v -> exists w, msteps u w /\ msteps v w.
Proof.
  intros Htu Htv; revert u Htu; induction Htv as [t | t x v Htx Hxv IH]; intros u Htu.
  - exists u; split; [apply ms_refl | exact (msteps_one t u Htu)].
  - destruct (pstep_diamond t x u Htx Htu) as [y [Hxy Huy]].
    destruct (IH y Hxy) as [w [Hyw Hvw]].
    exists w; split; [eapply ms_step; [exact Huy | exact Hyw] | exact Hvw].
Qed.

(** Church-Rosser Confluence of [msteps] *)
Theorem msteps_confluence t u v :
  msteps t u -> msteps t v -> exists w, msteps u w /\ msteps v w.
Proof.
  intros Htu; revert v; induction Htu as [t | t x u Htx Hxu IH]; intros v Htv.
  - exists v; split; [exact Htv | apply ms_refl].
  - destruct (msteps_strip t x v Htx Htv) as [y [Hxy Hvy]].
    destruct (IH y Hxy) as [w [Huw Hyw]].
    exists w; split; [exact Huw | exact (msteps_trans v y w Hvy Hyw)].
Qed.

(** Equivalence Relation Properties of [Conv] *)

Lemma conv_refl t : wf_raw t -> Conv t t.
Proof.
  intros Hw; split; [exact Hw | split; [exact Hw | exists t; repeat split; [exact Hw | apply ms_refl | apply ms_refl]]].
Qed.

Lemma conv_sym t1 t2 : Conv t1 t2 -> Conv t2 t1.
Proof.
  intros [Hw1 [Hw2 [w [Hww [H1 H2]]]]]; repeat split; auto; exists w; auto.
Qed.

Theorem conv_trans t1 t2 t3 :
  Conv t1 t2 -> Conv t2 t3 -> Conv t1 t3.
Proof.
  intros [Hw1 [Hw2 [w12 [Hww12 [H1w12 H2w12]]]]]
         [_   [Hw3 [w23 [Hww23 [H2w23 H3w23]]]]].
  destruct (msteps_confluence t2 w12 w23 H2w12 H2w23) as [w [Hw12w Hw23w]].
  pose proof (msteps_wf_raw w12 w Hw12w Hww12) as Hww.
  split; [exact Hw1 | split; [exact Hw3 |]].
  exists w; split; [exact Hww | split].
  - exact (msteps_trans t1 w12 w H1w12 Hw12w).
  - exact (msteps_trans t3 w23 w H3w23 Hw23w).
Qed.

(** ** 6. Universe and Pi Normal-Form Inversions, Disjointness, and Injectivity *)

Lemma pstep_leaf_inv hd u :
  pstep (Node [] hd) u -> u = Node [] hd.
Proof.
  inversion 1; [reflexivity | destruct m; discriminate].
Qed.

Lemma msteps_leaf_inv hd u :
  msteps (Node [] hd) u -> u = Node [] hd.
Proof.
  remember (Node [] hd) as t; intros H; induction H as [x | x y z H1 H2 IH]; [reflexivity |].
  subst x; apply pstep_leaf_inv in H1; transitivity y; [exact (IH H1) | exact H1].
Qed.

Theorem conv_univ_inj s1 s2 :
  Conv (tm_univ s1) (tm_univ s2) -> c_univ s1 = c_univ s2.
Proof.
  intros [_ [_ [w [_ [H1 H2]]]]].
  apply msteps_leaf_inv in H1; apply msteps_leaf_inv in H2.
  subst w; injection H2 as Ea Ei Eo; unfold c_univ; now rewrite Ea, Ei, Eo.
Qed.

Corollary conv_ord_univ_disjoint t1 off1 t2 off2 :
  (t1 <> t2 \/ off1 <> off2) ->
  ~ Conv (tm_univ (c_ord t1 off1)) (tm_univ (c_ord t2 off2)).
Proof.
  intros Hneq Hc; apply conv_univ_inj in Hc.
  unfold c_univ, c_ord in Hc; simpl in Hc; injection Hc as Et Eoff; lia.
Qed.

Lemma pstep_pi_inv c B u :
  c_role c = 2 ->
  pstep (c |> B) u ->
  exists c' B',
    u = (c' |> B') /\
    same_header c c' /\
    Forall2 pstep (c_args c) (c_args c') /\
    pstep B B'.
Proof.
  intros Er H; inversion H as
    [ hd Hc Heq
    | c0 c' m m' out Hc Hsub Hhdr Hargs Hm Ho Heq ].
  - destruct B; discriminate.
  - apply prepend_cell_inj in Heq as [<- <-].
    destruct Ho as [-> | [[Hs ->] | [Hneg _]]].
    + exists c', m'; split; [reflexivity | split; [exact Hhdr | split; assumption]].
    + destruct (H_cell_seal_inv _ Hc Hs) as [Er1 _]; congruence.
    + destruct (H_cell_neg_inv _ Hc Hneg) as [_ [Er1 _]]; congruence.
Qed.

Fixpoint Forall2_msteps (xs ys : list tm) : Prop :=
  match xs, ys with
  | [], [] => True
  | x :: xs', y :: ys' => msteps x y /\ Forall2_msteps xs' ys'
  | _, _ => False
  end.

Lemma Forall2_msteps_refl xs : Forall2_msteps xs xs.
Proof. induction xs; simpl; [exact I | split; [apply ms_refl | assumption]]. Qed.

Lemma Forall2_pstep_msteps xs ys zs :
  Forall2 pstep xs ys -> Forall2_msteps ys zs -> Forall2_msteps xs zs.
Proof.
  intros H; revert zs; induction H as [|x y xs' ys' Hxy Hrest IH]; intros zs Hzs.
  - destruct zs; simpl in *; assumption.
  - destruct zs as [|z zs']; [contradiction |].
    destruct Hzs as [Hyz Hzs']; simpl; split; [eapply ms_step; eauto | exact (IH zs' Hzs')].
Qed.

Lemma msteps_pi_inv c B u :
  c_role c = 2 ->
  msteps (c |> B) u ->
  exists c' B',
    u = (c' |> B') /\
    same_header c c' /\
    Forall2_msteps (c_args c) (c_args c') /\
    msteps B B'.
Proof.
  intros Er H; remember (c |> B) as t; revert c B Er Heqt.
  induction H as [x | x y z Hxy Hyz IH]; intros c B Er ->.
  - exists c, B; split; [reflexivity | split; [apply same_header_refl | split; [apply Forall2_msteps_refl | apply ms_refl]]].
  - destruct (pstep_pi_inv c B y Er Hxy) as [c1 [B1 [-> [Hhdr1 [Hargs1 HB1]]]]].
    assert (Er1 : c_role c1 = 2) by (destruct Hhdr1; congruence).
    destruct (IH c1 B1 Er1 eq_refl) as [c2 [B2 [-> [Hhdr2 [Hargs2 HB2]]]]].
    exists c2, B2; split; [reflexivity | split; [| split]].
    + exact (same_header_trans c c1 c2 Hhdr1 Hhdr2).
    + exact (Forall2_pstep_msteps _ _ _ Hargs1 Hargs2).
    + eapply ms_step; [exact HB1 | exact HB2].
Qed.

Theorem conv_univ_pi_disjoint s c B :
  c_role c = 2 ->
  ~ Conv (tm_univ s) (c |> B).
Proof.
  intros Er [_ [_ [w [_ [Hu Hpi]]]]].
  apply msteps_leaf_inv in Hu; subst w.
  destruct (msteps_pi_inv c B (tm_univ s) Er Hpi) as [c' [B' [Heq _]]].
  destruct B'; discriminate.
Qed.

Theorem conv_decl_pi_inj A1 B1 A2 B2 :
  Conv (cell_decl 2 A1 |> B1) (cell_decl 2 A2 |> B2) ->
  Conv A1 A2 /\ Conv B1 B2.
Proof.
  intros [[m1 [n1 Hw1]] [[m2 [n2 Hw2]] [w [[mw [nw Hww]] [H1 H2]]]]].
  destruct (msteps_pi_inv (cell_decl 2 A1) B1 w eq_refl H1) as [c1' [B1' [Ew1 [Hhdr1 [Ha1 Hb1]]]]].
  destruct (msteps_pi_inv (cell_decl 2 A2) B2 w eq_refl H2) as [c2' [B2' [Ew2 [Hhdr2 [Ha2 Hb2]]]]].
  subst w; apply prepend_cell_inj in Ew2 as [<- <-].
  rewrite H_scoped_prepend in Hw1, Hw2, Hww; simpl in Hw1, Hw2, Hww.
  destruct (c_args c1') as [|Aw [|? ?]]; [contradiction | | destruct Ha1 as [_ F]; contradiction].
  destruct Ha1 as [HA1 _]; destruct Ha2 as [HA2 _]; simpl in Hww.
  destruct Hhdr1 as [Er [Ek1 [Ek2 [Ek3 [Ek4 [Eds [Edt Elim]]]]]]].
  rewrite <- Ek1, <- Ek2, <- Ek3, <- Ek4, <- Eds, <- Edt in Hww.
  cbn [cell_decl c_k1 c_k2 c_k3 c_k4 c_ds c_dt] in Hww.
  simpl in Hww; repeat rewrite Nat.add_0_r in Hw1, Hw2, Hww.
  change (PosDef.Pos.to_nat 1) with 1 in Hw1, Hw2, Hww.
  assert (HwA1 : wf_raw A1) by (exists m1, n1; lia).
  assert (HwA2 : wf_raw A2) by (exists m2, n2; lia).
  assert (HwAw : wf_raw Aw) by (exists mw, nw; lia).
  assert (HwB1 : wf_raw B1) by (exists m1, (n1 + 1); lia).
  assert (HwB2 : wf_raw B2) by (exists m2, (n2 + 1); lia).
  assert (HwB1' : wf_raw B1')
    by (exists mw, (nw + 1); lia).
  split.
  - split; [exact HwA1 | split; [exact HwA2 | exists Aw; auto]].
  - split; [exact HwB1 | split; [exact HwB2 | exists B1'; auto]].
Qed.
