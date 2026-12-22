(** * Native edit proof. Reference computations are imported here, never by
    the standalone algebraic kernel. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Internal.TapeConfluence AlgebraicKernel Internal.TapeEncoding Internal.EncodingEquivalence.
From VTape Require Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).
Module N := AlgebraicKernel.
Module B := ReductionBridge.

Definition Agrees (out : option tm) (ref : option O.tm) : Prop :=
  (forall u, out = Some u -> ref = Some (erase u)) /\
  (forall v, ref = Some v -> wf_struct v -> exists u, out = Some u /\ erase u = v).
Lemma agrees_checked out ref :
  Agrees out ref ->
  checked out = bind_opt ref import_checked.
Proof.
  intros [Hs Hc]. destruct out as [u|] eqn:E, ref as [v|] eqn:F.
  - specialize (Hs u eq_refl); inversion Hs; subst v.
    unfold checked, bind_opt, import_checked.
    destruct (structuralb u) eqn:Hu, (legacy_structuralb (erase u)) eqn:Hv.
    + now rewrite read_erase.
    + apply structural_equiv in Hu; apply legacy_structuralb_spec in Hu; congruence.
    + apply legacy_structuralb_spec in Hv; apply structural_equiv in Hv; congruence.
    + reflexivity.
  - specialize (Hs u eq_refl); discriminate.
  - simpl; unfold import_checked; destruct (legacy_structuralb v) eqn:Ec; [|reflexivity].
    apply legacy_structuralb_spec in Ec; destruct (Hc v eq_refl Ec) as [u [D _]]; discriminate.
  - reflexivity.
Qed.

Lemma map_opt_sound f g xs ys :
  Forall (fun t => forall u, f t = Some u -> g (erase t) = Some (erase u)) xs ->
  map_opt f xs = Some ys ->
  map_opt g (map erase xs) = Some (map erase ys).
Proof.
  intros H; revert ys; induction H as [|x xs Hx Hxs IH]; intros ys E.
  - simpl in E; inversion E; reflexivity.
  - simpl in E; destruct (f x) as [u|] eqn:Eu; [|discriminate].
    simpl in E; destruct (map_opt f xs) as [us|] eqn:Es; [|discriminate].
    inversion E; subst ys; simpl.
    rewrite (Hx u eq_refl), (IH us eq_refl); reflexivity.
Qed.
Lemma map_opt_complete f g xs ys :
  Forall (fun t => forall v, g (erase t) = Some v -> wf_struct v ->
                   exists u, f t = Some u /\ erase u = v) xs ->
  map_opt g (map erase xs) = Some ys -> Forall wf_struct ys ->
  exists us, map_opt f xs = Some us /\ map erase us = ys.
Proof.
  intros H; revert ys; induction H as [|x xs Hx Hxs IH]; intros ys E Hy.
  - simpl in E; inversion E; subst; exists []; auto.
  - simpl in E; destruct (g (erase x)) as [v|] eqn:Ev; [|discriminate].
    simpl in E; destruct (map_opt g (map erase xs)) as [vs|] eqn:Es; [|discriminate].
    inversion E; subst ys; inversion Hy as [|? ? Hv Hvs]; subst.
    destruct (Hx v eq_refl Hv) as [u [Eu Hu]].
    destruct (IH vs eq_refl Hvs) as [us [Eus Hus]].
    exists (u::us); split; simpl; [now rewrite Eu,Eus|now rewrite Hu,Hus].
Qed.

Section GenericEdit.
  Context {K : Type}.
  Variable advance : Shape -> K -> option K.
  Variable leaf : K -> Coord -> option tm.
  Variable ref : K -> O.tm -> option O.tm.
  Hypothesis Hleaf : forall k hd, Agrees (leaf k hd) (ref k (O.Node [] (erase_coord hd))).
  Hypothesis Hcons : forall k c m,
    ref k (erase (c |>> m)) =
    bind_opt (map_opt (ref k) (map erase (args c))) (fun ys =>
      let c' := erase_header (shape c) ys in
      match advance (shape c) k with
      | None => Some (O.prepend_cell c' (erase m))
      | Some k' => option_map (O.prepend_cell c') (ref k' (erase m))
      end).

  Theorem edit_agrees t k : Agrees (edit advance leaf k t) (ref k (erase t)).
  Proof.
    revert k; induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind; intro k.
    - apply Hleaf.
    - rewrite edit_prepend, Hcons. split.
      + intros u H.
        destruct (map_opt (edit advance leaf k) (args c)) as [us|] eqn:Eu; [|discriminate].
        assert (E : map_opt (ref k) (map erase (args c)) = Some (map erase us)).
        { eapply map_opt_sound; [|exact Eu]. eapply Forall_impl; [|exact IHargs].
          intros x Hx; exact (proj1 (Hx k)). }
        rewrite E; destruct (advance (shape c) k) as [k'|]; simpl in H |- *.
        * destruct (edit advance leaf k' m) as [m'|] eqn:Em; [|discriminate].
          inversion H; subst u. rewrite (proj1 (IHm k') m' Em), erase_prepend; reflexivity.
        * inversion H; subst u; rewrite erase_prepend; reflexivity.
      + intros v H Hv.
        destruct (map_opt (ref k) (map erase (args c))) as [vs|] eqn:Ev; [|discriminate].
        destruct (advance (shape c) k) as [k'|]; simpl in H.
        * destruct (ref k' (erase m)) as [w|] eqn:Ew; [|discriminate].
          inversion H; subst v. apply wf_struct_prepend in Hv as [_ [Hvs Hw]].
          change (Forall wf_struct vs) in Hvs.
          destruct (map_opt_complete (edit advance leaf k) (ref k) (args c) vs) as [us [Eu Evs]].
          { eapply Forall_impl; [|exact IHargs]; intros x Hx; exact (proj2 (Hx k)). }
          { exact Ev. } { exact Hvs. }
          destruct (proj2 (IHm k') w Ew Hw) as [m' [Em Emw]].
          exists (with_args us c |>> m'); split.
          -- now rewrite Eu,Em.
          -- rewrite erase_prepend; cbn [shape args with_args]; now rewrite Evs,Emw.
        * inversion H; subst v. apply wf_struct_prepend in Hv as [_ [Hvs Hm]].
          change (Forall wf_struct vs) in Hvs.
          destruct (map_opt_complete (edit advance leaf k) (ref k) (args c) vs) as [us [Eu Evs]].
          { eapply Forall_impl; [|exact IHargs]; intros x Hx; exact (proj2 (Hx k)). }
          { exact Ev. } { exact Hvs. }
          exists (with_args us c |>> m); split.
          -- now rewrite Eu.
          -- rewrite erase_prepend; cbn [shape args with_args]; now rewrite Evs.
  Qed.
End GenericEdit.

Lemma map_opt_some {A B} (f : A -> B) xs :
  map_opt (fun x => Some (f x)) xs = Some (map f xs).
Proof. induction xs; simpl; auto; now rewrite IHxs. Qed.

Lemma splice_coord_sound hd p u :
  splice_coord hd p = Some u -> erase_coord u = O.splice_coord (erase_coord hd) (erase_coord p).
Proof.
  destruct hd as [b s|v], p as [b' t|w]; simpl.
  - destruct b,b'; try discriminate; intro H; inversion H; subst u;
    destruct s as [[ns|[xs|is]] so], t as [[n|[x|i]] to]; simpl;
    unfold erase_coord, stage_atom, O.splice_coord, O.c_ord, O.c_fstg, O.c_bstg, O.c_univ;
    reflexivity.
  - destruct b; [|discriminate]. destruct (Nat.eqb (offset s) 0) eqn:E; [|discriminate].
    apply Nat.eqb_eq in E. intro H; inversion H; subst u.
    destruct s as [[n|[x|i]] so]; simpl in E; subst so; destruct w; reflexivity.
  - intro H; inversion H; subst u. destruct v as [vx|vi], b', t as [[n|[x|i]] to]; unfold erase_coord,stage_atom,O.splice_coord,O.c_ftm,O.c_btm,O.c_univ,O.c_ord,O.c_fstg,O.c_bstg; simpl; rewrite Nat.add_0_r; reflexivity.
  - intro H; inversion H; subst u. destruct v,w; reflexivity.
Qed.

Lemma splice_coord_none_invalid hd p :
  splice_coord hd p = None -> O.H_coord (O.splice_coord (erase_coord hd) (erase_coord p)) <> 0.
Proof.
  destruct hd as [[] s|v], p as [[] t|w]; simpl; try discriminate.
  - destruct (Nat.eqb (offset s) 0) eqn:E; [discriminate|].
    intros _ H.
    destruct s as [[n|[x|i]] so], w;
      pose proof (H_coord_tm_axes _ H eq_refl) as [_ Ho]; simpl in E,Ho; apply Nat.eqb_neq in E; lia.
  - intros _ H.
    destruct t as [[n|[x|i]] to], s as [[n'|[x'|i']] so];
      pose proof (H_coord_tm_axes _ H eq_refl) as [Ha _]; simpl in Ha; intuition discriminate.
  - intros _ H.
    destruct s as [[n|[x|i]] so], w;
      pose proof (H_coord_sort_inv _ H) as Hs; simpl in Hs; intuition discriminate.
Qed.
Lemma wf_struct_head cs hd : wf_struct (O.Node cs hd) -> O.H_coord hd = 0.
Proof.
  induction cs as [|c cs IH]; [exact (fun H => H)|].
  intros H; change (wf_struct (O.prepend_cell c (O.Node cs hd))) in H; apply wf_struct_prepend in H as [_ [_ H]]; now apply IH.
Qed.

Lemma splice_agrees hd p :
  Agrees (splice hd p) (Some (O.splice_tm (erase_coord hd) (erase p))).
Proof.
  destruct p as [cs h]; unfold splice.
  destruct (splice_coord hd h) eqn:E.
  - pose proof (splice_coord_sound _ _ _ E) as H.
    assert (E' : erase (Node cs c) = O.splice_tm (erase_coord hd) (erase (Node cs h))).
    { cbn [erase O.splice_tm]; now rewrite H. }
    split.
    + intros u Hu; simpl in Hu; inversion Hu; subst; now rewrite E'.
    + intros v Hv Hwf; inversion Hv; subst; exists (Node cs c); auto.
  - split.
    + discriminate.
    + intros v Hv Hwf; inversion Hv; subst.
      cbn [erase O.splice_tm] in Hwf.
      exfalso; apply (splice_coord_none_invalid hd h E), (wf_struct_head _ _ Hwf).
Qed.

Lemma nat_Z_leb x y : Z.leb (Z.of_nat x) (Z.of_nat y) = Nat.leb x y.
Proof. destruct (Nat.leb x y) eqn:E; [apply Nat.leb_le in E; apply Z.leb_le|apply Nat.leb_gt in E; apply Z.leb_gt]; lia. Qed.
Lemma nat_Z_ltb x y : Z.ltb (Z.of_nat x) (Z.of_nat y) = Nat.ltb x y.
Proof. destruct (Nat.ltb x y) eqn:E; [apply Nat.ltb_lt in E; apply Z.ltb_lt|apply Nat.ltb_ge in E; apply Z.ltb_ge]; lia. Qed.
Lemma nat_Z_eqb x y : Z.eqb (Z.of_nat x) (Z.of_nat y) = Nat.eqb x y.
Proof. destruct (Nat.eqb x y) eqn:E; [apply Nat.eqb_eq in E; apply Z.eqb_eq|apply Nat.eqb_neq in E; apply Z.eqb_neq]; lia. Qed.

Lemma unlift_leaf_agrees a k hd :
  Agrees (unlift_leaf a k hd) (O.unlift (axis_num a) k (O.Node [] (erase_coord hd))).
Proof.
  assert (E : option_map erase (unlift_leaf a k hd) =
      O.unlift (axis_num a) k (O.Node [] (erase_coord hd))).
  { destruct a, hd as [[] [[n|[[z]|i]] off]|[[z]|i]];
    unfold unlift_leaf, local_index, axis_num, erase_coord, stage_atom,
      O.c_ord,O.c_fstg,O.c_bstg,O.c_univ,O.c_ftm,O.c_btm;
    cbn [O.unlift base offset Nat.eqb O.co_axis O.co_index O.co_sort O.co_offset];
    try reflexivity.
    all: unfold erase_coord,stage_atom,O.c_bstg,O.c_btm,O.c_univ;
      simpl; rewrite nat_Z_ltb, nat_Z_eqb;
      destruct (Nat.ltb i k) eqn:El; [reflexivity|];
      destruct (Nat.eqb i k) eqn:Ee; [reflexivity|].
    all: unfold set_local_index; simpl; unfold erase_coord,stage_atom,O.c_bstg,O.c_btm,O.c_univ;
      simpl; rewrite Nat2Z.inj_sub by (apply Nat.ltb_ge in El; apply Nat.eqb_neq in Ee; lia); reflexivity. }
  rewrite <- E; destruct (unlift_leaf a k hd); simpl; split; intros; try discriminate.
  - congruence.
  - exists t; inversion H; auto.
Qed.

Lemma unlift_cons a : forall k c m,
  O.unlift (axis_num a) k (erase (c |>> m)) =
  bind_opt (map_opt (O.unlift (axis_num a) k) (map erase (args c))) (fun ys =>
    let c' := erase_header (shape c) ys in
    match advance_local a (shape c) k with
    | None => Some (O.prepend_cell c' (erase m))
    | Some k' => option_map (O.prepend_cell c') (O.unlift (axis_num a) k' (erase m))
    end).
Proof.
  intros k c m; rewrite erase_prepend, unlift_prepend.
  cbn [O.c_args erase_header].
  assert (E : (fix go_list (ts : list O.tm) : option (list O.tm) :=
    match ts with [] => Some [] | u::us =>
      match O.unlift (axis_num a) k u, go_list us with
      | Some u', Some us' => Some (u'::us') | _,_ => None end end)
     (map erase (args c)) = map_opt (O.unlift (axis_num a) k) (map erase (args c))).
  { induction (map erase (args c)); simpl; [reflexivity|rewrite IHl; destruct (O.unlift (axis_num a) k a0); reflexivity]. }
  rewrite E. destruct (map_opt (O.unlift (axis_num a) k) (map erase (args c))); [|reflexivity].
  rewrite B.header_mask, B.header_delta.
  unfold advance_local; destruct (keep (shape_action (shape c)) (Local a)); reflexivity.
Qed.

Theorem unlift_reference a k t :
  N.unlift a k t = B.unlift a k t.
Proof.
  unfold N.unlift,N.unlift_raw,B.unlift.
  apply agrees_checked, edit_agrees; [apply unlift_leaf_agrees|apply unlift_cons].
Qed.

Lemma agrees_some u : Agrees (Some u) (Some (erase u)).
Proof. split; intros; [congruence|exists u; inversion H; auto]. Qed.
Lemma lift_image_erase a p k :
  erase (lift_image a p k) =
  match a with Stage => O.lift 2 (fst k) 0 (erase p)
             | Term => O.lift 2 (fst k) 0 (O.lift 4 (snd k) 0 (erase p))
  end.
Proof.
  destruct a; unfold lift_image.
  - exact (B.lift_erase p Stage (fst k) 0).
  - change (erase (B.lift Stage (fst k) 0 (B.lift Term (snd k) 0 p)) =
      O.lift 2 (fst k) 0 (O.lift 4 (snd k) 0 (erase p))).
    rewrite !B.lift_erase; reflexivity.
Qed.

Lemma sub_leaf_agrees a p k hd :
  Agrees (sub_leaf a p k hd)
    (Some (O.sub_at (axis_num a) (erase p) (fst k) (snd k) (O.Node [] (erase_coord hd)))).
Proof.
  destruct a, hd as [[] [[n|[[z]|i]] off]|[[z]|i]];
    unfold sub_leaf, local_index, selected_depth, axis_num;
    cbn [O.sub_at Nat.eqb];
    cbn [erase_coord stage_atom base offset O.c_ord O.c_fstg O.c_bstg O.c_univ O.c_ftm O.c_btm
         O.co_axis O.co_index O.co_sort O.co_offset];
    try apply agrees_some.
  all: try (unfold erase_coord, stage_atom, O.c_bstg, O.c_btm, O.c_univ; simpl).
  all: try rewrite nat_Z_ltb; try rewrite nat_Z_eqb.
  all: match goal with |- context [Nat.ltb ?idx ?cut] => destruct (Nat.ltb idx cut) eqn:El end;
    [apply agrees_some|].
  all: match goal with |- context [Nat.eqb ?idx ?cut] => destruct (Nat.eqb idx cut) eqn:Ee end.
  all: try (pose proof (splice_agrees
        (StageCoord Atom (mkStage (StageVar (BVar i)) off))
        (lift_image Stage p k)) as H;
      rewrite lift_image_erase in H; exact H).
  all: try (pose proof (splice_agrees
        (StageCoord Universe (mkStage (StageVar (BVar i)) off))
        (lift_image Stage p k)) as H;
      rewrite lift_image_erase in H; exact H).
  all: try (pose proof (splice_agrees (TermCoord (BVar i)) (lift_image Term p k)) as H;
      rewrite lift_image_erase in H; exact H).
  all: try (unfold set_local_index; simpl; replace (Z.of_nat i - 1)%Z with (Z.of_nat (i-1))
      by (rewrite Nat2Z.inj_sub; [reflexivity|apply Nat.ltb_ge in El; apply Nat.eqb_neq in Ee; lia]);
      apply agrees_some).
  all: try (apply agrees_some).
Qed.

Lemma sub_cons a p : forall k c m,
  Some (O.sub_at (axis_num a) (erase p) (fst k) (snd k) (erase (c |>> m))) =
  bind_opt (map_opt (fun t => Some (O.sub_at (axis_num a) (erase p) (fst k) (snd k) t))
                 (map erase (args c))) (fun ys =>
    let c' := erase_header (shape c) ys in
    match advance_sub a (shape c) k with
    | None => Some (O.prepend_cell c' (erase m))
    | Some k' => option_map (O.prepend_cell c')
         (Some (O.sub_at (axis_num a) (erase p) (fst k') (snd k') (erase m)))
    end).
Proof.
  intros [d2 d4] c m; rewrite erase_prepend, sub_at_prepend, map_opt_some.
  rewrite B.header_mask. unfold advance_sub.
  destruct (keep (shape_action (shape c)) (Local a)); [|reflexivity].
  cbn [bind_opt option_map fst snd O.c_args O.with_args erase_header].
  pose proof (B.scope_axis_transition (shape c) (depth4 0 d2 0 d4)) as [_ [E2 [_ E4]]].
  rewrite E2,E4; reflexivity.
Qed.

Theorem sub_at_reference a p d2 d4 t :
  N.sub_at a p d2 d4 t = B.sub_at a p d2 d4 t.
Proof.
  unfold N.sub_at, N.sub_at_raw, B.sub_at.
  change (checked (edit (advance_sub a) (sub_leaf a p) (d2,d4) t) =
          bind_opt (Some (O.sub_at (axis_num a) (erase p) d2 d4 (erase t))) import_checked).
  apply agrees_checked.
  eapply (edit_agrees (advance_sub a) (sub_leaf a p)
    (fun k t => Some (O.sub_at (axis_num a) (erase p) (fst k) (snd k) t)));
    [apply sub_leaf_agrees|apply sub_cons].
Qed.
Theorem sub_reference a p k t : N.sub a p k t = B.sub a p k t.
Proof. unfold N.sub,B.sub; apply sub_at_reference. Qed.

Definition free_axis_num a := match a with Stage => 1 | Term => 3 end.
Definition rho_ref (rho : D -> tm) (x : O.D) := erase (rho (read_D x)).
Lemma free_leaf_agrees a rho (k : unit) hd :
  Agrees (free_leaf a rho k hd)
    (Some (O.subst_free (free_axis_num a) (rho_ref rho) (O.Node [] (erase_coord hd)))).
Proof.
  destruct a, hd as [[] [[n|[x|i]] off]|[x|i]];
    unfold free_leaf,free_coord,free_axis_num; cbn [O.subst_free];
    cbn [erase_coord stage_atom base offset O.c_ord O.c_fstg O.c_bstg O.c_univ O.c_ftm O.c_btm
      O.co_axis O.co_index O.co_sort O.co_offset Nat.eqb];
    try apply agrees_some.
  all: unfold rho_ref; try rewrite read_erase_D.
  all: try (apply splice_agrees).
  all: destruct x; apply splice_agrees.
Qed.
Lemma free_prepend ax rho c m :
  O.subst_free ax rho (O.prepend_cell c m) =
  O.prepend_cell (O.with_args (map (O.subst_free ax rho) (O.c_args c)) c)
    (if Nat.eqb (O.cell_mask ax c) 0 then m else O.subst_free ax rho m).
Proof.
  destruct m; cbn [O.prepend_cell O.subst_free].
  destruct (Nat.eqb (O.cell_mask ax c) 0); reflexivity.
Qed.
Lemma free_cons a rho : forall k c m,
  Some (O.subst_free (free_axis_num a) (rho_ref rho) (erase (c |>> m))) =
  bind_opt (map_opt (fun t => Some (O.subst_free (free_axis_num a) (rho_ref rho) t))
                 (map erase (args c))) (fun ys =>
    let c' := erase_header (shape c) ys in
    match advance_free a (shape c) k with
    | None => Some (O.prepend_cell c' (erase m))
    | Some _ => Some (O.prepend_cell c' (O.subst_free (free_axis_num a) (rho_ref rho) (erase m)))
    end).
Proof.
  intros [] c m; rewrite erase_prepend, free_prepend, map_opt_some.
  assert (E : O.cell_mask (free_axis_num a) (erase_header (shape c) (map erase (args c))) =
      bit (keep (shape_action (shape c)) (Free a))).
  { destruct a; [rewrite cell_mask_1|rewrite cell_mask_3]; reflexivity. }
  rewrite E; unfold advance_free.
  destruct (keep (shape_action (shape c)) (Free a)); reflexivity.
Qed.
Theorem subst_free_reference a rho t : N.subst_free a rho t = B.subst_free a rho t.
Proof.
  unfold N.subst_free,N.subst_free_raw,B.subst_free.
  change (checked (edit (advance_free a) (free_leaf a rho) tt t) =
    bind_opt (Some (O.subst_free (free_axis_num a) (rho_ref rho) (erase t))) import_checked).
  apply agrees_checked.
  eapply (edit_agrees (advance_free a) (free_leaf a rho)
    (fun (_ : unit) t => Some (O.subst_free (free_axis_num a) (rho_ref rho) t)));
    [apply free_leaf_agrees|apply free_cons].
Qed.

Lemma sub_raw_agrees a p d2 d4 t :
  Agrees (N.sub_at_raw a p d2 d4 t)
         (Some (O.sub_at (axis_num a) (erase p) d2 d4 (erase t))).
Proof.
  unfold N.sub_at_raw.
  eapply (edit_agrees (advance_sub a) (sub_leaf a p)
    (fun k t => Some (O.sub_at (axis_num a) (erase p) (fst k) (snd k) t)));
    [apply sub_leaf_agrees|apply sub_cons].
Qed.
Lemma sub_raw_sound a p t u :
  N.sub_at_raw a p 0 0 t = Some u ->
  O.sub (axis_num a) (erase p) 0 (erase t) = erase u.
Proof.
  intro H; pose proof (proj1 (sub_raw_agrees a p 0 0 t) _ H) as E.
  injection E as E.
  destruct a; cbn [axis_num] in *; [rewrite sub_2_eq | rewrite sub_4_eq]; exact E.
Qed.

Lemma raw_beta_agrees a p b :
  Agrees (N.sub_at_raw a p 0 0 b) (Some (O.sub (axis_num a) (erase p) 0 (erase b))).
Proof. destruct a; cbn [axis_num]; [rewrite sub_2_eq|rewrite sub_4_eq]; apply sub_raw_agrees. Qed.
Lemma prepend_agrees c res v :
  Agrees res (Some v) ->
  Agrees (option_map (Algebraic.prepend c) res)
    (Some (O.prepend_cell (erase_header (shape c) (map erase (args c))) v)).
Proof.
  intros [Hs Hc]; split.
  - intros u Hu; destruct res as [r|]; [|discriminate].
    simpl in Hu; inversion Hu; subst u. specialize (Hs r eq_refl).
    injection Hs as E; rewrite E, erase_prepend; reflexivity.
  - intros w Hw Hwf; injection Hw as <-.
    apply wf_struct_prepend in Hwf as [_ [_ Hwf]].
    destruct (Hc v eq_refl Hwf) as [r [E Hr]].
    exists (c|>>r); rewrite E; simpl; split; [reflexivity|now rewrite erase_prepend,Hr].
Qed.

Definition beta_op (operational : bool) a p b next : option tm :=
  if operational then
    match next,p with
    | Node (sc::_) _, Node (sp::rest) hd =>
       match shape sc, shape sp with
       | Seal s, Seal t =>
           if seal_eqb s t then option_map (Algebraic.prepend (cell_seal s))
                         (sub_at_raw a (Node rest hd) 0 0 b)
           else sub_at_raw a p 0 0 b
       | _,_ => sub_at_raw a p 0 0 b
       end
    | _,_ => sub_at_raw a p 0 0 b
    end
  else sub_at_raw a p 0 0 b.
Definition ref_beta (operational : bool) ax p b next : O.tm :=
  if operational then
    match next,p with
    | O.Node (sc::_) _, O.Node (sp::rest) hd =>
      if O.is_seal_b sc && O.is_seal_b sp && O.mask_eqb sc sp then
        O.prepend_cell (O.cell_seal (O.c_k1 sc) (O.c_k2 sc) (O.c_k3 sc) (O.c_k4 sc))
                      (O.sub ax (O.Node rest hd) 0 b)
      else O.sub ax p 0 b
    | _,_ => O.sub ax p 0 b
    end
  else O.sub ax p 0 b.
Lemma mask_seal_eqb s t (xs ys : list O.tm) :
  O.mask_eqb (erase_header (Seal s) xs) (erase_header (Seal t) ys) = N.seal_eqb s t.
Proof. destruct s as [[p q]|],t as [[r u]|]; try destruct p,q; try destruct r,u; reflexivity. Qed.
Lemma erase_seal_mask s (xs : list O.tm) :
  O.cell_seal (O.c_k1 (erase_header (Seal s) xs)) (O.c_k2 (erase_header (Seal s) xs))
              (O.c_k3 (erase_header (Seal s) xs)) (O.c_k4 (erase_header (Seal s) xs)) =
  erase_header (Seal s) ([] : list O.tm).
Proof. destruct s as [[p q]|]; try destruct p,q; reflexivity. Qed.
Lemma beta_op_agrees operational a p b next :
  Agrees (beta_op operational a p b next)
    (Some (ref_beta operational (axis_num a) (erase p) (erase b) (erase next))).
Proof.
  destruct operational; [|apply raw_beta_agrees].
  destruct next as [[|[sc ac] cs] hc], p as [[|[sp ap] ps] hp]; try apply raw_beta_agrees.
  change (Agrees (beta_op true a (mkCell sp ap |>> Node ps hp) b (mkCell sc ac |>> Node cs hc))
    (Some (ref_beta true (axis_num a) (erase (mkCell sp ap |>> Node ps hp))
      (erase b) (erase (mkCell sc ac |>> Node cs hc))))).
  pose proof (raw_beta_agrees a (mkCell sp ap |>> Node ps hp) b) as Hplain.
  rewrite !erase_prepend in Hplain |- *.
  destruct (erase (Node ps hp)) as [ps' hp'] eqn:Ep;
    destruct (erase (Node cs hc)) as [cs' hc'] eqn:Ec.
  cbn [beta_op ref_beta shape args Algebraic.prepend O.prepend_cell].
  cbn [shape args] in Hplain; rewrite !B.header_seal.
  destruct sc as [s|bi ro|ax], sp as [t|bi' ro'|ax']; cbn [is_seal andb]; try rewrite andb_false_r;
    try exact Hplain.
  all: match goal with |- context [erase (Node (?c :: ?rest) ?head)] =>
    change (erase (Node (c::rest) head)) with (erase (c |>> Node rest head));
    rewrite erase_prepend, Ec; cbn [O.prepend_cell shape args];
    rewrite B.header_seal; cbn [is_seal andb]; try exact Hplain end.
  rewrite mask_seal_eqb.
  destruct (N.seal_eqb s t); [|exact Hplain].
  rewrite erase_seal_mask.
  pose proof (prepend_agrees (cell_seal s) _ _ (raw_beta_agrees a (Node ps hp) b)) as Hf.
  rewrite Ep in Hf; exact Hf.
Qed.

Definition ref_contract (operational : bool) (c : O.Cell O.tm) (orig next : O.tm) : O.tm :=
  if negb operational && O.is_seal_b c then next
  else if O.is_neg_b c then
    let ax := O.neg_axis c in
    match O.peel_pos ax orig, O.c_args c,O.peel_pos ax next with
    | Some _, [p], Some b => ref_beta operational ax p b next
    | _,_,_ => O.prepend_cell c next
    end
  else O.prepend_cell c next.
Lemma contract_agrees operational c orig next :
  Agrees (contract operational c orig next)
    (Some (ref_contract operational (erase_header (shape c) (map erase (args c)))
             (erase orig) (erase next))).
Proof.
  destruct c as [sh xs]; unfold contract,ref_contract; cbn [shape args].
  rewrite B.header_seal; destruct sh as [s|bi r|a].
  - assert (E : O.is_neg_b (erase_header (Seal s) (map erase xs)) = false)
      by (destruct s as [[p q]|]; reflexivity).
    destruct operational; cbn [is_seal negb andb]; [rewrite E|apply agrees_some].
    change (Agrees (Some (mkCell (Seal s) xs |>> next)) (Some (O.prepend_cell (erase_header (Seal s) (map erase xs)) (erase next)))).
    pose proof (agrees_some (mkCell (Seal s) xs |>> next)) as H; rewrite erase_prepend in H; exact H.
  - assert (E : O.is_neg_b (erase_header (Positive bi r) (map erase xs)) = false) by (destruct bi,r; reflexivity).
    destruct operational; cbn [is_seal negb andb]; rewrite E;
    pose proof (agrees_some (mkCell (Positive bi r) xs |>> next)) as H; rewrite erase_prepend in H; exact H.
  - assert (E : negb operational && is_seal (Negative a) = false) by (destruct operational; reflexivity).
    rewrite E, B.header_neg,B.header_neg_axis.
    change (O.peel_pos (axis_num a) (erase orig)) with (O.peel_pos (B.axis_num a) (erase orig)).
    rewrite !B.peel_erase.
    change (B.peel a orig) with (N.peel a orig);
    change (B.peel a next) with (N.peel a next).
    destruct (peel a orig), xs as [|p [|q qs]], (peel a next); simpl; try apply agrees_some.
    all: try (match goal with |- Agrees (Some ?u) _ => pose proof (agrees_some u) as H; rewrite erase_prepend in H; exact H end).
    apply beta_op_agrees.
Qed.

Definition ref_parallel (operational : bool) (t : O.tm) :=
  if operational then O.op_step t else O.compl t.
Lemma parallel_prepend operational c m :
  parallel_raw operational (c |>> m) =
    bind_opt (map_opt (parallel_raw operational) (args c)) (fun xs =>
      bind_opt (parallel_raw operational m)
        (fun m' => contract operational (with_args xs c) m m')).
Proof.
  destruct m; cbn [Algebraic.prepend parallel_raw].
  assert (E : (fix go_args (xs : list tm) : option (list tm) :=
    match xs with [] => Some [] | u::us =>
      bind_opt (parallel_raw operational u)
        (fun v => option_map (cons v) (go_args us)) end) (args c) =
      map_opt (parallel_raw operational) (args c)).
  { induction (args c); simpl; [reflexivity|now rewrite IHl]. }
  rewrite E; reflexivity.
Qed.
Lemma ref_parallel_prepend operational c m :
  ref_parallel operational (O.prepend_cell c m) =
  ref_contract operational (O.with_args (map (ref_parallel operational) (O.c_args c)) c)
    m (ref_parallel operational m).
Proof.
  destruct operational; unfold ref_parallel.
  - unfold ref_contract,ref_beta.
    destruct m; cbn [O.op_step O.prepend_cell].
    assert (E : (fix go_list (xs : list O.tm) : list O.tm :=
      match xs with [] => [] | u::us => O.op_step u :: go_list us end) (O.c_args c) =
      map O.op_step (O.c_args c)).
    { induction (O.c_args c); simpl; congruence. }
    rewrite E.
    destruct c; reflexivity.
  - rewrite compl_prepend. unfold ref_contract,ref_beta. destruct c; reflexivity.
Qed.

Theorem parallel_raw_sound t operational u :
  N.parallel_raw operational t = Some u -> ref_parallel operational (erase t) = erase u.
Proof.
  revert operational u; induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind; intros operational u H.
  - inversion H; subst; destruct operational; reflexivity.
  - rewrite parallel_prepend in H.
    destruct (map_opt (parallel_raw operational) (args c)) as [xs|] eqn:Ex; [|discriminate].
    simpl in H; destruct (parallel_raw operational m) as [m'|] eqn:Em; [|discriminate].
    simpl in H.
    assert (Eargs : map (ref_parallel operational) (map erase (args c)) = map erase xs).
    { pose proof (map_opt_sound (parallel_raw operational) (fun t => Some (ref_parallel operational t))
                   (args c) xs) as G.
      assert (HA : Forall (fun t : tm => forall r, parallel_raw operational t = Some r ->
          Some (ref_parallel operational (erase t)) = Some (erase r)) (args c)).
      { eapply Forall_impl; [|exact IHargs]; intros t Ht r Er; f_equal; eauto. }
      specialize (G HA Ex); rewrite map_opt_some in G; congruence. }
    rewrite erase_prepend, ref_parallel_prepend.
    cbn [O.c_args erase_header]. rewrite Eargs, (IHm operational m' Em).
    pose proof (proj1 (contract_agrees operational (with_args xs c) m m') _ H) as E.
    injection E as E; exact E.
Qed.

Theorem native_op_step_sound t u : N.op_step t = Some u -> O.op_step (erase t) = erase u.
Proof.
  unfold N.op_step,checked,bind_opt.
  destruct (parallel_raw true t) as [v|] eqn:E; [|discriminate].
  destruct (structuralb v); [|discriminate].
  intro H; inversion H; subst u; exact (parallel_raw_sound t true v E).
Qed.
Theorem native_develop_sound t u : N.develop t = Some u -> O.compl (erase t) = erase u.
Proof.
  unfold N.develop,checked,bind_opt.
  destruct (parallel_raw false t) as [v|] eqn:E; [|discriminate].
  destruct (structuralb v); [|discriminate].
  intro H; inversion H; subst u; exact (parallel_raw_sound t false v E).
Qed.

Lemma compl_scoped_struct t a x :
  N.scoped a x t = true -> x (Free Stage) <= 1 -> x (Free Term) <= 1 ->
  wf_struct (O.compl (erase t)).
Proof.
  intros H Hs Ht. apply B.scoped_equiv in H.
  pose proof (H_scoped_pstep_refl _ _ _ _ _ _ Hs Ht H) as Hr.
  exact (proj2 (pstep_wf_struct _ _ (pstep_compl _ _ Hr))).
Qed.

Theorem develop_raw_complete t : forall a x,
  N.scoped a x t = true -> x (Free Stage) <= 1 -> x (Free Term) <= 1 ->
  exists u, N.parallel_raw false t = Some u /\ erase u = O.compl (erase t) /\ structuralb u = true.
Proof.
  induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind; intros a x H Hs Ht.
  - exists (Node [] hd); repeat split; reflexivity.
  - destruct a.
    + destruct m; discriminate.
    + pose proof (compl_scoped_struct _ _ _ H Hs Ht) as Hwf.
      rewrite N.scoped_prepend, !andb_true_iff in H.
      destruct H as [[Ha Hargs] Hm].
      set (x' := run_action (shape_action (shape c)) x).
      assert (Hs' : x' (Free Stage) <= 1).
      { unfold x'. rewrite (proj1 (B.scope_axis_transition (shape c) x)).
        destruct (keep (shape_action (shape c)) (Free Stage)); simpl; lia. }
      assert (Ht' : x' (Free Term) <= 1).
      { unfold x'. rewrite (proj1 (proj2 (proj2 (B.scope_axis_transition (shape c) x)))).
        destruct (keep (shape_action (shape c)) (Free Term)); simpl; lia. }
      destruct (IHm Term x' Hm Hs' Ht') as [m' [Em [Erm Hwm]]].
      assert (Eargs : exists ys, map_opt (parallel_raw false) (args c) = Some ys /\
                           map erase ys = map O.compl (map erase (args c))).
      { clear Ha. generalize dependent Hargs. induction IHargs as [|u us IHu IHus IH]; intro HA.
        - exists []; auto.
        - simpl in HA; apply andb_true_iff in HA as [Hu Hus].
          destruct (IHu (argument_sort (shape c)) x Hu Hs Ht) as [v [Ev [Er _]]].
          destruct (IH Hus) as [vs [Evs Ervs]].
          exists (v::vs); simpl; rewrite Ev,Evs,Er,Ervs; auto. }
      destruct Eargs as [ys [Eys Erys]].
      pose proof (ref_parallel_prepend false (erase_header (shape c) (map erase (args c))) (erase m)) as Er.
      cbn [ref_parallel] in Er.
      rewrite erase_prepend in Hwf; rewrite Er in Hwf.
      change (wf_struct (ref_contract false
        (erase_header (shape c) (map O.compl (map erase (args c)))) (erase m) (O.compl (erase m)))) in Hwf.
      change (O.compl (O.prepend_cell (erase_header (shape c) (map erase (args c))) (erase m)) =
        ref_contract false (erase_header (shape c) (map O.compl (map erase (args c)))) (erase m) (O.compl (erase m))) in Er.
      rewrite <- Erys, <- Erm in Hwf.
      change (wf_struct (ref_contract false (erase_header (shape c) (map erase ys)) (erase m) (erase m'))) in Hwf.
      destruct (proj2 (contract_agrees false (with_args ys c) m m') _ eq_refl Hwf)
        as [u [Eu Eru]].
      exists u; split.
      * rewrite parallel_prepend,Eys; simpl; now rewrite Em.
      * split.
        -- rewrite erase_prepend, Er; rewrite <- Erys, <- Erm.
           exact Eru.
        -- apply structural_equiv; rewrite Eru; exact Hwf.
Qed.

Theorem native_develop_reference_scoped t a x :
  N.scoped a x t = true -> x (Free Stage) <= 1 -> x (Free Term) <= 1 ->
  N.develop t = B.develop t.
Proof.
  intros H Hs Ht; destruct (develop_raw_complete t a x H Hs Ht) as [u [E [Er Hw]]].
  unfold N.develop,B.develop,checked,bind_opt; rewrite E,Hw; symmetry.
  apply checked_import_exact; auto.
Qed.
