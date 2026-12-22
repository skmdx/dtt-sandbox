(** * TapeScope.v: Scope Preservation and Lifting / Substitution Algebra
      Verifies Acceptance Criterion 3 (Part 1) of Issue #1 without axioms:
      - Exact classification of [H_coord = 0], [H_cell = 0], and [H_scoped = 0]
      - Scope monotonicity, [lift]/[unlift] algebra, cross-axis commutation
      - 2D-lifted substitution [sub_at]/[sub] scope preservation
      - All 4 quadrants of [lift]-[sub] distribution and [sub]-[sub] commutation *)

From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Export Internal.TapeModel.
Import ListNotations.

(** ** 1. Tape Induction and Arithmetic Helpers *)

Lemma tm_tape_ind (P : tm -> Prop)
  (Hleaf : forall hd, P (Node [] hd))
  (Hcons : forall c m, Forall P (c_args c) -> P m -> P (c |> m)) :
  forall t, P t.
Proof.
  apply tm_ind; intros cs hd Hcs.
  induction cs as [|c rest IH]; [apply Hleaf |].
  inversion Hcs as [| ? ? Hargs Hrest]; subst.
  exact (Hcons c (Node rest hd) Hargs (IH Hrest)).
Qed.

Lemma eq_nat_ind_refl c : eq_nat_ind c c = 1.
Proof. unfold eq_nat_ind; lia. Qed.

Lemma eq_nat_ind_neq c a : a <> c -> eq_nat_ind c a = 0.
Proof. unfold eq_nat_ind; lia. Qed.

Lemma cell_mask_1 {T} (c : Cell T) : cell_mask 1 c = c_k1 c.
Proof. unfold cell_mask, eq_nat_ind; lia. Qed.

Lemma cell_mask_2 {T} (c : Cell T) : cell_mask 2 c = c_k2 c.
Proof. unfold cell_mask, eq_nat_ind; lia. Qed.

Lemma cell_mask_3 {T} (c : Cell T) : cell_mask 3 c = c_k3 c.
Proof. unfold cell_mask, eq_nat_ind; lia. Qed.

Lemma cell_mask_4 {T} (c : Cell T) : cell_mask 4 c = c_k4 c.
Proof. unfold cell_mask, eq_nat_ind; lia. Qed.

Lemma cell_mask_with_args ax {T} (args : list T) (c : Cell T) :
  cell_mask ax (with_args args c) = cell_mask ax c.
Proof. reflexivity. Qed.

Lemma cell_delta_with_args ax {T} (args : list T) (c : Cell T) :
  cell_delta ax (with_args args c) = cell_delta ax c.
Proof. reflexivity. Qed.

Lemma with_args_with_args {T} (a2 a1 : list T) (c : Cell T) :
  with_args a2 (with_args a1 c) = with_args a2 c.
Proof. reflexivity. Qed.

Lemma with_args_same {T} (c : Cell T) : with_args (c_args c) c = c.
Proof. destruct c; reflexivity. Qed.

Lemma map_id_forall {A} (f : A -> A) (xs : list A) :
  Forall (fun x => f x = x) xs -> map f xs = xs.
Proof.
  induction 1 as [|x xs Hx Hxs IH]; simpl; [reflexivity | rewrite Hx, IH; reflexivity].
Qed.

Lemma z_to_nat_neg_zero i : Z.to_nat (- i) = 0 <-> (0 <= i)%Z.
Proof.
  destruct i as [|p|p]; simpl; split; intros H;
    try pose proof (Pos2Nat.is_pos p); lia.
Qed.

Lemma nat_bit_inv k :
  sqZ (Z.of_nat k * (Z.of_nat k - 1)) = 0 -> k = 0 \/ k = 1.
Proof.
  intros H; apply sqZ_eq_0 in H.
  apply Z.mul_eq_0 in H as [H | H]; lia.
Qed.

(** ** 2. Classification of [H_coord = 0] and [H_cell = 0] *)

Lemma H_coord_sort_inv hd :
  H_coord hd = 0 -> co_sort hd = 0 \/ co_sort hd = 1 \/ co_sort hd = 2.
Proof.
  intros H; unfold H_coord in H.
  assert (Hs : sqZ (Z.of_nat (co_sort hd) * (Z.of_nat (co_sort hd) - 1) *
                    (Z.of_nat (co_sort hd) - 2)) = 0) by lia.
  apply sqZ_eq_0 in Hs.
  apply Z.mul_eq_0 in Hs as [Hs | Hs]; [apply Z.mul_eq_0 in Hs as [Hs | Hs] |]; lia.
Qed.

Lemma H_coord_stage_axes hd :
  H_coord hd = 0 -> (co_sort hd = 0 \/ co_sort hd = 1) ->
  co_axis hd = 0 \/ co_axis hd = 1 \/ co_axis hd = 2.
Proof.
  intros H Es; unfold H_coord in H.
  assert (Ha : sqZ ((Z.of_nat (co_sort hd) - 2) * Z.of_nat (co_axis hd) *
                    (Z.of_nat (co_axis hd) - 1) * (Z.of_nat (co_axis hd) - 2)) = 0) by lia.
  apply sqZ_eq_0 in Ha.
  apply Z.mul_eq_0 in Ha as [Ha | Ha]; [apply Z.mul_eq_0 in Ha as [Ha | Ha] |];
    try (apply Z.mul_eq_0 in Ha as [Ha | Ha]); lia.
Qed.

Lemma H_coord_tm_axes hd :
  H_coord hd = 0 -> co_sort hd = 2 ->
  (co_axis hd = 3 \/ co_axis hd = 4) /\ co_offset hd = 0.
Proof.
  intros H Es; unfold H_coord in H.
  assert (Ha : sqZ (Z.of_nat (co_sort hd) * (Z.of_nat (co_sort hd) - 1) *
                    (Z.of_nat (co_axis hd) - 3) * (Z.of_nat (co_axis hd) - 4)) = 0) by lia.
  assert (Ho : sqZ (Z.of_nat (co_sort hd) * (Z.of_nat (co_sort hd) - 1) *
                    Z.of_nat (co_offset hd)) = 0) by lia.
  apply sqZ_eq_0 in Ha; apply sqZ_eq_0 in Ho.
  apply Z.mul_eq_0 in Ha as [Ha | Ha]; [apply Z.mul_eq_0 in Ha as [Ha | Ha] |];
    try (apply Z.mul_eq_0 in Ha as [Ha | Ha]);
    apply Z.mul_eq_0 in Ho as [Ho | Ho]; [apply Z.mul_eq_0 in Ho as [Ho | Ho] |..]; lia.
Qed.

Lemma H_coord_axis4_inv hd :
  H_coord hd = 0 -> co_axis hd = 4 -> co_sort hd = 2 /\ co_offset hd = 0.
Proof.
  intros H Ea.
  destruct (H_coord_sort_inv hd H) as [Es | [Es | Es]].
  - destruct (H_coord_stage_axes hd H (or_introl Es)) as [? | [? | ?]]; lia.
  - destruct (H_coord_stage_axes hd H (or_intror Es)) as [? | [? | ?]]; lia.
  - split; [exact Es | exact (proj2 (H_coord_tm_axes hd H Es))].
Qed.

Lemma H_coord_axis2_sort hd :
  H_coord hd = 0 -> co_axis hd = 2 -> co_sort hd = 0 \/ co_sort hd = 1.
Proof.
  intros H Ea.
  destruct (H_coord_sort_inv hd H) as [Es | [Es | Es]]; [auto | auto |].
  destruct (H_coord_tm_axes hd H Es) as [? _]; lia.
Qed.

Lemma H_coord_even_nonneg hd :
  H_coord hd = 0 ->
  (co_axis hd = 0 \/ co_axis hd = 2 \/ co_axis hd = 4) ->
  (0 <= co_index hd)%Z.
Proof.
  intros H Ea; unfold H_coord in H.
  assert (Hi : sqZ ((Z.of_nat (co_axis hd) - 1) * (Z.of_nat (co_axis hd) - 3) *
                    Z.of_nat (Z.to_nat (- co_index hd))) = 0) by lia.
  apply sqZ_eq_0 in Hi.
  apply Z.mul_eq_0 in Hi as [Hi | Hi]; [apply Z.mul_eq_0 in Hi as [Hi | Hi] |];
    [lia | lia |].
  apply z_to_nat_neg_zero; lia.
Qed.

Lemma H_coord_set_index hd idx' :
  H_coord hd = 0 ->
  (co_axis hd = 2 \/ co_axis hd = 4) ->
  (0 <= idx')%Z ->
  H_coord (mkCoord (co_sort hd) (co_axis hd) idx' (co_offset hd)) = 0.
Proof.
  intros H Ea Hnn.
  assert (H0 : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; tauto).
  apply z_to_nat_neg_zero in Hnn; apply z_to_nat_neg_zero in H0.
  unfold H_coord in *; simpl in *; rewrite Hnn; rewrite H0 in H; exact H.
Qed.

Lemma splice_coord_tm_id hd hd_p :
  co_sort hd = 2 -> co_offset hd = 0 -> splice_coord hd hd_p = hd_p.
Proof.
  intros Es Eo; destruct hd_p; unfold splice_coord; simpl; rewrite Es, Eo; simpl.
  f_equal; lia.
Qed.

Lemma splice_tm_axis4_id hd p :
  H_coord hd = 0 -> co_axis hd = 4 -> splice_tm hd p = p.
Proof.
  intros Hc Ea; destruct (H_coord_axis4_inv hd Hc Ea) as [Es Eo].
  destruct p as [cs_p hd_p]; simpl; rewrite (splice_coord_tm_id hd hd_p Es Eo); reflexivity.
Qed.

Lemma splice_coord_assoc hd hd_p hd_q :
  (co_sort hd <> 1 \/ co_sort hd_p = 0) ->
  splice_coord (splice_coord hd hd_p) hd_q =
  splice_coord hd (splice_coord hd_p hd_q).
Proof.
  intros H; unfold splice_coord; simpl.
  f_equal; [| lia].
  destruct (co_sort hd) as [|[|s1]]; destruct (co_sort hd_p) as [|s2]; simpl in *; repeat rewrite Nat.add_0_r; lia.
Qed.

Lemma H_coord_splice hd hd_p :
  H_coord hd = 0 -> H_coord hd_p = 0 ->
  ((co_sort hd = 2 /\ co_offset hd = 0) \/ co_sort hd_p = 0) ->
  H_coord (splice_coord hd hd_p) = 0.
Proof.
  intros Hc Hp [[Es Eo] | Esp].
  - rewrite (splice_coord_tm_id hd hd_p Es Eo); exact Hp.
  - assert (Ha : co_axis hd_p = 0 \/ co_axis hd_p = 1 \/ co_axis hd_p = 2)
      by (apply H_coord_stage_axes; auto).
    unfold H_coord in Hp |- *; unfold splice_coord; simpl.
    assert (Hi : sqZ ((Z.of_nat (co_axis hd_p) - 1) * (Z.of_nat (co_axis hd_p) - 3) *
                      Z.of_nat (Z.to_nat (- co_index hd_p))) = 0) by lia.
    set (s' := co_sort hd_p + (2 - co_sort hd) * co_sort hd).
    assert (Hs' : s' = 0 \/ s' = 1) by (unfold s'; rewrite Esp; destruct (co_sort hd) as [|[|?]]; lia).
    assert (T1 : sqZ (Z.of_nat s' * (Z.of_nat s' - 1) * (Z.of_nat s' - 2)) = 0)
      by (apply sqZ_eq_0; destruct Hs' as [-> | ->]; reflexivity).
    assert (T2 : sqZ (Z.of_nat s' * (Z.of_nat s' - 1) *
                      (Z.of_nat (co_axis hd_p) - 3) * (Z.of_nat (co_axis hd_p) - 4)) = 0)
      by (apply sqZ_eq_0; destruct Hs' as [-> | ->]; reflexivity).
    assert (T3 : sqZ ((Z.of_nat s' - 2) * Z.of_nat (co_axis hd_p) *
                      (Z.of_nat (co_axis hd_p) - 1) * (Z.of_nat (co_axis hd_p) - 2)) = 0)
      by (apply sqZ_eq_0; destruct Ha as [-> | [-> | ->]]; lia).
    assert (T5 : sqZ (Z.of_nat s' * (Z.of_nat s' - 1) *
                      Z.of_nat (co_offset hd_p + co_offset hd)) = 0)
      by (apply sqZ_eq_0; destruct Hs' as [-> | ->]; reflexivity).
    change (sqZ (Z.of_nat s' * (Z.of_nat s' - 1) * (Z.of_nat s' - 2)) +
            sqZ (Z.of_nat s' * (Z.of_nat s' - 1) * (Z.of_nat (co_axis hd_p) - 3) * (Z.of_nat (co_axis hd_p) - 4)) +
            sqZ ((Z.of_nat s' - 2) * Z.of_nat (co_axis hd_p) * (Z.of_nat (co_axis hd_p) - 1) * (Z.of_nat (co_axis hd_p) - 2)) +
            sqZ ((Z.of_nat (co_axis hd_p) - 1) * (Z.of_nat (co_axis hd_p) - 3) * Z.of_nat (Z.to_nat (- co_index hd_p))) +
            sqZ (Z.of_nat s' * (Z.of_nat s' - 1) * Z.of_nat (co_offset hd_p + co_offset hd)) = 0).
    rewrite T1, T2, T3, Hi, T5; reflexivity.
Qed.

Lemma cell_mask_constraints {T} (c : Cell T) :
  H_cell c = 0 ->
  (c_k1 c = 0 \/ c_k1 c = 1) /\
  (c_k2 c = 0 \/ c_k2 c = 1) /\
  (c_k3 c = 0 \/ c_k3 c = 1) /\
  (c_k4 c = 0 \/ c_k4 c = 1) /\
  c_k2 c <= c_k1 c /\ c_k3 c <= c_k1 c /\
  c_k4 c <= c_k2 c /\ c_k4 c <= c_k3 c /\
  (c_ds c * c_ds c + c_dt c * c_dt c = Z.of_nat (c_k4 c))%Z.
Proof.
  intros H; unfold H_cell in H.
  assert (Bk1 : c_k1 c = 0 \/ c_k1 c = 1) by (apply nat_bit_inv; lia).
  assert (Bk2 : c_k2 c = 0 \/ c_k2 c = 1) by (apply nat_bit_inv; lia).
  assert (Bk3 : c_k3 c = 0 \/ c_k3 c = 1) by (apply nat_bit_inv; lia).
  assert (Bk4 : c_k4 c = 0 \/ c_k4 c = 1) by (apply nat_bit_inv; lia).
  assert (E21 : sqZ (Z.of_nat (c_k2 c) * (1 - Z.of_nat (c_k1 c))) = 0) by lia.
  assert (E31 : sqZ (Z.of_nat (c_k3 c) * (1 - Z.of_nat (c_k1 c))) = 0) by lia.
  assert (E42 : sqZ (Z.of_nat (c_k4 c) * (1 - Z.of_nat (c_k2 c))) = 0) by lia.
  assert (E43 : sqZ (Z.of_nat (c_k4 c) * (1 - Z.of_nat (c_k3 c))) = 0) by lia.
  assert (ESK : sqZ ((c_ds c * c_ds c + c_dt c * c_dt c) -
                     Z.of_nat (c_k1 c) * Z.of_nat (c_k2 c) *
                     Z.of_nat (c_k3 c) * Z.of_nat (c_k4 c)) = 0) by lia.
  apply sqZ_eq_0 in E21; apply sqZ_eq_0 in E31;
    apply sqZ_eq_0 in E42; apply sqZ_eq_0 in E43; apply sqZ_eq_0 in ESK.
  apply Z.mul_eq_0 in E21; apply Z.mul_eq_0 in E31;
    apply Z.mul_eq_0 in E42; apply Z.mul_eq_0 in E43.
  assert (L21 : c_k2 c <= c_k1 c) by lia.
  assert (L31 : c_k3 c <= c_k1 c) by lia.
  assert (L42 : c_k4 c <= c_k2 c) by lia.
  assert (L43 : c_k4 c <= c_k3 c) by lia.
  assert (EK : (Z.of_nat (c_k1 c) * Z.of_nat (c_k2 c) *
                Z.of_nat (c_k3 c) * Z.of_nat (c_k4 c) = Z.of_nat (c_k4 c))%Z).
  { destruct Bk4 as [E4 | E4]; rewrite E4; [lia |].
    assert (c_k2 c = 1 /\ c_k3 c = 1 /\ c_k1 c = 1) as [-> [-> ->]] by lia; reflexivity. }
  repeat split; try assumption; lia.
Qed.

Lemma z_sq_sum_zero a b : (a * a + b * b = 0)%Z -> a = 0%Z /\ b = 0%Z.
Proof.
  intros H.
  assert (Ha : (0 <= a * a)%Z) by apply Z.square_nonneg.
  assert (Hb : (0 <= b * b)%Z) by apply Z.square_nonneg.
  assert (Za : (a * a = 0)%Z) by lia.
  assert (Zb : (b * b = 0)%Z) by lia.
  apply Z.mul_eq_0 in Za; apply Z.mul_eq_0 in Zb; lia.
Qed.

Lemma z_sq_sum_one a b :
  (a * a + b * b = 1)%Z ->
  (a = 1%Z /\ b = 0%Z) \/ (a = (-1)%Z /\ b = 0%Z) \/
  (a = 0%Z /\ b = 1%Z) \/ (a = 0%Z /\ b = (-1)%Z).
Proof.
  intros H.
  assert (Ha : (0 <= a * a)%Z) by apply Z.square_nonneg.
  assert (Hb : (0 <= b * b)%Z) by apply Z.square_nonneg.
  assert (Ba : (-1 <= a <= 1)%Z) by nia.
  assert (Bb : (-1 <= b <= 1)%Z) by nia.
  assert (a = (-1)%Z \/ a = 0%Z \/ a = 1%Z) as [-> | [-> | ->]] by lia;
    assert (b = (-1)%Z \/ b = 0%Z \/ b = 1%Z) as [-> | [-> | ->]] by lia;
    simpl in H; try discriminate; tauto.
Qed.

Lemma H_cell_seal_iff {T} (c : Cell T) :
  H_cell c = 0 ->
  (is_seal_b c = true <-> c_k4 c = 0).
Proof.
  intros Hc; destruct (cell_mask_constraints c Hc) as [_ [_ [_ [Bk4 [_ [_ [_ [_ ES]]]]]]]].
  unfold is_seal_b; split.
  - intros Hs; apply andb_true_iff in Hs as [Eds Edt].
    apply Z.eqb_eq in Eds; apply Z.eqb_eq in Edt; rewrite Eds, Edt in ES; lia.
  - intros Ek4; rewrite Ek4 in ES; apply z_sq_sum_zero in ES as [-> ->]; reflexivity.
Qed.

Lemma H_cell_seal_inv {T} (c : Cell T) :
  H_cell c = 0 -> is_seal_b c = true ->
  c_role c = 1 /\ c_k4 c = 0 /\ c_ds c = 0%Z /\ c_dt c = 0%Z /\
  c_lim c = 0 /\ c_args c = [].
Proof.
  intros Hc Hs.
  pose proof (proj1 (H_cell_seal_iff c Hc) Hs) as Ek4.
  unfold is_seal_b in Hs; apply andb_true_iff in Hs as [Eds Edt].
  apply Z.eqb_eq in Eds; apply Z.eqb_eq in Edt.
  unfold H_cell in Hc; rewrite Eds, Edt, Ek4 in Hc.
  assert (Hr : sqZ ((1 - (0 + 0)) * (Z.of_nat (c_role c) - 1)) = 0) by lia.
  assert (Hl : sqZ (Z.of_nat (c_lim c) * (0 - 1)) = 0) by lia.
  assert (Ha : sqZ ((1 - (0 * 0 + 0 * 0)) * Z.of_nat (length (c_args c))) = 0) by lia.
  apply sqZ_eq_0 in Hr; apply sqZ_eq_0 in Hl; apply sqZ_eq_0 in Ha.
  assert (c_role c = 1 /\ c_lim c = 0 /\ length (c_args c) = 0) as [Er [El Ea]] by lia.
  destruct (c_args c) as [|? ?]; [| simpl in Ea; discriminate].
  repeat split; assumption.
Qed.

Lemma H_cell_active_masks {T} (c : Cell T) :
  H_cell c = 0 -> is_seal_b c = false ->
  c_k1 c = 1 /\ c_k2 c = 1 /\ c_k3 c = 1 /\ c_k4 c = 1.
Proof.
  intros Hc Hns.
  destruct (cell_mask_constraints c Hc) as [B1 [B2 [B3 [B4 [L21 [L31 [L42 [L43 _]]]]]]]].
  destruct B4 as [Ek4 | Ek4].
  - apply (proj2 (H_cell_seal_iff c Hc)) in Ek4; congruence.
  - lia.
Qed.

Lemma H_cell_neg_inv {T} (c : Cell T) :
  H_cell c = 0 -> is_neg_b c = true ->
  is_seal_b c = false /\
  c_role c = 1 /\
  c_k1 c = 1 /\ c_k2 c = 1 /\ c_k3 c = 1 /\ c_k4 c = 1 /\
  length (c_args c) = 1 /\
  ((c_ds c = (-1)%Z /\ c_dt c = 0%Z) \/ (c_ds c = 0%Z /\ c_dt c = (-1)%Z)).
Proof.
  intros Hc Hneg.
  unfold is_neg_b in Hneg; apply andb_true_iff in Hneg as [Er Hlt].
  apply Nat.eqb_eq in Er; apply Z.ltb_lt in Hlt.
  assert (Hns : is_seal_b c = false).
  { destruct (is_seal_b c) eqn:Es; [| reflexivity].
    unfold is_seal_b in Es; apply andb_true_iff in Es as [E1 E2].
    apply Z.eqb_eq in E1; apply Z.eqb_eq in E2; lia. }
  pose proof (H_cell_active_masks c Hc Hns) as [K1 [K2 [K3 K4]]].
  destruct (cell_mask_constraints c Hc) as [_ [_ [_ [_ [_ [_ [_ [_ ES]]]]]]]].
  rewrite K4 in ES; simpl in ES.
  apply z_sq_sum_one in ES.
  assert (Hdisp : (c_ds c = (-1)%Z /\ c_dt c = 0%Z) \/ (c_ds c = 0%Z /\ c_dt c = (-1)%Z))
    by lia.
  unfold H_cell in Hc.
  assert (HA1 : sqZ ((c_ds c * c_ds c + c_dt c * c_dt c) *
                     (c_ds c - 1) * (Z.of_nat (length (c_args c)) - 1)) = 0) by lia.
  apply sqZ_eq_0 in HA1.
  apply Z.mul_eq_0 in HA1 as [HA1 | HA1]; [apply Z.mul_eq_0 in HA1 as [HA1 | HA1] |];
    try lia.
  repeat split; assumption || lia.
Qed.

Lemma H_cell_pos_inv {T} (c : Cell T) :
  H_cell c = 0 -> is_seal_b c = false -> is_neg_b c = false ->
  (c_role c = 1 \/ c_role c = 2) /\
  c_k1 c = 1 /\ c_k2 c = 1 /\ c_k3 c = 1 /\ c_k4 c = 1 /\
  ((c_ds c = 1%Z /\ c_dt c = 0%Z) \/ (c_ds c = 0%Z /\ c_dt c = 1%Z)).
Proof.
  intros Hc Hns Hnn.
  pose proof (H_cell_active_masks c Hc Hns) as [K1 [K2 [K3 K4]]].
  destruct (cell_mask_constraints c Hc) as [_ [_ [_ [_ [_ [_ [_ [_ ES]]]]]]]].
  rewrite K4 in ES; simpl in ES; apply z_sq_sum_one in ES.
  unfold H_cell in Hc.
  assert (Hr0 : sqZ ((Z.of_nat (c_role c) - 1) * (Z.of_nat (c_role c) - 2)) = 0) by lia.
  apply sqZ_eq_0 in Hr0; apply Z.mul_eq_0 in Hr0.
  assert (Hr : c_role c = 1 \/ c_role c = 2) by lia.
  assert (Hq : sqZ ((1 - (c_ds c + c_dt c)) * (Z.of_nat (c_role c) - 1)) = 0) by lia.
  apply sqZ_eq_0 in Hq; apply Z.mul_eq_0 in Hq.
  unfold is_neg_b in Hnn.
  destruct ES as [[-> ->] | [[Eds Edt] | [[-> ->] | [Eds Edt]]]]; auto 10.
  - assert (Er : c_role c = 1) by lia.
    rewrite Eds, Edt, Er in Hnn; simpl in Hnn; discriminate.
  - assert (Er : c_role c = 1) by lia.
    rewrite Eds, Edt, Er in Hnn; simpl in Hnn; discriminate.
Qed.

Lemma H_cell_with_args {T} (args' : list T) (c : Cell T) :
  length args' = length (c_args c) ->
  H_cell (with_args args' c) = H_cell c.
Proof.
  unfold H_cell, with_args; simpl; intros ->; reflexivity.
Qed.

Lemma H_cell_same_header {T1 T2} (c1 : Cell T1) (c2 : Cell T2) :
  same_header c1 c2 ->
  length (c_args c1) = length (c_args c2) ->
  H_cell c1 = H_cell c2.
Proof.
  intros [? [? [? [? [? [? [? ?]]]]]]] Hlen; unfold H_cell; congruence.
Qed.

(** ** 3. Structural Well-Formedness [wf_struct] and [H_scoped] Decomposition *)

Fixpoint H_scoped_list (sig l1 m l3 n : nat) (ts : list tm) : nat :=
  match ts with
  | [] => 0
  | u :: us => H_scoped sig l1 m l3 n u + H_scoped_list sig l1 m l3 n us
  end.

Lemma H_scoped_list_iff sig l1 m l3 n ts :
  H_scoped_list sig l1 m l3 n ts = 0 <->
  Forall (fun u => H_scoped sig l1 m l3 n u = 0) ts.
Proof.
  induction ts as [|u us IH]; simpl.
  - split; [intros _; constructor | intros _; reflexivity].
  - split.
    + intros H; assert (Hu : H_scoped sig l1 m l3 n u = 0) by lia.
      assert (Hus : H_scoped_list sig l1 m l3 n us = 0) by lia.
      constructor; [exact Hu | apply IH; exact Hus].
    + intros H; inversion H as [| ? ? Hu Hus]; subst.
      apply IH in Hus; lia.
Qed.

Lemma H_scoped_prepend l1 m l3 n c e :
  H_scoped 0 l1 m l3 n (c |> e) =
  H_cell c +
  H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m l3 n (c_args c) +
  H_scoped 0 (c_k1 c * l1) (c_k2 c * m + Z.to_nat (c_ds c))
             (c_k3 c * l3) (c_k4 c * n + Z.to_nat (c_dt c)) e.
Proof.
  destruct e as [cs hd]; cbn [prepend_cell H_scoped length Nat.sub Nat.mul Nat.add].
  match goal with
  | |- H_cell c + ?gl + ?gc = _ =>
      assert (E : gl = H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m l3 n (c_args c))
  end.
  { induction (c_args c) as [|u us IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
  rewrite E; lia.
Qed.

Lemma H_scoped_stage_inv sigma l1 m l3 n t :
  sigma = 1 ->
  H_scoped sigma l1 m l3 n t = 0 ->
  exists hd,
    t = Node [] hd /\
    co_sort hd = 0 /\
    H_coord hd = 0 /\
    H_bound l1 m l3 n hd = 0 /\
    (co_axis hd = 0 \/ co_axis hd = 1 \/ co_axis hd = 2).
Proof.
  intros -> H; destruct t as [[|c rest] hd].
  - cbn [H_scoped length] in H.
    assert (Es : co_sort hd = 0) by lia.
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
    exists hd; repeat split; try assumption.
    exact (H_coord_stage_axes hd Hc (or_introl Es)).
  - cbn [H_scoped length] in H; lia.
Qed.

Lemma H_scoped_stage_irrel l1 m l3 n l3' n' t :
  H_scoped 1 l1 m l3 n t = 0 ->
  H_scoped 1 l1 m l3' n' t = 0.
Proof.
  intros H; destruct (H_scoped_stage_inv 1 l1 m l3 n t eq_refl H)
    as [hd [-> [Es [Hc [Hb Ha]]]]].
  cbn [H_scoped length]; unfold H_bound in Hb |- *.
  assert (E3 : eq_nat_ind 3 (co_axis hd) = 0) by (apply eq_nat_ind_neq; lia).
  assert (E4 : eq_nat_ind 4 (co_axis hd) = 0) by (apply eq_nat_ind_neq; lia).
  rewrite E3, E4 in Hb |- *; lia.
Qed.

Lemma H_scoped_mono t :
  forall sigma l1 m l3 n l1' m' l3' n',
    l1 <= l1' -> m <= m' -> l3 <= l3' -> n <= n' ->
    H_scoped sigma l1 m l3 n t = 0 ->
    H_scoped sigma l1' m' l3' n' t = 0.
Proof.
  induction t as [hd | c e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n l1' m' l3' n' Hl1 Hm Hl3 Hn H.
  - assert (HB : H_bound l1' m' l3' n' hd <= H_bound l1 m l3 n hd).
    { unfold H_bound; repeat apply Nat.add_le_mono; apply Nat.mul_le_mono_l; lia. }
    cbn [H_scoped length] in H |- *; lia.
  - destruct sigma as [|sig].
    + rewrite H_scoped_prepend in H |- *.
      assert (Hc : H_cell c = 0) by lia.
      assert (Hlist : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m l3 n (c_args c) = 0) by lia.
      assert (He : H_scoped 0 (c_k1 c * l1) (c_k2 c * m + Z.to_nat (c_ds c))
                              (c_k3 c * l3) (c_k4 c * n + Z.to_nat (c_dt c)) e = 0) by lia.
      assert (Hlist' : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1' m' l3' n' (c_args c) = 0).
      { apply H_scoped_list_iff; apply H_scoped_list_iff in Hlist; clear H.
        induction IHargs as [|u us IHu Htail IHus]; [constructor |].
        inversion Hlist as [| ? ? Hu Hus]; subst.
        constructor; [eapply IHu; eauto | exact (IHus Hus)]. }
      assert (He' : H_scoped 0 (c_k1 c * l1') (c_k2 c * m' + Z.to_nat (c_ds c))
                               (c_k3 c * l3') (c_k4 c * n' + Z.to_nat (c_dt c)) e = 0).
      { eapply IHe; [apply Nat.mul_le_mono_l; exact Hl1
                    | apply Nat.add_le_mono_r, Nat.mul_le_mono_l; exact Hm
                    | apply Nat.mul_le_mono_l; exact Hl3
                    | apply Nat.add_le_mono_r, Nat.mul_le_mono_l; exact Hn
                    | exact He]. }
      lia.
    + destruct e as [cs hd]; cbn [prepend_cell H_scoped length] in H; lia.
Qed.

(** Pure structural cell/coord validity (decoupled from scope depth bounds) *)
Fixpoint wf_struct (t : tm) : Prop :=
  let fix go_list (ts : list tm) : Prop :=
    match ts with [] => True | u :: us => wf_struct u /\ go_list us end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : Prop :=
    match cs with
    | [] => H_coord hd = 0
    | c :: rest => H_cell c = 0 /\ go_list (c_args c) /\ go_cells rest hd
    end
  in
  match t with Node cs hd => go_cells cs hd end.

Lemma wf_struct_prepend c e :
  wf_struct (c |> e) <->
  H_cell c = 0 /\ Forall wf_struct (c_args c) /\ wf_struct e.
Proof.
  destruct e as [cs hd]; cbn [prepend_cell wf_struct].
  assert (E : (fix go_list (ts : list tm) : Prop :=
                 match ts with [] => True | u :: us => wf_struct u /\ go_list us end)
                (c_args c) <-> Forall wf_struct (c_args c)).
  { induction (c_args c) as [|u us IH]; simpl.
    - split; [intros _; constructor | intros _; exact I].
    - split; [intros [Hu Hus]; constructor; [exact Hu | apply IH; exact Hus]
             | intros H; inversion H; subst; split; [assumption | apply IH; assumption]]. }
  rewrite E; tauto.
Qed.

Lemma H_scoped_wf_struct t :
  forall sigma l1 m l3 n,
    H_scoped sigma l1 m l3 n t = 0 -> wf_struct t.
Proof.
  induction t as [hd | c e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n H.
  - cbn [H_scoped length wf_struct] in H |- *; lia.
  - destruct sigma as [|sig].
    + rewrite H_scoped_prepend in H; apply wf_struct_prepend.
      assert (Hc : H_cell c = 0) by lia.
      assert (Hl : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m l3 n (c_args c) = 0) by lia.
      assert (He : H_scoped 0 (c_k1 c * l1) (c_k2 c * m + Z.to_nat (c_ds c))
                              (c_k3 c * l3) (c_k4 c * n + Z.to_nat (c_dt c)) e = 0) by lia.
      apply H_scoped_list_iff in Hl; clear H.
      split; [exact Hc | split; [| eapply IHe; exact He]].
      induction IHargs as [|u us IHu Htail IHus]; [constructor |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      constructor; [eapply IHu; exact Hu | exact (IHus Hus)].
    + destruct e as [cs hd]; cbn [prepend_cell H_scoped length] in H; lia.
Qed.

Lemma wf_raw_wf_struct t : wf_raw t -> wf_struct t.
Proof. intros [m [n H]]; eapply H_scoped_wf_struct; exact H. Qed.

(** ** 4. Algebra and Scope Preservation of [lift] and [unlift] *)

(** Pulling [cell' |>] outside the mask test keeps [_ |> _] at the top level! *)
Lemma lift_prepend ax amount cutoff cell e :
  lift ax amount cutoff (cell |> e) =
  with_args (map (lift ax amount cutoff) (c_args cell)) cell |>
    (if Nat.eqb (cell_mask ax cell) 0
     then e
     else lift ax amount (cutoff + cell_delta ax cell) e).
Proof.
  destruct e as [rest hd]; cbn [prepend_cell lift].
  assert (E : (fix go_list (c : nat) (ts : list tm) {struct ts} : list tm :=
                 match ts with
                 | [] => []
                 | u :: us => lift ax amount c u :: go_list c us
                 end) cutoff (c_args cell) =
              map (lift ax amount cutoff) (c_args cell)).
  { induction (c_args cell) as [|u us IH]; simpl; [reflexivity | f_equal; exact IH]. }
  rewrite E; destruct (Nat.eqb (cell_mask ax cell) 0); reflexivity.
Qed.

Lemma unlift_prepend ax cutoff cell e :
  unlift ax cutoff (cell |> e) =
  let fix go_list (ts : list tm) : option (list tm) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match unlift ax cutoff u, go_list us with
        | Some u', Some us' => Some (u' :: us')
        | _, _ => None
        end
    end
  in
  match go_list (c_args cell) with
  | None => None
  | Some args' =>
      let cell' := with_args args' cell in
      if Nat.eqb (cell_mask ax cell) 0
      then Some (cell' |> e)
      else option_map (prepend_cell cell') (unlift ax (cutoff + cell_delta ax cell) e)
  end.
Proof.
  destruct e as [rest hd]; cbn [prepend_cell unlift].
  match goal with
  | |- match ?gl1 with _ => _ end = match ?gl2 with _ => _ end =>
      assert (E : gl1 = gl2)
  end.
  { induction (c_args cell) as [|u us IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
  rewrite E; destruct (_ (c_args cell)); [destruct (Nat.eqb _ 0) |]; reflexivity.
Qed.

Lemma lift_zero t : forall ax c, lift ax 0 c t = t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros ax c.
  - cbn [lift]; destruct (andb _ _); [destruct hd; simpl; rewrite Z.add_0_r |]; reflexivity.
  - rewrite lift_prepend.
    assert (Hargs : map (lift ax 0 c) (c_args cell) = c_args cell).
    { apply map_id_forall; eapply Forall_impl; [| exact IHargs]; intros u Hu; apply Hu. }
    rewrite Hargs, with_args_same.
    destruct (Nat.eqb (cell_mask ax cell) 0); [reflexivity | rewrite IHe; reflexivity].
Qed.

Theorem unlift_lift t : forall ax c, unlift ax c (lift ax 1 c t) = Some t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros ax c.
  - cbn [lift]; destruct (Nat.eqb (co_axis hd) ax) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax.
      destruct (Z.leb (Z.of_nat c) (co_index hd)) eqn:Ele; cbn [unlift];
        rewrite Eax, Nat.eqb_refl.
      * apply Z.leb_le in Ele.
        assert (Hlt : Z.ltb (co_index hd + 1) (Z.of_nat c) = false) by (apply Z.ltb_ge; lia).
        assert (Heq : Z.eqb (co_index hd + 1) (Z.of_nat c) = false) by (apply Z.eqb_neq; lia).
        cbn [co_index co_sort co_axis co_offset]; rewrite Hlt, Heq; destruct hd; simpl in *; repeat f_equal; lia.
      * apply Z.leb_gt in Ele.
        assert (Hlt : Z.ltb (co_index hd) (Z.of_nat c) = true) by (apply Z.ltb_lt; lia).
        cbn [Nat.eqb]; rewrite Hlt; reflexivity.
    + cbn [unlift]; rewrite Eax; reflexivity.
  - rewrite lift_prepend, unlift_prepend; simpl.
    assert (Hlist :
      (fix go_list (ts : list tm) : option (list tm) :=
         match ts with
         | [] => Some []
         | u :: us =>
             match unlift ax c u, go_list us with
             | Some u', Some us' => Some (u' :: us')
             | _, _ => None
             end
         end) (map (lift ax 1 c) (c_args cell)) = Some (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      rewrite (IHu ax c), IHus; reflexivity. }
    rewrite Hlist, with_args_with_args, with_args_same, cell_mask_with_args, cell_delta_with_args.
    destruct (Nat.eqb (cell_mask ax cell) 0); [reflexivity |].
    rewrite (IHe ax (c + cell_delta ax cell)); reflexivity.
Qed.

Theorem lift_lift t :
  forall ax k1 k2 c1 c2,
    c1 <= c2 -> c2 <= c1 + k1 ->
    lift ax k2 c2 (lift ax k1 c1 t) = lift ax (k1 + k2) c1 t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros ax k1 k2 c1 c2 Hle1 Hle2.
  - cbn [lift]; destruct (Nat.eqb (co_axis hd) ax) eqn:Eax; simpl.
    + destruct (Z.leb (Z.of_nat c1) (co_index hd)) eqn:Ele1; cbn [lift co_axis co_sort co_index co_offset]; try rewrite Eax; simpl.
      * apply Z.leb_le in Ele1.
        assert (Ele2 : Z.leb (Z.of_nat c2) (co_index hd + Z.of_nat k1) = true)
          by (apply Z.leb_le; lia).
        rewrite Ele2; f_equal; f_equal; lia.
      * apply Z.leb_gt in Ele1.
        assert (Ele2 : Z.leb (Z.of_nat c2) (co_index hd) = false)
          by (apply Z.leb_gt; lia).
        rewrite Ele2; reflexivity.
    + cbn [lift co_axis co_sort co_index co_offset]; try rewrite Eax; reflexivity.
  - rewrite !lift_prepend; simpl.
    rewrite with_args_with_args, cell_mask_with_args, cell_delta_with_args, map_map.
    assert (Hargs : map (fun x => lift ax k2 c2 (lift ax k1 c1 x)) (c_args cell) =
                    map (lift ax (k1 + k2) c1) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      f_equal; [apply IHu; lia | exact IHus]. }
    rewrite Hargs; f_equal.
    destruct (Nat.eqb (cell_mask ax cell) 0); [reflexivity | apply IHe; lia].
Qed.

Theorem lift_lift_comm t :
  forall ax k1 k2 c1 c2,
    c2 <= c1 ->
    lift ax k2 c2 (lift ax k1 c1 t) =
    lift ax k1 (c1 + k2) (lift ax k2 c2 t).
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros ax k1 k2 c1 c2 Hle.
  - cbn [lift]; destruct (Nat.eqb (co_axis hd) ax) eqn:Eax; simpl.
    + destruct (Z.leb (Z.of_nat c1) (co_index hd)) eqn:E1;
        destruct (Z.leb (Z.of_nat c2) (co_index hd)) eqn:E2;
        cbn [lift co_axis co_sort co_index co_offset]; try rewrite Eax; simpl.
      * apply Z.leb_le in E1; apply Z.leb_le in E2.
        assert (E3 : Z.leb (Z.of_nat c2) (co_index hd + Z.of_nat k1) = true) by (apply Z.leb_le; lia).
        assert (E4 : Z.leb (Z.of_nat (c1 + k2)) (co_index hd + Z.of_nat k2) = true) by (apply Z.leb_le; lia).
        rewrite E3, E4; f_equal; f_equal; lia.
      * apply Z.leb_le in E1; apply Z.leb_gt in E2; lia.
      * apply Z.leb_gt in E1; apply Z.leb_le in E2.
        assert (E3 : Z.leb (Z.of_nat c2) (co_index hd) = true) by (apply Z.leb_le; lia).
        assert (E4 : Z.leb (Z.of_nat (c1 + k2)) (co_index hd + Z.of_nat k2) = false) by (apply Z.leb_gt; lia).
        rewrite E3, E4; reflexivity.
      * apply Z.leb_gt in E1; apply Z.leb_gt in E2.
        assert (E3 : Z.leb (Z.of_nat c2) (co_index hd) = false) by (apply Z.leb_gt; lia).
        assert (E4 : Z.leb (Z.of_nat (c1 + k2)) (co_index hd) = false) by (apply Z.leb_gt; lia).
        rewrite E3, E4; reflexivity.
    + cbn [lift co_axis co_sort co_index co_offset]; try rewrite Eax; reflexivity.
  - rewrite !lift_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args, !map_map.
    assert (Hargs : map (fun x => lift ax k2 c2 (lift ax k1 c1 x)) (c_args cell) =
                    map (fun x => lift ax k1 (c1 + k2) (lift ax k2 c2 x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      f_equal; [apply IHu; lia | exact IHus]. }
    rewrite Hargs; f_equal.
    destruct (Nat.eqb (cell_mask ax cell) 0); [reflexivity |].
    replace ((c1 + k2) + cell_delta ax cell) with
            ((c1 + cell_delta ax cell) + k2) by lia.
    apply IHe; lia.
Qed.

Theorem lift_comm_axes t :
  forall ax1 ax2 k1 k2 c1 c2,
    ax1 <> ax2 ->
    lift ax1 k1 c1 (lift ax2 k2 c2 t) =
    lift ax2 k2 c2 (lift ax1 k1 c1 t).
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros ax1 ax2 k1 k2 c1 c2 Hneq.
  - cbn [lift].
    destruct (Nat.eqb (co_axis hd) ax2) eqn:E2;
      destruct (Nat.eqb (co_axis hd) ax1) eqn:E1; simpl.
    + apply Nat.eqb_eq in E1; apply Nat.eqb_eq in E2; congruence.
    + destruct (Z.leb (Z.of_nat c2) (co_index hd)); cbn [lift co_axis co_sort co_index co_offset];
        try rewrite E1; try rewrite E2; reflexivity.
    + destruct (Z.leb (Z.of_nat c1) (co_index hd)); cbn [lift co_axis co_sort co_index co_offset];
        try rewrite E1; try rewrite E2; reflexivity.
    + cbn [lift co_axis co_sort co_index co_offset]; try rewrite E1; try rewrite E2; reflexivity.
  - rewrite !lift_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args, !map_map.
    assert (Hargs : map (fun x => lift ax1 k1 c1 (lift ax2 k2 c2 x)) (c_args cell) =
                    map (fun x => lift ax2 k2 c2 (lift ax1 k1 c1 x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity | f_equal; auto]. }
    rewrite Hargs; f_equal.
    destruct (Nat.eqb (cell_mask ax2 cell) 0);
      destruct (Nat.eqb (cell_mask ax1 cell) 0); auto.
Qed.

Lemma lift_splice ax k c hd p :
  lift ax k c (splice_tm hd p) = splice_tm hd (lift ax k c p).
Proof.
  revert c; destruct p as [cs hd_p]; induction cs as [|cell rest IH]; intros c.
  - cbn [splice_tm lift splice_coord co_axis co_index co_sort co_offset].
    destruct (andb (Nat.eqb (co_axis hd_p) ax) (Z.leb (Z.of_nat c) (co_index hd_p)));
      reflexivity.
  - change (Node (cell :: rest) hd_p) with (cell |> Node rest hd_p).
    change (splice_tm hd (cell |> Node rest hd_p)) with (cell |> splice_tm hd (Node rest hd_p)).
    rewrite !lift_prepend.
    destruct (Nat.eqb (cell_mask ax cell) 0); [reflexivity |].
    rewrite IH; destruct (lift ax k (c + cell_delta ax cell) (Node rest hd_p)); reflexivity.
Qed.

Lemma wf_struct_lift t :
  forall ax k c,
    (ax = 2 \/ ax = 4) ->
    wf_struct t -> wf_struct (lift ax k c t).
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros ax k c Hax Hw.
  - cbn [wf_struct lift] in Hw |- *.
    destruct (Nat.eqb (co_axis hd) ax) eqn:Eax; simpl; [| exact Hw].
    apply Nat.eqb_eq in Eax.
    destruct (Z.leb (Z.of_nat c) (co_index hd)) eqn:Ele; [| exact Hw].
    apply Z.leb_le in Ele.
    apply H_coord_set_index; [exact Hw | lia | lia].
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite lift_prepend; apply wf_struct_prepend.
    split; [rewrite H_cell_with_args by apply length_map; exact Hc |].
    split.
    + simpl; induction IHargs as [|u us IHu Htail IHus]; [constructor |].
      inversion Hargs as [| ? ? Hu Hus]; subst; simpl.
      constructor; [apply IHu; assumption | exact (IHus Hus)].
    + destruct (Nat.eqb (cell_mask ax cell) 0); [exact He | apply IHe; assumption].
Qed.

Lemma lift_2_scoped_id t :
  forall sigma l1 m l3 n k c,
    H_scoped sigma l1 m l3 n t = 0 ->
    m <= c ->
    lift 2 k c t = t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n k c H Hm.
  - cbn [H_scoped length] in H; cbn [lift].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; simpl; [| reflexivity].
    apply Nat.eqb_eq in Eax.
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
    assert (Hnn : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; auto).
    unfold H_bound in Hb; rewrite Eax in Hb; simpl in Hb.
    assert (Ele : Z.leb (Z.of_nat c) (co_index hd) = false) by (apply Z.leb_gt; lia).
    rewrite Ele; reflexivity.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H; rewrite lift_prepend.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 n (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell)) e = 0) by lia.
    apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
    assert (Hmap : map (lift 2 k c) (c_args cell) = c_args cell).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      f_equal; [eapply IHu; eauto | exact (IHus Hus)]. }
    rewrite Hmap, with_args_same, cell_mask_2.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
    f_equal; eapply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_4_scoped_id t :
  forall sigma l1 m l3 n k c,
    H_scoped sigma l1 m l3 n t = 0 ->
    n <= c ->
    lift 4 k c t = t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n k c H Hn.
  - cbn [H_scoped length] in H; cbn [lift].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; simpl; [| reflexivity].
    apply Nat.eqb_eq in Eax.
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
    assert (Hnn : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; auto).
    unfold H_bound in Hb; rewrite Eax in Hb; simpl in Hb.
    assert (Ele : Z.leb (Z.of_nat c) (co_index hd) = false) by (apply Z.leb_gt; lia).
    rewrite Ele; reflexivity.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H; rewrite lift_prepend.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 n (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell)) e = 0) by lia.
    apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
    assert (Hmap : map (lift 4 k c) (c_args cell) = c_args cell).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      f_equal; [eapply IHu; eauto | exact (IHus Hus)]. }
    rewrite Hmap, with_args_same, cell_mask_4.
    destruct (cell_mask_constraints cell Hc) as [_ [_ [_ [Bk4 _]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
    f_equal; eapply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_4_stage_id l1 m l3 n k c p :
  H_scoped 1 l1 m l3 n p = 0 -> lift 4 k c p = p.
Proof.
  intros H; apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in H.
  eapply lift_4_scoped_id; [exact H | lia].
Qed.

Theorem H_scoped_lift_2 t :
  forall sigma l1 m l3 n k c,
    H_scoped sigma l1 m l3 n t = 0 ->
    H_scoped sigma l1 (m + k) l3 n (lift 2 k c t) = 0.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n k c H.
  - cbn [lift].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; cbn [andb].
    + apply Nat.eqb_eq in Eax.
      destruct (Z.leb (Z.of_nat c) (co_index hd)) eqn:Ele.
      * apply Z.leb_le in Ele.
        cbn [H_scoped length] in H.
        assert (Hc : H_coord hd = 0) by lia.
        assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
        set (hd' := mkCoord (co_sort hd) (co_axis hd)
                            (co_index hd + Z.of_nat k) (co_offset hd)).
        assert (Hc' : H_coord hd' = 0)
          by (unfold hd'; apply H_coord_set_index; [exact Hc | auto | lia]).
        assert (Hnn : (0 <= co_index hd)%Z) by lia.
        assert (Hb' : H_bound l1 (m + k) l3 n hd' = 0).
        { unfold H_bound in Hb |- *; unfold hd'; cbn [co_axis co_index].
          rewrite Eax in Hb |- *; simpl in Hb |- *.
          rewrite Z2Nat.inj_add by lia; rewrite Nat2Z.id; lia. }
        change (sigma - 1 + sigma * 0 +
                  (H_coord hd' + H_bound l1 (m + k) l3 n hd' +
                  (1 - sigma) * (1 - co_sort hd) + sigma * co_sort hd) = 0).
        assert (Hc'' : H_coord hd' = 0) by exact Hc'; rewrite Hc'', Hb'; lia.
      * eapply (H_scoped_mono (Node [] hd) sigma l1 m l3 n); try lia; exact H.
    + eapply (H_scoped_mono (Node [] hd) sigma l1 m l3 n); try lia; exact H.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H; rewrite lift_prepend, H_scoped_prepend; simpl.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 n (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell)) e = 0) by lia.
    rewrite H_cell_with_args by apply length_map.
    assert (Hl' : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 (m + k) l3 n
                                (map (lift 2 k c) (c_args cell)) = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
      induction IHargs as [|u us IHu Htail IHus]; simpl; [constructor |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      constructor; [apply IHu; exact Hu | exact (IHus Hus)]. }
    rewrite cell_mask_2.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2 in He |- *; simpl in He |- *.
    + lia.
    + replace (m + k + 0 + Z.to_nat (c_ds cell)) with
              ((m + 0 + Z.to_nat (c_ds cell)) + k) by lia.
      pose proof (IHe 0 (c_k1 cell * l1) (m + 0 + Z.to_nat (c_ds cell))
                        (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell))
                        k (c + cell_delta 2 cell) He) as He'.
      lia.
Qed.

Theorem H_scoped_lift_4 t :
  forall sigma l1 m l3 n k c,
    H_scoped sigma l1 m l3 n t = 0 ->
    H_scoped sigma l1 m l3 (n + k) (lift 4 k c t) = 0.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n k c H.
  - cbn [lift].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; cbn [andb].
    + apply Nat.eqb_eq in Eax.
      destruct (Z.leb (Z.of_nat c) (co_index hd)) eqn:Ele.
      * apply Z.leb_le in Ele.
        cbn [H_scoped length] in H.
        assert (Hc : H_coord hd = 0) by lia.
        assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
        set (hd' := mkCoord (co_sort hd) (co_axis hd)
                            (co_index hd + Z.of_nat k) (co_offset hd)).
        assert (Hc' : H_coord hd' = 0)
          by (unfold hd'; apply H_coord_set_index; [exact Hc | auto | lia]).
        assert (Hnn : (0 <= co_index hd)%Z) by lia.
        assert (Hb' : H_bound l1 m l3 (n + k) hd' = 0).
        { unfold H_bound in Hb |- *; unfold hd'; cbn [co_axis co_index].
          rewrite Eax in Hb |- *; simpl in Hb |- *.
          rewrite Z2Nat.inj_add by lia; rewrite Nat2Z.id; lia. }
        change (sigma - 1 + sigma * 0 +
                  (H_coord hd' + H_bound l1 m l3 (n + k) hd' +
                  (1 - sigma) * (1 - co_sort hd) + sigma * co_sort hd) = 0).
        assert (Hc'' : H_coord hd' = 0) by exact Hc'; rewrite Hc'', Hb'; lia.
      * eapply (H_scoped_mono (Node [] hd) sigma l1 m l3 n); try lia; exact H.
    + eapply (H_scoped_mono (Node [] hd) sigma l1 m l3 n); try lia; exact H.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H; rewrite lift_prepend, H_scoped_prepend; simpl.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 n (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell)) e = 0) by lia.
    rewrite H_cell_with_args by apply length_map.
    assert (Hl' : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 (n + k)
                                (map (lift 4 k c) (c_args cell)) = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
      induction IHargs as [|u us IHu Htail IHus]; simpl; [constructor |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      constructor; [apply IHu; exact Hu | exact (IHus Hus)]. }
    rewrite cell_mask_4.
    destruct (cell_mask_constraints cell Hc) as [_ [_ [_ [Bk4 _]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4 in He |- *; simpl in He |- *.
    + lia.
    + replace (n + k + 0 + Z.to_nat (c_dt cell)) with
              ((n + 0 + Z.to_nat (c_dt cell)) + k) by lia.
      pose proof (IHe 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                        (c_k3 cell * l3) (n + 0 + Z.to_nat (c_dt cell))
                        k (c + cell_delta 4 cell) He) as He'.
      lia.
Qed.

Lemma wf_raw_lift ax k c t :
  (ax = 2 \/ ax = 4) -> wf_raw t -> wf_raw (lift ax k c t).
Proof.
  intros [-> | ->] [m [n H]].
  - exists (m + k), n; apply H_scoped_lift_2, H.
  - exists m, (n + k); apply H_scoped_lift_4, H.
Qed.

(** ** 5. Algebra and Scope Preservation of [sub_at] and [sub] *)

(** Pulling [cell' |>] outside the mask test keeps [_ |> _] at the top level! *)
Lemma sub_at_prepend ax p d2 d4 cell e :
  sub_at ax p d2 d4 (cell |> e) =
  with_args (map (sub_at ax p d2 d4) (c_args cell)) cell |>
    (if Nat.eqb (cell_mask ax cell) 0
     then e
     else sub_at ax p (c_k2 cell * d2 + Z.to_nat (c_ds cell))
                      (c_k4 cell * d4 + Z.to_nat (c_dt cell)) e).
Proof.
  destruct e as [rest hd]; cbn [prepend_cell sub_at].
  assert (E : (fix go_list (e2 e4 : nat) (ts : list tm) {struct ts} : list tm :=
                 match ts with
                 | [] => []
                 | u :: us => sub_at ax p e2 e4 u :: go_list e2 e4 us
                 end) d2 d4 (c_args cell) =
              map (sub_at ax p d2 d4) (c_args cell)).
  { induction (c_args cell) as [|u us IH]; simpl; [reflexivity | f_equal; exact IH]. }
  rewrite E; destruct (Nat.eqb (cell_mask ax cell) 0); reflexivity.
Qed.

Lemma sub_2_eq p c t : sub 2 p c t = sub_at 2 p c 0 t.
Proof. unfold sub, eq_nat_ind; simpl; rewrite Nat.add_0_r; reflexivity. Qed.

Lemma sub_4_eq p c t : sub 4 p c t = sub_at 4 p 0 c t.
Proof. unfold sub, eq_nat_ind; simpl; rewrite Nat.add_0_r; reflexivity. Qed.

Lemma sub_at_2_d4_irrel p t :
  forall d2 d4 d4', sub_at 2 p d2 d4 t = sub_at 2 p d2 d4' t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros d2 d4 d4'.
  - reflexivity.
  - rewrite !sub_at_prepend.
    assert (Hmap : map (sub_at 2 p d2 d4) (c_args cell) =
                   map (sub_at 2 p d2 d4') (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity | f_equal; auto]. }
    rewrite Hmap; f_equal; destruct (Nat.eqb (cell_mask 2 cell) 0); [reflexivity | apply IHe].
Qed.

Lemma sub_at_2_scoped_id p t :
  forall sigma l1 m l3 n d2 d4,
    H_scoped sigma l1 m l3 n t = 0 ->
    m <= d2 ->
    sub_at 2 p d2 d4 t = t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n d2 d4 H Hm.
  - cbn [H_scoped length] in H; cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; [| reflexivity].
    apply Nat.eqb_eq in Eax.
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
    assert (Hnn : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; auto).
    unfold H_bound in Hb; rewrite Eax in Hb; simpl in Hb.
    assert (Hlt : Z.ltb (co_index hd) (Z.of_nat d2) = true) by (apply Z.ltb_lt; lia).
    cbn [Nat.eqb]; rewrite Hlt; reflexivity.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H; rewrite sub_at_prepend.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 n (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell)) e = 0) by lia.
    apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
    assert (Hmap : map (sub_at 2 p d2 d4) (c_args cell) = c_args cell).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hl as [| ? ? Hu Hus]; subst; f_equal; [eapply IHu; eauto | exact (IHus Hus)]. }
    rewrite Hmap, with_args_same, cell_mask_2.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
    f_equal; eapply IHe; [exact He | lia].
Qed.

Lemma sub_at_4_scoped_id p t :
  forall sigma l1 m l3 n d2 d4,
    H_scoped sigma l1 m l3 n t = 0 ->
    n <= d4 ->
    sub_at 4 p d2 d4 t = t.
Proof.
  induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma l1 m l3 n d2 d4 H Hn.
  - cbn [H_scoped length] in H; cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; [| reflexivity].
    apply Nat.eqb_eq in Eax.
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 m l3 n hd = 0) by lia.
    assert (Hnn : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; auto).
    unfold H_bound in Hb; rewrite Eax in Hb; simpl in Hb.
    assert (Hlt : Z.ltb (co_index hd) (Z.of_nat d4) = true) by (apply Z.ltb_lt; lia).
    cbn [Nat.eqb]; rewrite Hlt; reflexivity.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
    rewrite H_scoped_prepend in H; rewrite sub_at_prepend.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 m l3 n (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * m + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * n + Z.to_nat (c_dt cell)) e = 0) by lia.
    apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
    assert (Hmap : map (sub_at 4 p d2 d4) (c_args cell) = c_args cell).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hl as [| ? ? Hu Hus]; subst; f_equal; [eapply IHu; eauto | exact (IHus Hus)]. }
    rewrite Hmap, with_args_same, cell_mask_4.
    destruct (cell_mask_constraints cell Hc) as [_ [_ [_ [Bk4 _]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
    f_equal; eapply IHe; [exact He | lia].
Qed.

Lemma sub_at_4_stage_id p d2 d4 l1 m l3 n q :
  H_scoped 1 l1 m l3 n q = 0 -> sub_at 4 p d2 d4 q = q.
Proof.
  intros H; apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in H.
  eapply sub_at_4_scoped_id; [exact H | lia].
Qed.

Lemma wf_struct_sub_at_4 p t :
  wf_struct p -> wf_struct t ->
  forall d2 d4, wf_struct (sub_at 4 p d2 d4 t).
Proof.
  intros Hwp Hwt; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros d2 d4.
  - cbn [wf_struct sub_at] in Hwt |- *.
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; [| exact Hwt].
    apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
    destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt; [exact Hwt |].
    destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
    + rewrite splice_tm_axis4_id by assumption.
      apply wf_struct_lift; [auto | apply wf_struct_lift; auto].
    + apply Z.ltb_ge in Elt; apply Z.eqb_neq in Eeq.
      apply H_coord_set_index; [exact Hwt | auto | lia].
  - apply wf_struct_prepend in Hwt as [Hc [Hargs He]].
    rewrite sub_at_prepend; apply wf_struct_prepend.
    split; [rewrite H_cell_with_args by apply length_map; exact Hc |].
    split.
    + simpl; induction IHargs as [|u us IHu Htail IHus]; [constructor |].
      inversion Hargs as [| ? ? Hu Hus]; subst; simpl.
      constructor; [apply IHu; exact Hu | exact (IHus Hus)].
    + destruct (Nat.eqb (cell_mask 4 cell) 0); [exact He | apply IHe; exact He].
Qed.

Lemma wf_struct_sub_at_2 p l1 mp t :
  H_scoped 1 l1 mp 0 0 p = 0 -> wf_struct t ->
  forall d2 d4, wf_struct (sub_at 2 p d2 d4 t).
Proof.
  intros Hp Hwt; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros d2 d4.
  - cbn [wf_struct sub_at] in Hwt |- *.
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; [| exact Hwt].
    apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
    destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt; [exact Hwt |].
    destruct (Z.eqb (co_index hd) (Z.of_nat d2)) eqn:Eeq.
    + pose proof (H_scoped_lift_2 _ _ _ _ _ _ d2 0 Hp) as Hp'.
      destruct (H_scoped_stage_inv 1 l1 (mp + d2) 0 0 _ eq_refl Hp')
        as [hd_p [-> [Esp [Hcp _]]]].
      cbn [splice_tm wf_struct]; apply H_coord_splice; auto.
    + apply Z.ltb_ge in Elt; apply Z.eqb_neq in Eeq.
      apply H_coord_set_index; [exact Hwt | auto | lia].
  - apply wf_struct_prepend in Hwt as [Hc [Hargs He]].
    rewrite sub_at_prepend; apply wf_struct_prepend.
    split; [rewrite H_cell_with_args by apply length_map; exact Hc |].
    split.
    + simpl; induction IHargs as [|u us IHu Htail IHus]; [constructor |].
      inversion Hargs as [| ? ? Hu Hus]; subst; simpl.
      constructor; [apply IHu; exact Hu | exact (IHus Hus)].
    + destruct (Nat.eqb (cell_mask 2 cell) 0); [exact He | apply IHe; exact He].
Qed.

Theorem H_scoped_sub_at_4 p l1 mp l3 np :
  H_scoped 0 l1 mp l3 np p = 0 ->
  forall t sigma d2 d4 mt nt,
    H_scoped sigma l1 mt l3 nt t = 0 ->
    H_scoped sigma l1 (Nat.max mt (mp + d2)) l3 (Nat.max (nt - 1) (np + d4))
             (sub_at 4 p d2 d4 t) = 0.
Proof.
  intros Hp t; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma d2 d4 mt nt Ht.
  - cbn [H_scoped length] in Ht; cbn [sub_at].
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 mt l3 nt hd = 0) by lia.
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax.
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      assert (Hnn : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; auto).
      destruct (H_coord_axis4_inv hd Hc Eax) as [Es Eo].
      assert (Esig : sigma = 0) by (rewrite Es in Ht; lia).
      subst sigma.
      destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt.
      * apply Z.ltb_lt in Elt; cbn [H_scoped length]; unfold H_bound in Hb |- *;
          rewrite Eax in Hb |- *; simpl in Hb |- *; rewrite Es, Hc; cbn; lia.
      * destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
        -- rewrite splice_tm_axis4_id by assumption.
           pose proof (H_scoped_lift_2 _ _ _ _ _ _ d2 0
                         (H_scoped_lift_4 _ _ _ _ _ _ d4 0 Hp)) as Hp'.
           eapply H_scoped_mono; [| | | | exact Hp']; lia.
        -- apply Z.ltb_ge in Elt; apply Z.eqb_neq in Eeq.
           cbn [H_scoped length].
           assert (Hc' : H_coord (mkCoord (co_sort hd) (co_axis hd)
                                          (co_index hd - 1) (co_offset hd)) = 0)
             by (apply H_coord_set_index; [exact Hc | auto | lia]).
           unfold H_bound in Hb |- *; simpl; rewrite Eax in Hb |- *; simpl in Hb |- *.
           rewrite Eax in Hc'; rewrite Hc', Es; cbn; rewrite Z2Nat.inj_sub by lia; lia.
    + assert (E4 : eq_nat_ind 4 (co_axis hd) = 0)
        by (apply eq_nat_ind_neq; apply Nat.eqb_neq in Eax; congruence).
      assert (HB : H_bound l1 (Nat.max mt (mp+d2)) l3 (Nat.max (nt-1) (np+d4)) hd <=
                   H_bound l1 mt l3 nt hd).
      { unfold H_bound; rewrite E4; cbn [Nat.mul]; repeat apply Nat.add_le_mono; try apply Nat.mul_le_mono_l; lia. }
      cbn [H_scoped length]; lia.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in Ht; lia].
    rewrite H_scoped_prepend in Ht; rewrite sub_at_prepend, H_scoped_prepend; simpl.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 mt l3 nt (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * mt + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * nt + Z.to_nat (c_dt cell)) e = 0) by lia.
    rewrite H_cell_with_args by apply length_map.
    assert (Hl' : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell))
                                l1 (Nat.max mt (mp + d2)) l3 (Nat.max (nt - 1) (np + d4))
                                (map (sub_at 4 p d2 d4) (c_args cell)) = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
      induction IHargs as [|u us IHu Htail IHus]; simpl; [constructor |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      constructor; [apply IHu; exact Hu | exact (IHus Hus)]. }
    rewrite cell_mask_4.
    destruct (cell_mask_constraints cell Hc) as [Bk1 [Bk2 [Bk3 [Bk4 [L21 [L31 [L42 [L43 _]]]]]]]].
    destruct Bk4 as [Ek4 | Ek4].
    + rewrite Ek4 in He |- *; simpl in He |- *.
      assert (He' : H_scoped 0 (c_k1 cell * l1)
                               (c_k2 cell * Nat.max mt (mp + d2) + Z.to_nat (c_ds cell))
                               (c_k3 cell * l3) (Z.to_nat (c_dt cell)) e = 0).
      { eapply H_scoped_mono; [| | | | exact He]; lia. }
      lia.
    + assert (c_k1 cell = 1 /\ c_k2 cell = 1 /\ c_k3 cell = 1) as [Ek1 [Ek2 Ek3]] by lia.
      rewrite Ek1, Ek2, Ek3, Ek4 in He |- *; simpl in He |- *.
      rewrite !Nat.add_0_r in He |- *.
      pose proof (IHe 0 (d2 + Z.to_nat (c_ds cell)) (d4 + Z.to_nat (c_dt cell))
                        (mt + Z.to_nat (c_ds cell)) (nt + Z.to_nat (c_dt cell)) He) as He_sub.
      assert (He' : H_scoped 0 l1 (Nat.max mt (mp + d2) + Z.to_nat (c_ds cell))
                               l3 (Nat.max (nt - 1) (np + d4) + Z.to_nat (c_dt cell))
                               (sub_at 4 p (d2 + Z.to_nat (c_ds cell))
                                           (d4 + Z.to_nat (c_dt cell)) e) = 0).
      { eapply H_scoped_mono; [| | | | exact He_sub]; lia. }
      repeat rewrite Nat.add_0_r; rewrite Hc, Hl', He'; reflexivity.
Qed.

Theorem H_scoped_sub_at_2 p l1 mp :
  H_scoped 1 l1 mp 0 0 p = 0 ->
  forall t sigma d2 d4 mt l3 nt,
    H_scoped sigma l1 mt l3 nt t = 0 ->
    H_scoped sigma l1 (Nat.max (mt - 1) (mp + d2)) l3 nt
             (sub_at 2 p d2 d4 t) = 0.
Proof.
  intros Hp t; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros sigma d2 d4 mt l3 nt Ht.
  - cbn [H_scoped length] in Ht; cbn [sub_at].
    assert (Hc : H_coord hd = 0) by lia.
    assert (Hb : H_bound l1 mt l3 nt hd = 0) by lia.
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax.
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      assert (Hnn : (0 <= co_index hd)%Z) by (apply H_coord_even_nonneg; auto).
      destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt.
      * apply Z.ltb_lt in Elt.
        assert (Hb' : H_bound l1 (Nat.max (mt-1) (mp+d2)) l3 nt hd = 0)
          by (unfold H_bound in Hb |- *; rewrite Eax in Hb |- *; simpl in Hb |- *; lia).
        cbn [H_scoped length]; rewrite Hb'; lia.
      * destruct (Z.eqb (co_index hd) (Z.of_nat d2)) eqn:Eeq.
        -- pose proof (H_scoped_lift_2 _ _ _ _ _ _ d2 0 Hp) as Hp'.
           destruct (H_scoped_stage_inv 1 l1 (mp + d2) 0 0 _ eq_refl Hp')
             as [hd_p [-> [Esp [Hcp [Hbp Hap]]]]].
           cbn [splice_tm H_scoped length].
           pose proof (H_coord_axis2_sort hd Hc Eax) as Hs_hd.
           assert (Es_sp : co_sort (splice_coord hd hd_p) = co_sort hd)
             by (unfold splice_coord; simpl; rewrite Esp; destruct Hs_hd as [-> | ->]; reflexivity).
           assert (Hc_sp : H_coord (splice_coord hd hd_p) = 0)
             by (apply H_coord_splice; auto).
           assert (Hb_sp : H_bound l1 (Nat.max (mt - 1) (mp + d2)) l3 nt (splice_coord hd hd_p) = 0).
           { assert (E3 : eq_nat_ind 3 (co_axis hd_p) = 0) by (apply eq_nat_ind_neq; lia).
             assert (E4 : eq_nat_ind 4 (co_axis hd_p) = 0) by (apply eq_nat_ind_neq; lia).
             assert (Hle : H_bound l1 (Nat.max (mt - 1) (mp+d2)) l3 nt (splice_coord hd hd_p) <=
                           H_bound l1 (mp+d2) 0 0 hd_p).
             { unfold H_bound, splice_coord; cbn [co_axis co_index]; rewrite E3, E4.
               cbn [Nat.mul]; repeat apply Nat.add_le_mono; try apply Nat.mul_le_mono_l; lia. }
             lia. }
           rewrite Es_sp; lia.
        -- apply Z.ltb_ge in Elt; apply Z.eqb_neq in Eeq.
           cbn [H_scoped length].
           assert (Hc' : H_coord (mkCoord (co_sort hd) (co_axis hd)
                                          (co_index hd - 1) (co_offset hd)) = 0)
             by (apply H_coord_set_index; [exact Hc | auto | lia]).
           set (hd' := mkCoord (co_sort hd) (co_axis hd) (co_index hd - 1) (co_offset hd)).
           assert (Hb' : H_bound l1 (Nat.max (mt-1) (mp+d2)) l3 nt hd' = 0).
           { unfold H_bound in Hb |- *; unfold hd'; cbn [co_axis co_index].
             rewrite Eax in Hb |- *; simpl in Hb |- *; rewrite Z2Nat.inj_sub by lia; lia. }
           change (sigma - 1 + sigma * 0 +
                    (H_coord hd' + H_bound l1 (Nat.max (mt-1) (mp+d2)) l3 nt hd' +
                     (1 - sigma) * (1 - co_sort hd) + sigma * co_sort hd) = 0).
           assert (Hc'' : H_coord hd' = 0) by exact Hc'; rewrite Hc'', Hb'; lia.
    + assert (E2 : eq_nat_ind 2 (co_axis hd) = 0)
        by (apply eq_nat_ind_neq; apply Nat.eqb_neq in Eax; congruence).
      assert (HB : H_bound l1 (Nat.max (mt-1) (mp+d2)) l3 nt hd <= H_bound l1 mt l3 nt hd).
      { unfold H_bound; rewrite E2; cbn [Nat.mul]; repeat apply Nat.add_le_mono; try apply Nat.mul_le_mono_l; lia. }
      cbn [H_scoped length]; lia.
  - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in Ht; lia].
    rewrite H_scoped_prepend in Ht; rewrite sub_at_prepend, H_scoped_prepend; simpl.
    assert (Hc : H_cell cell = 0) by lia.
    assert (Hl : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell)) l1 mt l3 nt (c_args cell) = 0) by lia.
    assert (He : H_scoped 0 (c_k1 cell * l1) (c_k2 cell * mt + Z.to_nat (c_ds cell))
                            (c_k3 cell * l3) (c_k4 cell * nt + Z.to_nat (c_dt cell)) e = 0) by lia.
    rewrite H_cell_with_args by apply length_map.
    assert (Hl' : H_scoped_list (Z.to_nat (c_ds cell * c_ds cell))
                                l1 (Nat.max (mt - 1) (mp + d2)) l3 nt
                                (map (sub_at 2 p d2 d4) (c_args cell)) = 0).
    { apply H_scoped_list_iff; apply H_scoped_list_iff in Hl; try clear H; try clear Ht.
      induction IHargs as [|u us IHu Htail IHus]; simpl; [constructor |].
      inversion Hl as [| ? ? Hu Hus]; subst.
      constructor; [apply IHu; exact Hu | exact (IHus Hus)]. }
    rewrite cell_mask_2.
    destruct (cell_mask_constraints cell Hc) as [Bk1 [Bk2 [_ [_ [L21 _]]]]].
    destruct Bk2 as [Ek2 | Ek2].
    + rewrite Ek2 in He |- *; simpl in He |- *; lia.
    + assert (Ek1 : c_k1 cell = 1) by lia.
      rewrite Ek1, Ek2 in He |- *; simpl in He |- *; rewrite !Nat.add_0_r in He |- *.
      pose proof (IHe 0 (d2 + Z.to_nat (c_ds cell)) (c_k4 cell * d4 + Z.to_nat (c_dt cell))
                        (mt + Z.to_nat (c_ds cell)) (c_k3 cell * l3)
                        (c_k4 cell * nt + Z.to_nat (c_dt cell)) He) as He_sub.
      assert (He' : H_scoped 0 l1 (Nat.max (mt - 1) (mp + d2) + Z.to_nat (c_ds cell))
                               (c_k3 cell * l3) (c_k4 cell * nt + Z.to_nat (c_dt cell))
                               (sub_at 2 p (d2 + Z.to_nat (c_ds cell))
                                           (c_k4 cell * d4 + Z.to_nat (c_dt cell)) e) = 0).
      { eapply H_scoped_mono; [| | | | exact He_sub]; lia. }
      repeat rewrite Nat.add_0_r; rewrite Hc, Hl', He'; reflexivity.
Qed.

Corollary H_scoped_sub_4 l1 m l3 n p t sigma :
  H_scoped 0 l1 m l3 n p = 0 ->
  H_scoped sigma l1 m l3 (S n) t = 0 ->
  H_scoped sigma l1 m l3 n (sub 4 p 0 t) = 0.
Proof.
  intros Hp Ht; rewrite sub_4_eq.
  pose proof (H_scoped_sub_at_4 p l1 m l3 n Hp t sigma 0 0 m (S n) Ht) as H.
  replace (Nat.max m (m + 0)) with m in H by lia.
  replace (Nat.max (S n - 1) (n + 0)) with n in H by lia.
  exact H.
Qed.

Corollary H_scoped_sub_2 l1 m l3 n p t sigma :
  H_scoped 1 l1 m l3 n p = 0 ->
  H_scoped sigma l1 (S m) l3 n t = 0 ->
  H_scoped sigma l1 m l3 n (sub 2 p 0 t) = 0.
Proof.
  intros Hp Ht; rewrite sub_2_eq.
  apply H_scoped_stage_irrel with (l3' := 0) (n' := 0) in Hp.
  pose proof (H_scoped_sub_at_2 p l1 m Hp t sigma 0 0 (S m) l3 n Ht) as H.
  replace (Nat.max (S m - 1) (m + 0)) with m in H by lia.
  exact H.
Qed.

Lemma wf_raw_sub_at_4 p d2 d4 t :
  wf_raw p -> wf_raw t -> wf_raw (sub_at 4 p d2 d4 t).
Proof.
  intros [mp [np Hp]] [mt [nt Ht]].
  eexists; eexists; exact (H_scoped_sub_at_4 p 1 mp 1 np Hp t 0 d2 d4 mt nt Ht).
Qed.

Lemma wf_raw_sub_at_2 p l1 mp d2 d4 t :
  H_scoped 1 l1 mp 0 0 p = 0 -> wf_raw t -> wf_raw (sub_at 2 p d2 d4 t).
Proof.
  intros Hp [mt [nt Ht]].
  assert (Hp1 : H_scoped 1 1 mp 0 0 p = 0).
  { destruct (H_scoped_stage_inv 1 l1 mp 0 0 p eq_refl Hp)
      as [hd [-> [Es [Hc [Hb Ha]]]]].
    cbn [H_scoped length]; rewrite Es, Hc.
    assert (Hle : H_bound 1 mp 0 0 hd <= H_bound l1 mp 0 0 hd).
    { unfold H_bound; repeat apply Nat.add_le_mono; apply Nat.mul_le_mono_l; lia. }
    lia. }
  eexists; eexists; exact (H_scoped_sub_at_2 p 1 mp Hp1 t 0 d2 d4 mt 1 nt Ht).
Qed.

(** ** 6. Cancellation, Distribution, and 4-Way Substitution Commutation *)

Theorem sub_at_lift_cancel_4 p t :
  wf_struct t ->
  forall d2 d4, sub_at 4 p d2 d4 (lift 4 1 d4 t) = t.
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros d2 d4.
  - cbn [lift]; destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      destruct (Z.leb (Z.of_nat d4) (co_index hd)) eqn:Ele; cbn [sub_at];
        rewrite Eax, Nat.eqb_refl.
      * apply Z.leb_le in Ele.
        assert (Elt : Z.ltb (co_index hd + 1) (Z.of_nat d4) = false) by (apply Z.ltb_ge; lia).
        assert (Eeq : Z.eqb (co_index hd + 1) (Z.of_nat d4) = false) by (apply Z.eqb_neq; lia).
        cbn [Nat.eqb co_axis co_index co_sort co_offset]; change (Z.of_nat 1) with 1%Z; rewrite Elt, Eeq; destruct hd; simpl in *; repeat f_equal; lia.
      * apply Z.leb_gt in Ele.
        assert (Elt : Z.ltb (co_index hd) (Z.of_nat d4) = true) by (apply Z.ltb_lt; lia).
        cbn [Nat.eqb co_axis co_index co_sort co_offset]; rewrite Elt; reflexivity.
    + cbn [sub_at]; rewrite Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite lift_prepend, sub_at_prepend; simpl.
    rewrite with_args_with_args, !cell_mask_with_args, !cell_mask_4, map_map.
    assert (Hmap : map (fun x => sub_at 4 p d2 d4 (lift 4 1 d4 x)) (c_args cell) = c_args cell).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; exact Hu | exact (IHus Hus)]. }
    rewrite Hmap, with_args_same.
    destruct (cell_mask_constraints cell Hc) as [_ [_ [_ [Bk4 _]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
    rewrite Nat.add_0_r; f_equal; exact (IHe He _ (d4 + Z.to_nat (c_dt cell))).
Qed.

Theorem sub_at_lift_cancel_2 p t :
  wf_struct t ->
  forall d2 d4, sub_at 2 p d2 d4 (lift 2 1 d2 t) = t.
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros d2 d4.
  - cbn [lift]; destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      destruct (Z.leb (Z.of_nat d2) (co_index hd)) eqn:Ele; cbn [sub_at];
        rewrite Eax, Nat.eqb_refl.
      * apply Z.leb_le in Ele.
        assert (Elt : Z.ltb (co_index hd + 1) (Z.of_nat d2) = false) by (apply Z.ltb_ge; lia).
        assert (Eeq : Z.eqb (co_index hd + 1) (Z.of_nat d2) = false) by (apply Z.eqb_neq; lia).
        cbn [Nat.eqb co_axis co_index co_sort co_offset]; change (Z.of_nat 1) with 1%Z; rewrite Elt, Eeq; destruct hd; simpl in *; repeat f_equal; lia.
      * apply Z.leb_gt in Ele.
        assert (Elt : Z.ltb (co_index hd) (Z.of_nat d2) = true) by (apply Z.ltb_lt; lia).
        cbn [Nat.eqb co_axis co_index co_sort co_offset]; rewrite Elt; reflexivity.
    + cbn [sub_at]; rewrite Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite lift_prepend, sub_at_prepend; simpl.
    rewrite with_args_with_args, !cell_mask_with_args, !cell_mask_2, map_map.
    assert (Hmap : map (fun x => sub_at 2 p d2 d4 (lift 2 1 d2 x)) (c_args cell) = c_args cell).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; exact Hu | exact (IHus Hus)]. }
    rewrite Hmap, with_args_same.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
    rewrite Nat.add_0_r; f_equal; exact (IHe He (d2 + Z.to_nat (c_ds cell)) _).
Qed.

Corollary sub_lift_cancel ax p c t :
  (ax = 2 \/ ax = 4) -> wf_struct t ->
  sub ax p c (lift ax 1 c t) = t.
Proof.
  intros [-> | ->] Hw; [rewrite sub_2_eq; apply sub_at_lift_cancel_2, Hw
                       | rewrite sub_4_eq; apply sub_at_lift_cancel_4, Hw].
Qed.

(** Dependent (eta) cancellation laws on both local axes *)
Theorem sub_var0_lift1_4 B :
  wf_struct B -> sub 4 (tm_btm 0) 0 (lift 4 1 1 B) = B.
Proof.
  rewrite sub_4_eq.
  assert (Hgen : forall t, wf_struct t -> forall d2 d4,
                   sub_at 4 (tm_btm 0) d2 d4 (lift 4 1 (S d4) t) = t).
  { intros t Hwt; induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros d2 d4.
    - cbn [wf_struct] in Hwt; cbn [lift].
      destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; cbn [andb].
      + apply Nat.eqb_eq in Eax.
        destruct (Z.leb (Z.of_nat (S d4)) (co_index hd)) eqn:Ele;
          cbn [sub_at]; rewrite Eax; try rewrite Nat.eqb_refl; cbn [Nat.eqb co_axis co_index co_sort co_offset].
        * apply Z.leb_le in Ele.
          assert (Elt : Z.ltb (co_index hd + 1) (Z.of_nat d4) = false) by (apply Z.ltb_ge; lia).
          assert (Eeq : Z.eqb (co_index hd + 1) (Z.of_nat d4) = false) by (apply Z.eqb_neq; lia).
          cbn [Nat.eqb co_axis co_index co_sort co_offset]; change (Z.of_nat 1) with 1%Z; rewrite Elt, Eeq; destruct hd; simpl in *; repeat f_equal; lia.
        * apply Z.leb_gt in Ele.
          destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt; [reflexivity |].
          apply Z.ltb_ge in Elt.
          assert (Eeq : co_index hd = Z.of_nat d4) by lia.
          rewrite Eeq, Z.eqb_refl.
          rewrite splice_tm_axis4_id by assumption.
          cbn [tm_btm c_btm lift]; simpl.
          destruct (H_coord_axis4_inv hd Hwt Eax) as [Es Eo].
          destruct hd; simpl in *; subst; reflexivity.
      + cbn [sub_at]; rewrite Eax; reflexivity.
    - apply wf_struct_prepend in Hwt as [Hc [Hargs He]].
      rewrite lift_prepend, sub_at_prepend; simpl.
      rewrite with_args_with_args, !cell_mask_with_args, !cell_mask_4, map_map.
      assert (Hmap : map (fun x => sub_at 4 (tm_btm 0) d2 d4 (lift 4 1 (S d4) x)) (c_args cell) =
                     c_args cell).
      { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
        inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; exact Hu | exact (IHus Hus)]. }
      rewrite Hmap, with_args_same.
      destruct (cell_mask_constraints cell Hc) as [_ [_ [_ [Bk4 _]]]].
      destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
      rewrite Nat.add_0_r; f_equal.
      replace (S d4 + cell_delta 4 cell) with (S (d4 + Z.to_nat (c_dt cell)))
        by (unfold cell_delta, cell_disp; simpl; lia).
      exact (IHe He _ (d4 + Z.to_nat (c_dt cell))). }
  intros Hw; exact (Hgen B Hw 0 0).
Qed.

Theorem sub_var0_lift1_2 B :
  wf_struct B -> sub 2 (tm_stage (c_bstg 0 0)) 0 (lift 2 1 1 B) = B.
Proof.
  rewrite sub_2_eq.
  assert (Hgen : forall t, wf_struct t -> forall d2 d4,
                   sub_at 2 (tm_stage (c_bstg 0 0)) d2 d4 (lift 2 1 (S d2) t) = t).
  { intros t Hwt; induction t as [hd | cell e IHargs IHe] using tm_tape_ind; intros d2 d4.
    - cbn [wf_struct] in Hwt; cbn [lift].
      destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; cbn [andb].
      + apply Nat.eqb_eq in Eax.
        destruct (Z.leb (Z.of_nat (S d2)) (co_index hd)) eqn:Ele;
          cbn [sub_at]; rewrite Eax; try rewrite Nat.eqb_refl; cbn [Nat.eqb co_axis co_index co_sort co_offset].
        * apply Z.leb_le in Ele.
          assert (Elt : Z.ltb (co_index hd + 1) (Z.of_nat d2) = false) by (apply Z.ltb_ge; lia).
          assert (Eeq : Z.eqb (co_index hd + 1) (Z.of_nat d2) = false) by (apply Z.eqb_neq; lia).
          cbn [Nat.eqb co_axis co_index co_sort co_offset]; change (Z.of_nat 1) with 1%Z; rewrite Elt, Eeq; destruct hd; simpl in *; repeat f_equal; lia.
        * apply Z.leb_gt in Ele.
          destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt; [reflexivity |].
          apply Z.ltb_ge in Elt.
          assert (Eeq : co_index hd = Z.of_nat d2) by lia.
          rewrite Eeq, Z.eqb_refl; cbn [tm_stage c_to_stage c_bstg lift splice_tm splice_coord]; simpl.
          pose proof (H_coord_axis2_sort hd Hwt Eax) as Hs.
          destruct hd; simpl in *; subst co_axis co_index; destruct Hs as [-> | ->]; unfold splice_coord; simpl; reflexivity.
      + cbn [sub_at]; rewrite Eax; reflexivity.
    - apply wf_struct_prepend in Hwt as [Hc [Hargs He]].
      rewrite lift_prepend, sub_at_prepend; simpl.
      rewrite with_args_with_args, !cell_mask_with_args, !cell_mask_2, map_map.
      assert (Hmap : map (fun x => sub_at 2 (tm_stage (c_bstg 0 0)) d2 d4 (lift 2 1 (S d2) x))
                         (c_args cell) = c_args cell).
      { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
        inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; exact Hu | exact (IHus Hus)]. }
      rewrite Hmap, with_args_same.
      destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
      destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
      rewrite Nat.add_0_r; f_equal.
      replace (S d2 + cell_delta 2 cell) with (S (d2 + Z.to_nat (c_ds cell)))
        by (unfold cell_delta, cell_disp; simpl; lia).
      exact (IHe He (d2 + Z.to_nat (c_ds cell)) _). }
  intros Hw; exact (Hgen B Hw 0 0).
Qed.

(** Distribution of [lift] over [sub_at] *)

Lemma lift_sub_at_4_le p t :
  wf_struct t ->
  forall k c d2 d4,
    c <= d4 ->
    lift 4 k c (sub_at 4 p d2 d4 t) =
    sub_at 4 p d2 (d4 + k) (lift 4 k c t).
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4 Hle.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt.
      * apply Z.ltb_lt in Elt; cbn [lift co_axis co_sort co_index co_offset]; try rewrite Eax; simpl.
        destruct (Z.leb (Z.of_nat c) (co_index hd)) eqn:Ele; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
        -- apply Z.leb_le in Ele.
           assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat (d4 + k)) = true)
             by (apply Z.ltb_lt; lia).
           cbn [co_axis co_index co_sort co_offset Nat.eqb]; rewrite Elt'; reflexivity.
        -- assert (Elt' : Z.ltb (co_index hd) (Z.of_nat (d4 + k)) = true)
             by (apply Z.ltb_lt; lia).
           rewrite Elt'; reflexivity.
      * apply Z.ltb_ge in Elt.
        destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
        -- apply Z.eqb_eq in Eeq.
           assert (Ele : Z.leb (Z.of_nat c) (co_index hd) = true) by (apply Z.leb_le; lia).
           rewrite Ele; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
           assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat (d4 + k)) = false)
             by (apply Z.ltb_ge; lia).
           assert (Eeq' : Z.eqb (co_index hd + Z.of_nat k) (Z.of_nat (d4 + k)) = true)
             by (apply Z.eqb_eq; lia).
           rewrite Elt', Eeq', lift_splice.
           rewrite (splice_tm_axis4_id hd _ Hw Eax).
           assert (Hc' : H_coord (mkCoord (co_sort hd) 4 (co_index hd + Z.of_nat k) (co_offset hd)) = 0).
           { rewrite <- Eax. apply H_coord_set_index; [exact Hw | auto | lia]. }
           rewrite splice_tm_axis4_id by (try exact Hc'; reflexivity).
           rewrite lift_comm_axes by lia.
           f_equal; apply lift_lift; lia.
        -- apply Z.eqb_neq in Eeq.
           assert (Ele1 : Z.leb (Z.of_nat c) (co_index hd) = true) by (apply Z.leb_le; lia).
           assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd - 1) = true) by (apply Z.leb_le; lia).
           rewrite Ele1; cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb]; rewrite Ele2; simpl.
           assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat (d4 + k)) = false)
             by (apply Z.ltb_ge; lia).
           assert (Eeq' : Z.eqb (co_index hd + Z.of_nat k) (Z.of_nat (d4 + k)) = false)
             by (apply Z.eqb_neq; lia).
           rewrite Elt', Eeq'; f_equal; f_equal; lia.
    + cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args,
            !cell_mask_4, !map_map.
    assert (Hmap : map (fun x => lift 4 k c (sub_at 4 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 4 p d2 (d4 + k) (lift 4 k c x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [L21 [_ [L42 _]]]]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
    assert (Ek2 : c_k2 cell = 1) by lia.
    rewrite Ek2; simpl; rewrite !Nat.add_0_r.
    replace (d4 + k + Z.to_nat (c_dt cell)) with (d4 + Z.to_nat (c_dt cell) + k) by lia.
    apply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_sub_at_4_ge p t :
  wf_struct t ->
  forall k c d2 d4,
    d4 <= c ->
    lift 4 k c (sub_at 4 p d2 d4 t) =
    sub_at 4 (lift 4 k (c - d4) p) d2 d4 (lift 4 k (S c) t).
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4 Hle.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; cbn [andb].
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt.
      * apply Z.ltb_lt in Elt.
        assert (Ele1 : Z.leb (Z.of_nat (S c)) (co_index hd) = false) by (apply Z.leb_gt; lia).
        assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd) = false) by (apply Z.leb_gt; lia).
        rewrite Ele1; cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb].
        rewrite Ele2, (proj2 (Z.ltb_lt _ _) Elt); reflexivity.
      * apply Z.ltb_ge in Elt.
        destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
        -- apply Z.eqb_eq in Eeq.
           assert (Ele1 : Z.leb (Z.of_nat (S c)) (co_index hd) = false) by (apply Z.leb_gt; lia).
           rewrite Ele1; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
           assert (Elt' : Z.ltb (co_index hd) (Z.of_nat d4) = false) by (apply Z.ltb_ge; lia).
           rewrite Elt', Eeq, Z.eqb_refl, lift_splice.
           rewrite !splice_tm_axis4_id by assumption.
           rewrite lift_comm_axes by lia; f_equal.
           rewrite (lift_lift_comm p 4 k d4 (c - d4) 0) by lia.
           replace (c - d4 + d4) with c by lia; reflexivity.
        -- apply Z.eqb_neq in Eeq.
           destruct (Z.leb (Z.of_nat (S c)) (co_index hd)) eqn:Ele1.
           ++ apply Z.leb_le in Ele1.
              assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd - 1) = true) by (apply Z.leb_le; lia).
              cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb]; rewrite Ele2; simpl.
              assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat d4) = false)
                by (apply Z.ltb_ge; lia).
              assert (Eeq' : Z.eqb (co_index hd + Z.of_nat k) (Z.of_nat d4) = false)
                by (apply Z.eqb_neq; lia).
              rewrite Elt', Eeq'; f_equal; f_equal; lia.
           ++ apply Z.leb_gt in Ele1.
              assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd - 1) = false) by (apply Z.leb_gt; lia).
              cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb]; rewrite Ele2; simpl.
              assert (Elt' : Z.ltb (co_index hd) (Z.of_nat d4) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq' : Z.eqb (co_index hd) (Z.of_nat d4) = false) by (apply Z.eqb_neq; lia).
              rewrite Elt', Eeq'; reflexivity.
    + cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args,
            !cell_mask_4, !map_map.
    assert (Hmap : map (fun x => lift 4 k c (sub_at 4 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 4 (lift 4 k (c - d4) p) d2 d4 (lift 4 k (S c) x))
                       (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
    assert (Ek2 : c_k2 cell = 1) by lia.
    rewrite Ek2; simpl; rewrite !Nat.add_0_r.
    replace (S c + cell_delta 4 cell) with (S (c + cell_delta 4 cell)) by lia.
    replace (c - d4) with ((c + cell_delta 4 cell) - (d4 + Z.to_nat (c_dt cell)))
      by (unfold cell_delta, cell_disp; simpl; lia).
    apply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_2_sub_at_4_le p t :
  wf_struct t ->
  forall k c d2 d4,
    c <= d2 ->
    lift 2 k c (sub_at 4 p d2 d4 t) =
    sub_at 4 p (d2 + k) d4 (lift 2 k c t).
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4 Hle.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax; rewrite Eax; simpl.
      destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt.
      * cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb andb]; try rewrite Elt; reflexivity.
      * destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
        -- cbn [sub_at co_axis co_index co_sort co_offset Nat.eqb]; try rewrite Elt; try rewrite Eeq; rewrite lift_splice; try rewrite Eax; cbn [Nat.eqb]; f_equal.
           apply lift_lift; lia.
        -- cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb andb]; try rewrite Elt; try rewrite Eeq; reflexivity.
    + destruct (Nat.eqb (co_axis hd) 2) eqn:Eax2; simpl.
      * apply Nat.eqb_eq in Eax2.
        destruct (Z.leb (Z.of_nat c) (co_index hd)); cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; try rewrite Eax2; reflexivity.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args,
            !cell_mask_4, !cell_mask_2, !map_map.
    assert (Hmap : map (fun x => lift 2 k c (sub_at 4 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 4 p (d2 + k) d4 (lift 2 k c x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl.
    + destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; reflexivity.
    + assert (Ek2 : c_k2 cell = 1) by lia.
      rewrite Ek2; simpl; rewrite !Nat.add_0_r.
      replace (d2 + k + Z.to_nat (c_ds cell)) with (d2 + Z.to_nat (c_ds cell) + k) by lia.
      apply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_2_sub_at_4_ge p t :
  wf_struct t ->
  forall k c d2 d4,
    d2 <= c ->
    lift 2 k c (sub_at 4 p d2 d4 t) =
    sub_at 4 (lift 2 k (c - d2) p) d2 d4 (lift 2 k c t).
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4 Hle.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax; rewrite Eax; simpl.
      destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt.
      * cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb andb]; try rewrite Elt; reflexivity.
      * destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
        -- cbn [sub_at co_axis co_index co_sort co_offset Nat.eqb]; try rewrite Elt; try rewrite Eeq; rewrite lift_splice; try rewrite Eax; cbn [Nat.eqb]; f_equal.
           rewrite <- (lift_comm_axes p 2 4 k d4 (c - d2) 0) by lia.
           rewrite (lift_lift_comm _ 2 k d2 (c - d2) 0) by lia.
           replace (c - d2 + d2) with c by lia; reflexivity.
        -- cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb andb]; try rewrite Elt; try rewrite Eeq; reflexivity.
    + destruct (Nat.eqb (co_axis hd) 2) eqn:Eax2; simpl.
      * apply Nat.eqb_eq in Eax2.
        destruct (Z.leb (Z.of_nat c) (co_index hd)); cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; try rewrite Eax2; reflexivity.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args,
            !cell_mask_4, !cell_mask_2, !map_map.
    assert (Hmap : map (fun x => lift 2 k c (sub_at 4 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 4 (lift 2 k (c - d2) p) d2 d4 (lift 2 k c x))
                       (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl.
    + destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; reflexivity.
    + assert (Ek2 : c_k2 cell = 1) by lia.
      rewrite Ek2; simpl; rewrite !Nat.add_0_r.
      replace (c - d2) with ((c + cell_delta 2 cell) - (d2 + Z.to_nat (c_ds cell)))
        by (unfold cell_delta, cell_disp; simpl; lia).
      apply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_sub_at_2_le p t :
  wf_struct t ->
  forall k c d2 d4,
    c <= d2 ->
    lift 2 k c (sub_at 2 p d2 d4 t) =
    sub_at 2 p (d2 + k) d4 (lift 2 k c t).
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4 Hle.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; simpl.
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt.
      * apply Z.ltb_lt in Elt; cbn [lift co_axis co_sort co_index co_offset]; try rewrite Eax; simpl.
        destruct (Z.leb (Z.of_nat c) (co_index hd)) eqn:Ele; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
        -- apply Z.leb_le in Ele.
           assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat (d2 + k)) = true)
             by (apply Z.ltb_lt; lia).
           cbn [co_axis co_index co_sort co_offset Nat.eqb]; rewrite Elt'; reflexivity.
        -- assert (Elt' : Z.ltb (co_index hd) (Z.of_nat (d2 + k)) = true)
             by (apply Z.ltb_lt; lia).
           rewrite Elt'; reflexivity.
      * apply Z.ltb_ge in Elt.
        destruct (Z.eqb (co_index hd) (Z.of_nat d2)) eqn:Eeq.
        -- apply Z.eqb_eq in Eeq.
           assert (Ele : Z.leb (Z.of_nat c) (co_index hd) = true) by (apply Z.leb_le; lia).
           rewrite Ele; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
           assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat (d2 + k)) = false)
             by (apply Z.ltb_ge; lia).
           assert (Eeq' : Z.eqb (co_index hd + Z.of_nat k) (Z.of_nat (d2 + k)) = true)
             by (apply Z.eqb_eq; lia).
           rewrite Elt', Eeq', lift_splice.
           assert (Hsp : forall q, splice_tm (mkCoord (co_sort hd) 2 (co_index hd + Z.of_nat k) (co_offset hd)) q = splice_tm hd q)
             by (intros [cs h]; reflexivity).
           rewrite Hsp; f_equal; apply lift_lift; lia.
        -- apply Z.eqb_neq in Eeq.
           assert (Ele1 : Z.leb (Z.of_nat c) (co_index hd) = true) by (apply Z.leb_le; lia).
           assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd - 1) = true) by (apply Z.leb_le; lia).
           rewrite Ele1; cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb]; rewrite Ele2; simpl.
           assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat (d2 + k)) = false)
             by (apply Z.ltb_ge; lia).
           assert (Eeq' : Z.eqb (co_index hd + Z.of_nat k) (Z.of_nat (d2 + k)) = false)
             by (apply Z.eqb_neq; lia).
           rewrite Elt', Eeq'; f_equal; f_equal; lia.
    + cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args,
            !cell_mask_2, !map_map.
    assert (Hmap : map (fun x => lift 2 k c (sub_at 2 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 2 p (d2 + k) d4 (lift 2 k c x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
    rewrite !Nat.add_0_r.
    replace (d2 + k + Z.to_nat (c_ds cell)) with (d2 + Z.to_nat (c_ds cell) + k) by lia.
    apply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_sub_at_2_ge p t :
  wf_struct t ->
  forall k c d2 d4,
    d2 <= c ->
    lift 2 k c (sub_at 2 p d2 d4 t) =
    sub_at 2 (lift 2 k (c - d2) p) d2 d4 (lift 2 k (S c) t).
Proof.
  intros Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4 Hle.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; cbn [andb].
    + apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
      destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt.
      * apply Z.ltb_lt in Elt.
        assert (Ele1 : Z.leb (Z.of_nat (S c)) (co_index hd) = false) by (apply Z.leb_gt; lia).
        assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd) = false) by (apply Z.leb_gt; lia).
        rewrite Ele1; cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb].
        rewrite Ele2, (proj2 (Z.ltb_lt _ _) Elt); reflexivity.
      * apply Z.ltb_ge in Elt.
        destruct (Z.eqb (co_index hd) (Z.of_nat d2)) eqn:Eeq.
        -- apply Z.eqb_eq in Eeq.
           assert (Ele1 : Z.leb (Z.of_nat (S c)) (co_index hd) = false) by (apply Z.leb_gt; lia).
           rewrite Ele1; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
           assert (Elt' : Z.ltb (co_index hd) (Z.of_nat d2) = false) by (apply Z.ltb_ge; lia).
           rewrite Elt', Eeq, Z.eqb_refl, lift_splice; f_equal.
           rewrite (lift_lift_comm p 2 k d2 (c - d2) 0) by lia.
           replace (c - d2 + d2) with c by lia; reflexivity.
        -- apply Z.eqb_neq in Eeq.
           destruct (Z.leb (Z.of_nat (S c)) (co_index hd)) eqn:Ele1.
           ++ apply Z.leb_le in Ele1.
              assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd - 1) = true) by (apply Z.leb_le; lia).
              cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb]; rewrite Ele2; simpl.
              assert (Elt' : Z.ltb (co_index hd + Z.of_nat k) (Z.of_nat d2) = false)
                by (apply Z.ltb_ge; lia).
              assert (Eeq' : Z.eqb (co_index hd + Z.of_nat k) (Z.of_nat d2) = false)
                by (apply Z.eqb_neq; lia).
              rewrite Elt', Eeq'; f_equal; f_equal; lia.
           ++ apply Z.leb_gt in Ele1.
              assert (Ele2 : Z.leb (Z.of_nat c) (co_index hd - 1) = false) by (apply Z.leb_gt; lia).
              cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; cbn [Nat.eqb andb]; rewrite Ele2; simpl.
              assert (Elt' : Z.ltb (co_index hd) (Z.of_nat d2) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq' : Z.eqb (co_index hd) (Z.of_nat d2) = false) by (apply Z.eqb_neq; lia).
              rewrite Elt', Eeq'; reflexivity.
    + cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite !Eax; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_delta_with_args,
            !cell_mask_2, !map_map.
    assert (Hmap : map (fun x => lift 2 k c (sub_at 2 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 2 (lift 2 k (c - d2) p) d2 d4 (lift 2 k (S c) x))
                       (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
    rewrite !Nat.add_0_r.
    replace (S c + cell_delta 2 cell) with (S (c + cell_delta 2 cell)) by lia.
    replace (c - d2) with ((c + cell_delta 2 cell) - (d2 + Z.to_nat (c_ds cell)))
      by (unfold cell_delta, cell_disp; simpl; lia).
    apply IHe; [exact He | unfold cell_delta, cell_disp; simpl; lia].
Qed.

Lemma lift_4_sub_at_2 p l1 mp t :
  H_scoped 1 l1 mp 0 0 p = 0 ->
  wf_struct t ->
  forall k c d2 d4,
    lift 4 k c (sub_at 2 p d2 d4 t) =
    sub_at 2 p d2 d4 (lift 4 k c t).
Proof.
  intros Hp Hw; induction t as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros k c d2 d4.
  - cbn [wf_struct] in Hw; cbn [sub_at lift].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax2; simpl.
    + apply Nat.eqb_eq in Eax2; rewrite Eax2; simpl.
      destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt.
      * cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; cbn [Nat.eqb andb]; try rewrite Elt; reflexivity.
      * destruct (Z.eqb (co_index hd) (Z.of_nat d2)) eqn:Eeq.
        -- cbn [sub_at co_axis co_index co_sort co_offset Nat.eqb]; try rewrite Elt; try rewrite Eeq; rewrite lift_splice; try rewrite Eax2; cbn [Nat.eqb].
           pose proof (H_scoped_lift_2 _ _ _ _ _ _ d2 0 Hp) as Hp'.
           rewrite (lift_4_stage_id _ _ _ _ _ _ _ Hp'); reflexivity.
        -- cbn [lift sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; cbn [Nat.eqb andb]; try rewrite Elt; try rewrite Eeq; reflexivity.
    + destruct (Nat.eqb (co_axis hd) 4) eqn:Eax4; simpl.
      * apply Nat.eqb_eq in Eax4.
        destruct (Z.leb (Z.of_nat c) (co_index hd)); cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; try rewrite Eax2; reflexivity.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; reflexivity.
  - apply wf_struct_prepend in Hw as [Hc [Hargs He]].
    rewrite sub_at_prepend, !lift_prepend, sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_mask_2, !cell_mask_4, !map_map.
    assert (Hmap : map (fun x => lift 4 k c (sub_at 2 p d2 d4 x)) (c_args cell) =
                   map (fun x => sub_at 2 p d2 d4 (lift 4 k c x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl.
    + assert (Ek4 : c_k4 cell = 0) by lia.
      rewrite Ek4; reflexivity.
    + destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl.
      * apply sub_at_2_d4_irrel.
      * rewrite (IHe He); apply sub_at_2_d4_irrel.
Qed.

Lemma sub_at_splice ax q hd p :
  (co_sort hd <> 1 \/
   exists l1 m l3 n, H_scoped 1 l1 m l3 n p = 0) ->
  forall d2 d4,
    sub_at ax q d2 d4 (splice_tm hd p) =
    splice_tm hd (sub_at ax q d2 d4 p).
Proof.
  intros Hsort; destruct p as [cs hd_p].
  assert (Ha : co_sort hd <> 1 \/ co_sort hd_p = 0).
  { destruct Hsort as [H | [l1 [m [l3 [n H]]]]]; [left; exact H |].
    destruct (H_scoped_stage_inv 1 l1 m l3 n _ eq_refl H) as [hd0 [Heq [Es _]]].
    injection Heq as _ <-; right; exact Es. }
  clear Hsort; induction cs as [|cell rest IH]; intros d2 d4.
  - cbn [splice_tm sub_at]; simpl.
    destruct (Nat.eqb (co_axis hd_p) ax) eqn:Eax; [| reflexivity].
    destruct (Z.ltb (co_index hd_p) _) eqn:Elt; [reflexivity |].
    destruct (Z.eqb (co_index hd_p) _) eqn:Eeq; [| reflexivity].
    match goal with
    | |- splice_tm _ ?qp = splice_tm _ (splice_tm _ ?qp) =>
        destruct qp as [cs_q hd_q]; simpl;
          rewrite (splice_coord_assoc hd hd_p hd_q Ha); reflexivity
    end.
  - change (Node (cell :: rest) hd_p) with (cell |> Node rest hd_p).
    change (splice_tm hd (cell |> Node rest hd_p)) with (cell |> splice_tm hd (Node rest hd_p)).
    rewrite !sub_at_prepend.
    destruct (Nat.eqb (cell_mask ax cell) 0); [reflexivity |].
    rewrite IH; destruct (sub_at ax q _ _ (Node rest hd_p)); reflexivity.
Qed.

(** The 4-way [sub_at] substitution commutation theorems *)

Theorem sub_at_sub_at_4_4 p q b :
  wf_struct p -> wf_struct q -> wf_struct b ->
  forall d2 d4 e2 e4,
    e2 <= d2 -> e4 <= d4 ->
    sub_at 4 p d2 d4 (sub_at 4 q e2 e4 b) =
    sub_at 4 (sub_at 4 p (d2 - e2) (d4 - e4) q) e2 e4 (sub_at 4 p d2 (S d4) b).
Proof.
  intros Hwp Hwq Hwb; induction b as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros d2 d4 e2 e4 He2 He4.
  - cbn [wf_struct] in Hwb; cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax; [| cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; reflexivity].
    apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
    destruct (Z.ltb (co_index hd) (Z.of_nat e4)) eqn:Elt1.
    + apply Z.ltb_lt in Elt1.
      assert (Elt2 : Z.ltb (co_index hd) (Z.of_nat (S d4)) = true) by (apply Z.ltb_lt; lia).
      assert (Elt3 : Z.ltb (co_index hd) (Z.of_nat d4) = true) by (apply Z.ltb_lt; lia).
      rewrite Elt2; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb]; rewrite (proj2 (Z.ltb_lt _ _) Elt1), Elt3; reflexivity.
    + apply Z.ltb_ge in Elt1.
      destruct (Z.eqb (co_index hd) (Z.of_nat e4)) eqn:Eeq1.
      * apply Z.eqb_eq in Eeq1.
        assert (Elt2 : Z.ltb (co_index hd) (Z.of_nat (S d4)) = true) by (apply Z.ltb_lt; lia).
        rewrite Elt2; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
        assert (Elt1' : Z.ltb (co_index hd) (Z.of_nat e4) = false) by (apply Z.ltb_ge; lia).
        rewrite Elt1', Eeq1, Z.eqb_refl, !splice_tm_axis4_id by assumption.
        rewrite lift_sub_at_4_le by (exact Hwq || lia).
        rewrite lift_2_sub_at_4_le by (solve [lia | apply wf_struct_lift; auto]).
        replace (d2 - e2 + e2) with d2 by lia.
        replace (d4 - e4 + e4) with d4 by lia.
        reflexivity.
      * apply Z.eqb_neq in Eeq1.
        destruct (Z.ltb (co_index hd) (Z.of_nat (S d4))) eqn:Elt2.
        -- apply Z.ltb_lt in Elt2.
           cbn [sub_at]; rewrite !Eax; simpl.
           assert (Elt3 : Z.ltb (co_index hd - 1) (Z.of_nat d4) = true) by (apply Z.ltb_lt; lia).
           assert (Elt4 : Z.ltb (co_index hd) (Z.of_nat e4) = false) by (apply Z.ltb_ge; lia).
           assert (Eeq4 : Z.eqb (co_index hd) (Z.of_nat e4) = false) by (apply Z.eqb_neq; lia).
           rewrite Elt3, Elt4, Eeq4; reflexivity.
        -- apply Z.ltb_ge in Elt2.
           destruct (Z.eqb (co_index hd) (Z.of_nat (S d4))) eqn:Eeq2.
           ++ apply Z.eqb_eq in Eeq2.
              cbn [sub_at co_axis co_index co_sort co_offset]; rewrite Eax; cbn [Nat.eqb].
              rewrite (splice_tm_axis4_id hd _ Hwb Eax).
              assert (Elt3 : Z.ltb (co_index hd - 1) (Z.of_nat d4) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq3 : Z.eqb (co_index hd - 1) (Z.of_nat d4) = true) by (apply Z.eqb_eq; lia).
              rewrite Elt3, Eeq3.
              assert (Hc' : H_coord (mkCoord (co_sort hd) 4 (co_index hd - 1) (co_offset hd)) = 0).
              { rewrite <- Eax. apply H_coord_set_index; [exact Hwb | auto | lia]. }
              rewrite splice_tm_axis4_id by (try exact Hc'; reflexivity).
              replace (S d4) with (d4 + 1) by lia.
              rewrite <- (lift_lift p 4 d4 1 0 e4) by lia.
              rewrite (lift_comm_axes _ 2 4 d2 1 0 e4) by lia.
              symmetry; apply sub_at_lift_cancel_4.
              apply wf_struct_lift; [auto | apply wf_struct_lift; auto].
           ++ apply Z.eqb_neq in Eeq2.
              cbn [sub_at]; rewrite !Eax; simpl.
              assert (Elt3 : Z.ltb (co_index hd - 1) (Z.of_nat d4) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq3 : Z.eqb (co_index hd - 1) (Z.of_nat d4) = false) by (apply Z.eqb_neq; lia).
              assert (Elt4 : Z.ltb (co_index hd - 1) (Z.of_nat e4) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq4 : Z.eqb (co_index hd - 1) (Z.of_nat e4) = false) by (apply Z.eqb_neq; lia).
              rewrite Elt3, Eeq3, Elt4, Eeq4; reflexivity.
  - apply wf_struct_prepend in Hwb as [Hc [Hargs He]].
    rewrite !sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_mask_4, !map_map.
    assert (Hmap : map (fun x => sub_at 4 p d2 d4 (sub_at 4 q e2 e4 x)) (c_args cell) =
                   map (fun x => sub_at 4 (sub_at 4 p (d2 - e2) (d4 - e4) q) e2 e4
                                        (sub_at 4 p d2 (S d4) x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
    assert (Ek2 : c_k2 cell = 1) by lia.
    rewrite Ek2; simpl; rewrite !Nat.add_0_r.
    replace (S d4 + Z.to_nat (c_dt cell)) with (S (d4 + Z.to_nat (c_dt cell))) by lia.
    replace (d2 - e2) with ((d2 + Z.to_nat (c_ds cell)) - (e2 + Z.to_nat (c_ds cell))) by lia.
    replace (d4 - e4) with ((d4 + Z.to_nat (c_dt cell)) - (e4 + Z.to_nat (c_dt cell))) by lia.
    apply IHe; [exact He | lia | lia].
Qed.

Theorem sub_at_sub_at_2_2 p l1 mp q l1' mq b :
  H_scoped 1 l1 mp 0 0 p = 0 ->
  H_scoped 1 l1' mq 0 0 q = 0 ->
  wf_struct b ->
  forall d2 d4 e2 e4,
    e2 <= d2 ->
    sub_at 2 p d2 d4 (sub_at 2 q e2 e4 b) =
    sub_at 2 (sub_at 2 p (d2 - e2) 0 q) e2 e4 (sub_at 2 p (S d2) d4 b).
Proof.
  intros Hp Hq Hwb;
    pose proof (H_scoped_wf_struct p 1 l1 mp 0 0 Hp) as Hwp;
    pose proof (H_scoped_wf_struct q 1 l1' mq 0 0 Hq) as Hwq.
  induction b as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros d2 d4 e2 e4 He2.
  - cbn [wf_struct] in Hwb; cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax; [| cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; reflexivity].
    apply Nat.eqb_eq in Eax; cbn [Nat.eqb].
    destruct (Z.ltb (co_index hd) (Z.of_nat e2)) eqn:Elt1.
    + apply Z.ltb_lt in Elt1.
      assert (Elt2 : Z.ltb (co_index hd) (Z.of_nat (S d2)) = true) by (apply Z.ltb_lt; lia).
      assert (Elt3 : Z.ltb (co_index hd) (Z.of_nat d2) = true) by (apply Z.ltb_lt; lia).
      rewrite Elt2; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb]; rewrite (proj2 (Z.ltb_lt _ _) Elt1), Elt3; reflexivity.
    + apply Z.ltb_ge in Elt1.
      destruct (Z.eqb (co_index hd) (Z.of_nat e2)) eqn:Eeq1.
      * apply Z.eqb_eq in Eeq1.
        assert (Elt2 : Z.ltb (co_index hd) (Z.of_nat (S d2)) = true) by (apply Z.ltb_lt; lia).
        rewrite Elt2; cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax; cbn [Nat.eqb].
        assert (Elt1' : Z.ltb (co_index hd) (Z.of_nat e2) = false) by (apply Z.ltb_ge; lia).
        rewrite Elt1', Eeq1, Z.eqb_refl.
        rewrite sub_at_splice by (right; exists l1', (mq + e2), 0, 0; apply H_scoped_lift_2, Hq).
        f_equal.
        rewrite lift_sub_at_2_le by (exact Hwq || lia).
        replace (d2 - e2 + e2) with d2 by lia.
        apply sub_at_2_d4_irrel.
      * apply Z.eqb_neq in Eeq1.
        destruct (Z.ltb (co_index hd) (Z.of_nat (S d2))) eqn:Elt2.
        -- apply Z.ltb_lt in Elt2; cbn [sub_at]; rewrite !Eax; simpl.
           assert (Elt3 : Z.ltb (co_index hd - 1) (Z.of_nat d2) = true) by (apply Z.ltb_lt; lia).
           assert (Elt4 : Z.ltb (co_index hd) (Z.of_nat e2) = false) by (apply Z.ltb_ge; lia).
           assert (Eeq4 : Z.eqb (co_index hd) (Z.of_nat e2) = false) by (apply Z.eqb_neq; lia).
           rewrite Elt3, Elt4, Eeq4; reflexivity.
        -- apply Z.ltb_ge in Elt2.
           destruct (Z.eqb (co_index hd) (Z.of_nat (S d2))) eqn:Eeq2.
           ++ apply Z.eqb_eq in Eeq2; cbn [sub_at]; rewrite Eax; simpl.
              assert (Elt3 : Z.ltb (co_index hd - 1) (Z.of_nat d2) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq3 : Z.eqb (co_index hd - 1) (Z.of_nat d2) = true) by (apply Z.eqb_eq; lia).
              rewrite Elt3, Eeq3.
              replace (S d2) with (d2 + 1) by lia.
              rewrite <- (lift_lift p 2 d2 1 0 e2) by lia.
              rewrite sub_at_splice
                by (right; exists l1, (mp + d2 + 1), 0, 0;
                    apply H_scoped_lift_2, H_scoped_lift_2, Hp).
              rewrite sub_at_lift_cancel_2 by (apply wf_struct_lift; auto).
              destruct (lift 2 d2 0 p); reflexivity.
           ++ apply Z.eqb_neq in Eeq2; cbn [sub_at]; rewrite !Eax; simpl.
              assert (Elt3 : Z.ltb (co_index hd - 1) (Z.of_nat d2) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq3 : Z.eqb (co_index hd - 1) (Z.of_nat d2) = false) by (apply Z.eqb_neq; lia).
              assert (Elt4 : Z.ltb (co_index hd - 1) (Z.of_nat e2) = false) by (apply Z.ltb_ge; lia).
              assert (Eeq4 : Z.eqb (co_index hd - 1) (Z.of_nat e2) = false) by (apply Z.eqb_neq; lia).
              rewrite Elt3, Eeq3, Elt4, Eeq4; reflexivity.
  - apply wf_struct_prepend in Hwb as [Hc [Hargs He]].
    rewrite !sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_mask_2, !map_map.
    assert (Hmap : map (fun x => sub_at 2 p d2 d4 (sub_at 2 q e2 e4 x)) (c_args cell) =
                   map (fun x => sub_at 2 (sub_at 2 p (d2 - e2) 0 q) e2 e4
                                        (sub_at 2 p (S d2) d4 x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 _]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl; [reflexivity |].
    rewrite !Nat.add_0_r.
    replace (S d2 + Z.to_nat (c_ds cell)) with (S (d2 + Z.to_nat (c_ds cell))) by lia.
    replace (d2 - e2) with ((d2 + Z.to_nat (c_ds cell)) - (e2 + Z.to_nat (c_ds cell))) by lia.
    apply IHe; [exact He | lia].
Qed.

Theorem sub_at_sub_at_4_2 p q l1 mq b :
  wf_struct p ->
  H_scoped 1 l1 mq 0 0 q = 0 ->
  wf_struct b ->
  forall d2 d4 e2 e4,
    e2 <= d2 ->
    sub_at 4 p d2 d4 (sub_at 2 q e2 e4 b) =
    sub_at 2 q e2 e4 (sub_at 4 p (S d2) d4 b).
Proof.
  intros Hwp Hq Hwb; induction b as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros d2 d4 e2 e4 He2.
  - cbn [wf_struct] in Hwb; cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 2) eqn:Eax2; simpl.
    + apply Nat.eqb_eq in Eax2; rewrite Eax2; simpl.
      destruct (Z.ltb (co_index hd) (Z.of_nat e2)) eqn:Elt.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; cbn [Nat.eqb]; try rewrite Elt; reflexivity.
      * destruct (Z.eqb (co_index hd) (Z.of_nat e2)) eqn:Eeq.
        -- cbn [sub_at co_axis co_index co_sort co_offset]; cbn [Nat.eqb]; try rewrite Elt; try rewrite Eeq.
           pose proof (H_scoped_lift_2 _ _ _ _ _ _ e2 0 Hq) as Hq'.
           destruct (H_scoped_stage_inv 1 l1 (mq + e2) 0 0 _ eq_refl Hq')
             as [hd_q [-> [_ [_ [_ Haq]]]]].
           cbn [splice_tm sub_at splice_coord]; simpl.
           assert (Eneq : Nat.eqb (co_axis hd_q) 4 = false) by (apply Nat.eqb_neq; lia).
           rewrite Eneq; try rewrite Eax2; reflexivity.
        -- cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; cbn [Nat.eqb]; try rewrite Elt; try rewrite Eeq; reflexivity.
    + destruct (Nat.eqb (co_axis hd) 4) eqn:Eax4; simpl.
      * apply Nat.eqb_eq in Eax4.
        destruct (Z.ltb (co_index hd) (Z.of_nat d4)) eqn:Elt.
        -- cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; cbn [Nat.eqb]; try rewrite Elt; reflexivity.
        -- destruct (Z.eqb (co_index hd) (Z.of_nat d4)) eqn:Eeq.
           ++ cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; cbn [Nat.eqb]; try rewrite Elt; try rewrite Eeq; rewrite !splice_tm_axis4_id by assumption.
              replace (S d2) with (d2 + 1) by lia.
              rewrite <- (lift_lift _ 2 d2 1 0 e2) by lia.
              symmetry; apply sub_at_lift_cancel_2.
              apply wf_struct_lift; [auto | apply wf_struct_lift; auto].
           ++ cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; try rewrite Eax2; cbn [Nat.eqb]; reflexivity.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; try rewrite Eax2; cbn [Nat.eqb]; reflexivity.
  - apply wf_struct_prepend in Hwb as [Hc [Hargs He]].
    rewrite !sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_mask_4, !cell_mask_2, !map_map.
    assert (Hmap : map (fun x => sub_at 4 p d2 d4 (sub_at 2 q e2 e4 x)) (c_args cell) =
                   map (fun x => sub_at 2 q e2 e4 (sub_at 4 p (S d2) d4 x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl.
    + destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; reflexivity.
    + assert (Ek2 : c_k2 cell = 1) by lia.
      rewrite Ek2; simpl; rewrite !Nat.add_0_r.
      replace (S d2 + Z.to_nat (c_ds cell)) with (S (d2 + Z.to_nat (c_ds cell))) by lia.
      apply IHe; [exact He | lia].
Qed.

Theorem sub_at_sub_at_2_4 p l1 mp q b :
  H_scoped 1 l1 mp 0 0 p = 0 ->
  wf_struct q ->
  wf_struct b ->
  forall d2 d4 e2 e4,
    e2 <= d2 ->
    sub_at 2 p d2 d4 (sub_at 4 q e2 e4 b) =
    sub_at 4 (sub_at 2 p (d2 - e2) 0 q) e2 e4 (sub_at 2 p d2 d4 b).
Proof.
  intros Hp Hwq Hwb; induction b as [hd | cell e IHargs IHe] using tm_tape_ind;
    intros d2 d4 e2 e4 He2.
  - cbn [wf_struct] in Hwb; cbn [sub_at].
    destruct (Nat.eqb (co_axis hd) 4) eqn:Eax4; simpl.
    + apply Nat.eqb_eq in Eax4; rewrite Eax4; simpl.
      destruct (Z.ltb (co_index hd) (Z.of_nat e4)) eqn:Elt.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; cbn [Nat.eqb]; try rewrite Elt; reflexivity.
      * destruct (Z.eqb (co_index hd) (Z.of_nat e4)) eqn:Eeq.
        -- cbn [sub_at co_axis co_index co_sort co_offset]; cbn [Nat.eqb]; try rewrite Elt; try rewrite Eeq; rewrite !splice_tm_axis4_id by assumption.
           rewrite (lift_4_sub_at_2 p l1 mp q Hp Hwq).
           rewrite lift_sub_at_2_le by (solve [lia | apply wf_struct_lift; auto]).
           replace (d2 - e2 + e2) with d2 by lia.
           rewrite Eax4; cbn [Nat.eqb]; apply sub_at_2_d4_irrel.
        -- cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; cbn [Nat.eqb]; try rewrite Elt; try rewrite Eeq; reflexivity.
    + destruct (Nat.eqb (co_axis hd) 2) eqn:Eax2; simpl.
      * apply Nat.eqb_eq in Eax2.
        destruct (Z.ltb (co_index hd) (Z.of_nat d2)) eqn:Elt.
        -- cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; cbn [Nat.eqb]; reflexivity.
        -- destruct (Z.eqb (co_index hd) (Z.of_nat d2)) eqn:Eeq.
           ++ pose proof (H_scoped_lift_2 _ _ _ _ _ _ d2 0 Hp) as Hp'.
              destruct (H_scoped_stage_inv 1 l1 (mp + d2) 0 0 _ eq_refl Hp')
                as [hd_p [-> [_ [_ [_ Hap]]]]].
              cbn [splice_tm sub_at splice_coord]; simpl.
              assert (Eneq : Nat.eqb (co_axis hd_p) 4 = false) by (apply Nat.eqb_neq; lia).
              rewrite Eneq; try rewrite Eax2; reflexivity.
           ++ cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax2; cbn [Nat.eqb]; reflexivity.
      * cbn [sub_at co_axis co_index co_sort co_offset]; try rewrite Eax4; try rewrite Eax2; cbn [Nat.eqb]; reflexivity.
  - apply wf_struct_prepend in Hwb as [Hc [Hargs He]].
    rewrite !sub_at_prepend; simpl.
    rewrite !with_args_with_args, !cell_mask_with_args, !cell_mask_2, !cell_mask_4, !map_map.
    assert (Hmap : map (fun x => sub_at 2 p d2 d4 (sub_at 4 q e2 e4 x)) (c_args cell) =
                   map (fun x => sub_at 4 (sub_at 2 p (d2 - e2) 0 q) e2 e4
                                        (sub_at 2 p d2 d4 x)) (c_args cell)).
    { induction IHargs as [|u us IHu Htail IHus]; simpl; [reflexivity |].
      inversion Hargs as [| ? ? Hu Hus]; subst; f_equal; [apply IHu; auto | exact (IHus Hus)]. }
    rewrite Hmap; f_equal.
    destruct (cell_mask_constraints cell Hc) as [_ [Bk2 [_ [Bk4 [_ [_ [L42 _]]]]]]].
    destruct Bk2 as [Ek2 | Ek2]; rewrite Ek2; simpl.
    + assert (Ek4 : c_k4 cell = 0) by lia; rewrite Ek4; reflexivity.
    + destruct Bk4 as [Ek4 | Ek4]; rewrite Ek4; simpl; [reflexivity |].
      rewrite !Nat.add_0_r.
      replace (d2 - e2) with ((d2 + Z.to_nat (c_ds cell)) - (e2 + Z.to_nat (c_ds cell))) by lia.
      apply IHe; [exact He | lia].
Qed.

(** Specializations to [sub ax_c q 0 b] used directly in [pstep_sub_at] *)

Corollary sub_at_sub_zero_4_4 p q b d2 d4 :
  wf_struct p -> wf_struct q -> wf_struct b ->
  sub_at 4 p d2 d4 (sub 4 q 0 b) =
  sub 4 (sub_at 4 p d2 d4 q) 0 (sub_at 4 p d2 (S d4) b).
Proof.
  intros Hwp Hwq Hwb; rewrite !sub_4_eq.
  pose proof (sub_at_sub_at_4_4 p q b Hwp Hwq Hwb d2 d4 0 0
                (Nat.le_0_l d2) (Nat.le_0_l d4)) as H.
  rewrite !Nat.sub_0_r in H; exact H.
Qed.

Corollary sub_at_sub_zero_2_2 p l1 mp q l1' mq b d2 d4 :
  H_scoped 1 l1 mp 0 0 p = 0 ->
  H_scoped 1 l1' mq 0 0 q = 0 ->
  wf_struct b ->
  sub_at 2 p d2 d4 (sub 2 q 0 b) =
  sub 2 (sub_at 2 p d2 d4 q) 0 (sub_at 2 p (S d2) d4 b).
Proof.
  intros Hp Hq Hwb; rewrite !sub_2_eq.
  pose proof (sub_at_sub_at_2_2 p l1 mp q l1' mq b Hp Hq Hwb d2 d4 0 0
                (Nat.le_0_l d2)) as H.
  rewrite Nat.sub_0_r in H.
  rewrite (sub_at_2_d4_irrel p q d2 d4 0); exact H.
Qed.

Corollary sub_at_sub_zero_4_2 p q l1 mq b d2 d4 :
  wf_struct p ->
  H_scoped 1 l1 mq 0 0 q = 0 ->
  wf_struct b ->
  sub_at 4 p d2 d4 (sub 2 q 0 b) =
  sub 2 (sub_at 4 p d2 d4 q) 0 (sub_at 4 p (S d2) d4 b).
Proof.
  intros Hwp Hq Hwb; rewrite !sub_2_eq.
  rewrite (sub_at_4_stage_id p d2 d4 l1 mq 0 0 q Hq).
  exact (sub_at_sub_at_4_2 p q l1 mq b Hwp Hq Hwb d2 d4 0 0 (Nat.le_0_l d2)).
Qed.

Corollary sub_at_sub_zero_2_4 p l1 mp q b d2 d4 :
  H_scoped 1 l1 mp 0 0 p = 0 ->
  wf_struct q ->
  wf_struct b ->
  sub_at 2 p d2 d4 (sub 4 q 0 b) =
  sub 4 (sub_at 2 p d2 d4 q) 0 (sub_at 2 p d2 d4 b).
Proof.
  intros Hp Hwq Hwb; rewrite !sub_4_eq.
  pose proof (sub_at_sub_at_2_4 p l1 mp q b Hp Hwq Hwb d2 d4 0 0
                (Nat.le_0_l d2)) as H.
  rewrite Nat.sub_0_r in H.
  rewrite (sub_at_2_d4_irrel p q d2 d4 0); exact H.
Qed.
