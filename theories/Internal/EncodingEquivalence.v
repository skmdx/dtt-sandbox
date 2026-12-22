(** * Exact representation correspondence on structurally valid syntax.
    The arithmetic implementation is an independent reference; malformed
    records are not silently accepted by the algebraic import. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Internal.TapeScope AlgebraicScope AlgebraicSyntax Internal.TapeEncoding.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma read_coord_erase h : read_coord (erase_coord h) = h.
Proof.
  destruct h as [[] [[n|[ [x]|i]] off]|[[x]|i]];
    cbn [read_coord read_stage erase_coord stage_atom O.c_ord O.c_fstg O.c_bstg O.c_univ O.c_ftm O.c_btm
         O.co_sort O.co_axis O.co_index O.co_offset base offset O.d_val Nat.eqb];
    try unfold read_stage, O.c_ord, O.c_bstg, O.c_univ; simpl;
    try rewrite Nat2Z.id; reflexivity.
Qed.

Lemma erased_coord_valid h : O.H_coord (erase_coord h) = 0.
Proof.
  destruct h as [[] [[n|[[x]|i]] off]|[[x]|i]];
    unfold erase_coord, stage_atom, O.c_ord, O.c_fstg, O.c_bstg, O.c_ftm, O.c_btm, O.c_univ, O.H_coord;
    simpl; try rewrite (proj2 (z_to_nat_neg_zero _) (Zle_0_nat _)); reflexivity.
Qed.

Lemma erase_coord_read h : O.H_coord h = 0 -> erase_coord (read_coord h) = h.
Proof.
  intro H.
  pose proof (H_coord_sort_inv h H) as Hs.
  destruct Hs as [Hs|[Hs|Hs]].
  - pose proof (H_coord_stage_axes h H (or_introl Hs)) as Ha.
    assert (En : O.co_axis h = 0 \/ O.co_axis h = 2 -> (0 <= O.co_index h)%Z)
      by (intros [E|E]; apply H_coord_even_nonneg; auto).
    destruct h as [s a i off]; simpl in *; subst s;
      destruct Ha as [-> | [-> | ->]]; unfold read_coord, read_stage, erase_coord, stage_atom, O.c_ord, O.c_fstg, O.c_bstg, O.c_univ, O.c_ftm, O.c_btm, erase_D;
      simpl; try rewrite Z2Nat.id by (apply En; auto); reflexivity.
  - pose proof (H_coord_stage_axes h H (or_intror Hs)) as Ha.
    assert (En : O.co_axis h = 0 \/ O.co_axis h = 2 -> (0 <= O.co_index h)%Z)
      by (intros [E|E]; apply H_coord_even_nonneg; auto).
    destruct h as [s a i off]; simpl in *; subst s;
      destruct Ha as [-> | [-> | ->]]; unfold read_coord, read_stage, erase_coord, stage_atom, O.c_ord, O.c_fstg, O.c_bstg, O.c_univ, O.c_ftm, O.c_btm, erase_D;
      simpl; try rewrite Z2Nat.id by (apply En; auto); reflexivity.
  - pose proof (H_coord_tm_axes h H Hs) as [Ha Ho].
    assert (En : O.co_axis h = 4 -> (0 <= O.co_index h)%Z)
      by (intros E; apply H_coord_even_nonneg; auto).
    destruct h as [s a i off]; simpl in *; subst s off;
      destruct Ha as [-> | ->]; unfold read_coord, read_stage, erase_coord, stage_atom, O.c_ord, O.c_fstg, O.c_bstg, O.c_univ, O.c_ftm, O.c_btm, erase_D;
      simpl; try rewrite Z2Nat.id by (apply En; auto); reflexivity.
Qed.

Lemma read_shape_erase {T} sh (xs : list T) :
    read_shape (erase_header sh xs) = sh.
Proof. destruct sh as [m|b r|a]; [destruct m as [[s t]|]; try destruct s,t | destruct b as [l|]; destruct r; try destruct l | destruct a]; reflexivity. Qed.

Lemma limit_constraints {T} (c : O.Cell T) : O.H_cell c = 0 ->
  (O.c_lim c = 0 \/ O.c_lim c = 1) /\
  (O.c_ds c <> 1%Z -> O.c_lim c = 0).
Proof.
  intro H; unfold O.H_cell in H.
  split.
  - apply nat_bit_inv; lia.
  - intros Hn.
    assert (E : O.sqZ (Z.of_nat (O.c_lim c) * (O.c_ds c - 1)) = 0) by lia.
    apply O.sqZ_eq_0 in E; apply Z.mul_eq_0 in E; lia.
Qed.

Lemma erase_header_read {T} (c : O.Cell T) :
    O.H_cell c = 0 -> erase_header (read_shape c) (O.c_args c) = c.
Proof.
  intro Hc.
  pose proof (limit_constraints c Hc) as [Bl Lz].
  unfold read_shape.
  destruct (O.is_seal_b c) eqn:Eseal.
  - pose proof (cell_mask_constraints c Hc) as [B1 [B2 [B3 [B4 [L21 [L31 [L42 [L43 ES]]]]]]]].
    pose proof (H_cell_seal_inv c Hc Eseal) as [Er [K4 [Eds [Edt [El Ea]]]]].
    destruct c as [r k1 k2 k3 k4 ds dt l xs]; simpl in *;
      subst r k4 ds dt l; destruct B1 as [-> | ->], B2 as [-> | ->], B3 as [-> | ->];
      try lia; reflexivity.
  - destruct (O.is_neg_b c) eqn:Eneg.
    + pose proof (H_cell_neg_inv c Hc Eneg) as [_ [Er [K1 [K2 [K3 [K4 [Ha Edisp]]]]]]].
      destruct c as [r k1 k2 k3 k4 ds dt l xs]; simpl in *;
        subst r k1 k2 k3 k4; destruct Edisp as [[-> ->]|[-> ->]];
        assert (l = 0) by (apply Lz; discriminate); subst l; reflexivity.
    + pose proof (H_cell_pos_inv c Hc Eseal Eneg) as [Er [K1 [K2 [K3 [K4 Edisp]]]]].
      destruct c as [r k1 k2 k3 k4 ds dt l xs]; simpl in *;
        subst k1 k2 k3 k4; destruct Edisp as [[-> ->]|[-> ->]].
      * destruct Er as [-> | ->], Bl as [-> | ->]; reflexivity.
      * assert (l = 0) by (apply Lz; discriminate); subst l.
        destruct Er as [-> | ->]; reflexivity.
Qed.

Lemma erased_header_valid {T} sh (xs : list T) :
  arity_ok sh (length xs) = true -> O.H_cell (erase_header sh xs) = 0.
Proof.
  destruct sh as [m|b r|a]; [destruct m as [[s t]|]; try destruct s,t | destruct b as [l|]; destruct r; try destruct l | destruct a];
    intros H; cbn [arity_ok] in H;
    destruct xs as [|x [|y ys]]; simpl in H; try discriminate; reflexivity.
Qed.

Lemma erased_header_arity {T} sh (xs : list T) :
  O.H_cell (erase_header sh xs) = 0 -> arity_ok sh (length xs) = true.
Proof.
  intros H.
  destruct sh as [m|b r|a].
  - assert (Es : O.is_seal_b (erase_header (Seal m) xs) = true).
    { destruct m as [[s t]|]; reflexivity. }
    pose proof (H_cell_seal_inv _ H Es) as [_ [_ [_ [_ [_ E]]]]].
    change (xs = []) in E; subst; reflexivity.
  - destruct b as [l|].
    + destruct xs; [destruct r,l; discriminate| reflexivity].
    + assert (E : O.sqZ (Z.of_nat (length xs) - 1) = 0).
      { destruct r; unfold O.H_cell in H;
        cbn [erase_header role_num role shape_action keep signed_binder_delta bit axis_eqb binder_axis
             limit_flag O.c_role O.c_k1 O.c_k2 O.c_k3 O.c_k4 O.c_ds O.c_dt O.c_lim O.c_args] in H;
        assert (E : O.sqZ ((Z.of_nat 0 * Z.of_nat 0 + Z.of_nat 1 * Z.of_nat 1) *
                     (Z.of_nat 0 - 1) * (Z.of_nat (length xs) - 1)) = 0) by lia;
        apply O.sqZ_eq_0 in E; apply O.sqZ_eq_0; lia. }
      apply O.sqZ_eq_0 in E; simpl; apply Nat.eqb_eq; lia.
  - assert (En : O.is_neg_b (erase_header (Negative a) xs) = true) by (destruct a; reflexivity).
    pose proof (H_cell_neg_inv _ H En) as [_ [_ [_ [_ [_ [_ [E _]]]]]]].
    change (length xs = 1) in E; simpl; rewrite E; reflexivity.
Qed.

Theorem header_arity_equiv {T} sh (xs : list T) :
  O.H_cell (erase_header sh xs) = 0 <-> arity_ok sh (length xs) = true.
Proof. split; [apply erased_header_arity | apply erased_header_valid]. Qed.

Lemma read_shape_map {T U} (f : T -> U) c :
  read_shape (erase_header (read_shape c) (map f (O.c_args c))) = read_shape c.
Proof. apply read_shape_erase. Qed.

Theorem read_erase t : read (erase t) = t.
Proof.
  induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind.
  - simpl; rewrite read_coord_erase; reflexivity.
  - rewrite erase_prepend, read_prepend, IHm, read_shape_erase.
    change (mkCell (shape c) (map read (map erase (args c))) |>> m = c |>> m).
    rewrite map_map, (map_id_forall _ _ IHargs); destruct c; reflexivity.
Qed.

Theorem erase_read t : wf_struct t -> erase (read t) = t.
Proof.
  induction t as [hd|c m IHargs IHm] using tm_tape_ind.
  - intro H; simpl in H |- *; rewrite erase_coord_read by exact H; reflexivity.
  - intro H; apply wf_struct_prepend in H as [Hc [Ha Hm]].
    rewrite read_prepend, erase_prepend, IHm by exact Hm.
    simpl; rewrite map_map.
    assert (E : map (fun x => erase (read x)) (O.c_args c) = O.c_args c).
    { apply map_id_forall. induction IHargs as [|x xs IHx _ IHxs]; inversion Ha; subst; constructor; auto. }
    rewrite E, erase_header_read by exact Hc; reflexivity.
Qed.

Theorem structural_equiv t : structuralb t = true <-> wf_struct (erase t).
Proof.
  induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind.
  - simpl; split; auto using erased_coord_valid.
  - rewrite structuralb_prepend, erase_prepend, wf_struct_prepend.
    repeat rewrite andb_true_iff.
    rewrite <- IHm, header_arity_equiv, length_map.
    change ((arity_ok (shape c) (length (args c)) = true /\ forallb structuralb (args c) = true) /\ structuralb m = true <->
      arity_ok (shape c) (length (args c)) = true /\ Forall wf_struct (map erase (args c)) /\ structuralb m = true).
    rewrite forallb_forall, Forall_forall.
    assert (E : (forall x, In x (args c) -> structuralb x = true) <->
      (forall x, In x (map erase (args c)) -> wf_struct x)).
    { rewrite Forall_forall in IHargs.
      split; intros H x Hx.
      - apply in_map_iff in Hx as [u [<- Hu]]; apply (proj1 (IHargs u Hu)), H, Hu.
      - apply (proj2 (IHargs x Hx)), H, in_map; exact Hx. }
    tauto.
Qed.

(** Exact domain of the representation; the total reader is only used
    under this condition. *)
Theorem representation_exact t :
  wf_struct t <-> exists u, structuralb u = true /\ erase u = t.
Proof.
  split.
  - intro H; exists (read t); pose proof (erase_read t H) as E.
    split; [apply structural_equiv; now rewrite E | exact E].
  - intros [u [Hu <-]]; now apply structural_equiv.
Qed.

Fixpoint legacy_structuralb (t : O.tm) : bool :=
  let fix go_args (xs : list O.tm) : bool :=
    match xs with [] => true | x :: rest => legacy_structuralb x && go_args rest end in
  let fix go_cells (cs : list (O.Cell O.tm)) (hd : O.Coord) : bool :=
    match cs with [] => Nat.eqb (O.H_coord hd) 0
    | c :: rest => Nat.eqb (O.H_cell c) 0 &&
                   go_args (O.c_args c) && go_cells rest hd end in
  match t with O.Node cs hd => go_cells cs hd end.
Lemma legacy_structuralb_prepend c t :
    legacy_structuralb (O.prepend_cell c t) =
    (Nat.eqb (O.H_cell c) 0 && forallb legacy_structuralb (O.c_args c) && legacy_structuralb t).
Proof. destruct t; reflexivity. Qed.
Lemma legacy_structuralb_spec t : legacy_structuralb t = true <-> wf_struct t.
Proof.
  induction t as [hd|c m IHargs IHm] using tm_tape_ind.
  - simpl; apply Nat.eqb_eq.
  - rewrite legacy_structuralb_prepend, wf_struct_prepend.
    repeat rewrite andb_true_iff. rewrite Nat.eqb_eq, IHm.
    rewrite forallb_forall, Forall_forall. rewrite Forall_forall in IHargs.
    assert (E : (forall x, In x (O.c_args c) -> legacy_structuralb x = true) <->
        (forall x, In x (O.c_args c) -> wf_struct x)).
    { split; intros H x Hx; apply (IHargs x Hx); auto. }
    tauto.
Qed.

Definition import_checked (t : O.tm) : option tm :=
  if legacy_structuralb t then Some (read t) else None.

Theorem checked_import_exact t u :
  import_checked t = Some u <-> structuralb u = true /\ erase u = t.
Proof.
  unfold import_checked.
  destruct (legacy_structuralb t) eqn:E.
  - apply legacy_structuralb_spec in E; split.
    + intros H; inversion H; subst u.
      pose proof (erase_read t E) as Er; split;
        [apply structural_equiv; now rewrite Er|exact Er].
    + intros [Hw <-]; rewrite read_erase; reflexivity.
  - split; [discriminate|intros [Hw <-]; exfalso].
    assert (legacy_structuralb (erase u) = true) by
      (apply legacy_structuralb_spec; now apply structural_equiv).
    congruence.
Qed.
