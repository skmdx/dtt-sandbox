(** * Issue1Regression.v: Mechanized Counterexample Analysis & Regression Suite
      Verifies Acceptance Criteria 1 & 2 of Issue #1 without axioms:
      1. Formal reproduction of the pre-fix [buggy_lift] variable-capture divergence
         (S ->* U_0 and S ->* U_1, non-confluence, and both conversion links
          underlying the universe-collapse argument in Issue #1).
      2. Post-fix verification on [CoreSpec]:
         - Well-typedness [HasType (emp_ctx d0 d0) lift_reg_S lift_reg_A] (S : U_1)
         - Both inner-first and outer-first [msteps] paths converge to [lift_reg_U0]
         - Provable non-convertibility [~ Conv lift_reg_U0 lift_reg_A]
      3. Comprehensive Axis 2 & Axis 4 regression tests for [lift], [unlift], [sub],
         [subst_free], [compl], and [op_step] across inner/outer binders, mixed
         stage/term spines, and all 5 Birkhoff seal modes. *)

From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Export Confluence.
Import ListNotations.

(** ** 1. Terms from Issue #1 *)

Definition lift_reg_U0 : tm := tm_univ (c_ord 0 0).
Definition lift_reg_A  : tm := tm_univ (c_ord 0 1). (** U_1 *)
Definition lift_reg_B  : tm := tm_univ (c_ord 0 2). (** U_2 *)
Definition lift_reg_U3 : tm := tm_univ (c_ord 0 3). (** U_3 *)
Definition lift_reg_D  : tm := cell_decl 2 lift_reg_A |> lift_reg_A. (** Pi(_:U_1). U_1 *)
Definition lift_reg_P  : tm := cell_decl 1 lift_reg_A |> tm_btm 0.   (** \w:U_1. w *)

(** S = ((\f:D. (\y:B. f) A) P) U_0 *)
Definition lift_reg_S : tm :=
  cell_earg lift_reg_U0 |>
  cell_earg lift_reg_P |>
  cell_decl 1 lift_reg_D |>
  cell_earg lift_reg_A |>
  cell_decl 1 lift_reg_B |>
  tm_btm 1.

(** ** 2. Isolated Reproduction of Pre-Fix Buggy [lift] (Acceptance Criterion 1a) *)

Module LegacyBuggyModel.

  (** Exact pre-fix [lift] from commit d777c2a using outer [cutoff] at the leaf *)
  Fixpoint buggy_lift (ax amount cutoff : nat) (t : tm) : tm :=
    let fix go_list (c : nat) (ts : list tm) : list tm :=
      match ts with
      | [] => []
      | u :: us => buggy_lift ax amount c u :: go_list c us
      end
    in
    let fix go_cells (c : nat) (cs : list (Cell tm)) (hd : Coord) : tm :=
      match cs with
      | [] =>
          if andb (Nat.eqb (co_axis hd) ax) (Nat.leb cutoff (Z.to_nat (co_index hd)))
          then Node [] (mkCoord (co_sort hd) (co_axis hd)
                                (co_index hd + Z.of_nat amount)%Z (co_offset hd))
          else Node [] hd
      | cell :: rest =>
          let args' := go_list c (c_args cell) in
          let cell' := with_args args' cell in
          if Nat.eqb (cell_mask ax cell) 0 then
            Node (cell' :: rest) hd
          else
            cell' |> go_cells (c + cell_delta ax cell) rest hd
      end
    in
    match t with Node cs hd => go_cells cutoff cs hd end.

  Fixpoint buggy_sub_at (ax : nat) (p : tm) (d2 d4 : nat) (t : tm) : tm :=
    let fix go_list (d2 d4 : nat) (ts : list tm) : list tm :=
      match ts with
      | [] => []
      | u :: us => buggy_sub_at ax p d2 d4 u :: go_list d2 d4 us
      end
    in
    let fix go_cells (d2 d4 : nat) (cs : list (Cell tm)) (hd : Coord) : tm :=
      let target := if Nat.eqb ax 2 then d2 else d4 in
      match cs with
      | [] =>
          if Nat.eqb (co_axis hd) ax then
            let idx := Z.to_nat (co_index hd) in
            if Nat.ltb idx target then Node [] hd
            else if Nat.eqb idx target then
              let p' := buggy_lift 2 d2 0 (buggy_lift 4 d4 0 p) in
              match p' with
              | Node cs_p hd_p => Node cs_p (splice_coord hd hd_p)
              end
            else
              Node [] (mkCoord (co_sort hd) (co_axis hd)
                               (Z.of_nat (idx - 1)) (co_offset hd))
          else Node [] hd
      | cell :: rest =>
          let cell' := with_args (go_list d2 d4 (c_args cell)) cell in
          if Nat.eqb (cell_mask ax cell) 0 then
            Node (cell' :: rest) hd
          else
            let nd2 := c_k2 cell * d2 + Z.to_nat (c_ds cell) in
            let nd4 := c_k4 cell * d4 + Z.to_nat (c_dt cell) in
            cell' |> go_cells nd2 nd4 rest hd
      end
    in
    match t with Node cs hd => go_cells d2 d4 cs hd end.

  Definition buggy_sub (ax : nat) (p : tm) (cutoff : nat) (t : tm) : tm :=
    buggy_sub_at ax p (eq_nat_ind 2 ax * cutoff) (eq_nat_ind 4 ax * cutoff) t.

  Inductive buggy_pstep : tm -> tm -> Prop :=
  | bps_head hd :
      H_coord hd = 0 ->
      buggy_pstep (Node [] hd) (Node [] hd)
  | bps_cell c c' m m' :
      H_cell c = 0 ->
      cell_subsort_ok c m ->
      same_header c c' ->
      Forall2 buggy_pstep (c_args c) (c_args c') ->
      buggy_pstep m m' ->
      buggy_pstep (c |> m) (c' |> m')
  | bps_seal_out c m m' :
      H_cell c = 0 ->
      is_seal_b c = true ->
      cell_subsort_ok c m ->
      buggy_pstep m m' ->
      buggy_pstep (c |> m) m'
  | bps_beta c p p' m m' b' :
      H_cell c = 0 ->
      is_neg_b c = true ->
      cell_subsort_ok c m ->
      c_args c = [p] ->
      buggy_pstep p p' ->
      buggy_pstep m m' ->
      peel_pos (neg_axis c) m <> None ->
      peel_pos (neg_axis c) m' = Some b' ->
      buggy_pstep (c |> m) (buggy_sub (neg_axis c) p' 0 b').

  Inductive buggy_msteps : tm -> tm -> Prop :=
  | bms_refl t : buggy_msteps t t
  | bms_step t u v : buggy_pstep t u -> buggy_msteps u v -> buggy_msteps t v.

  Definition buggy_Conv (t1 t2 : tm) : Prop :=
    wf_raw t1 /\ wf_raw t2 /\ exists w, wf_raw w /\ buggy_msteps t1 w /\ buggy_msteps t2 w.

  (** In the old implementation, lifting closed [\w:A. w] corrupted #0 into #1 *)
  Example buggy_lift_corrupts_closed_id :
    buggy_lift 4 1 0 lift_reg_P = (cell_decl 1 lift_reg_A |> tm_btm 1).
  Proof. reflexivity. Qed.

  Lemma buggy_scoped_refl t :
    forall sigma l1 m l3 n,
      l1 <= 1 -> l3 <= 1 ->
      H_scoped sigma l1 m l3 n t = 0 ->
      buggy_pstep t t.
  Proof.
    induction t as [hd | c e IHargs IHe] using tm_tape_ind;
      intros sigma l1 m l3 n Hl1 Hl3 H.
    - cbn [H_scoped length] in H; apply bps_head; lia.
    - destruct sigma as [|sig]; [| destruct e; cbn [prepend_cell H_scoped length] in H; lia].
      rewrite H_scoped_prepend in H.
      assert (Hc : H_cell c = 0) by lia.
      assert (Hl : H_scoped_list (Z.to_nat (c_ds c * c_ds c)) l1 m l3 n (c_args c) = 0) by lia.
      assert (He : H_scoped 0 (c_k1 c * l1) (c_k2 c * m + Z.to_nat (c_ds c))
                              (c_k3 c * l3) (c_k4 c * n + Z.to_nat (c_dt c)) e = 0) by lia.
      destruct (H_cell_birkhoff c Hc) as [B1 [B2 [B3 [B4 _]]]].
      apply H_scoped_list_iff in Hl.
      apply bps_cell; [exact Hc | | apply same_header_refl | |].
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

  Lemma buggy_cong_1arg c a e e' n :
    H_cell c = 0 ->
    is_seal_b c = false ->
    c_args c = [a] ->
    H_scoped (Z.to_nat (c_ds c * c_ds c)) 1 0 1 n a = 0 ->
    H_scoped 0 1 0 1 (n + Z.to_nat (c_dt c)) e = 0 ->
    buggy_pstep e e' ->
    buggy_pstep (c |> e) (c |> e').
  Proof.
    intros Hc Hns Ea Ha He Hstep.
    apply bps_cell; [exact Hc | | apply same_header_refl | | exact Hstep].
    - split; [exists 0, (n + Z.to_nat (c_dt c)); exact He | split].
      + rewrite Ea; constructor; [exists 0, n; exact Ha | constructor].
      + intros Hs; congruence.
    - rewrite Ea; constructor; [eapply (buggy_scoped_refl a (Z.to_nat (c_ds c*c_ds c)) 1 0 1 n); [lia | lia | exact Ha] | constructor].
  Qed.

  Lemma buggy_beta_earg P A body res n :
    H_scoped 0 1 0 1 n P = 0 ->
    H_scoped 0 1 0 1 n A = 0 ->
    H_scoped 0 1 0 1 (S n) body = 0 ->
    buggy_sub 4 P 0 body = res ->
    buggy_pstep (cell_earg P |> (cell_decl 1 A |> body)) res.
  Proof.
    intros HP HA Hbody <-.
    assert (Hm : H_scoped 0 1 0 1 n (cell_decl 1 A |> body) = 0)
      by (rewrite H_scoped_prepend; simpl; change (PosDef.Pos.to_nat 1) with 1; replace (n + 0 + 1) with (S n) by lia; lia).
    eapply bps_beta with (p := P) (p' := P)
                         (m' := cell_decl 1 A |> body) (b' := body).
    - reflexivity.
    - reflexivity.
    - split; [exists 0, n; exact Hm | split].
      + simpl; constructor; [exists 0, n; exact HP | constructor].
      + intros Hs; discriminate.
    - reflexivity.
    - eapply (buggy_scoped_refl P 0 1 0 1 n); [lia | lia | exact HP].
    - eapply (buggy_scoped_refl (cell_decl 1 A |> body) 0 1 0 1 n); [lia | lia | exact Hm].
    - intro E; rewrite peel_pos_prepend in E; discriminate.
    - rewrite peel_pos_prepend; reflexivity.
  Qed.

  (** Legacy Path 1 (inner-first): S ->* U_0 *)
  Theorem legacy_S_path_inner_to_U0 :
    buggy_msteps lift_reg_S lift_reg_U0.
  Proof.
    unfold lift_reg_S.
    eapply bms_step with
      (u := cell_earg lift_reg_U0 |>
            cell_earg lift_reg_P |>
            cell_decl 1 lift_reg_D |>
            tm_btm 0).
    - eapply buggy_cong_1arg with (a := lift_reg_U0) (n := 0); try reflexivity.
      eapply buggy_cong_1arg with (a := lift_reg_P) (n := 0); try reflexivity.
      eapply buggy_cong_1arg with (a := lift_reg_D) (n := 0); try reflexivity.
      eapply buggy_beta_earg with (n := 1); reflexivity.
    - eapply bms_step with (u := cell_earg lift_reg_U0 |> lift_reg_P).
      + eapply buggy_cong_1arg with (a := lift_reg_U0) (n := 0); try reflexivity.
        eapply buggy_beta_earg with (n := 0); reflexivity.
      + eapply bms_step with (u := lift_reg_U0); [| apply bms_refl].
        unfold lift_reg_P; eapply buggy_beta_earg with (n := 0); reflexivity.
  Qed.

  (** Legacy Path 2 (outer-first): S ->* U_1 (variable capture!) *)
  Theorem legacy_S_path_outer_to_U1 :
    buggy_msteps lift_reg_S lift_reg_A.
  Proof.
    unfold lift_reg_S.
    eapply bms_step with
      (u := cell_earg lift_reg_U0 |>
            cell_earg lift_reg_A |>
            cell_decl 1 lift_reg_B |>
            cell_decl 1 lift_reg_A |>
            tm_btm 1).
    - eapply buggy_cong_1arg with (a := lift_reg_U0) (n := 0); try reflexivity.
      eapply buggy_beta_earg with (n := 0); reflexivity.
    - eapply bms_step with
        (u := cell_earg lift_reg_U0 |>
              cell_decl 1 lift_reg_A |>
              lift_reg_A).
      + eapply buggy_cong_1arg with (a := lift_reg_U0) (n := 0); try reflexivity.
        eapply buggy_beta_earg with (n := 0); reflexivity.
      + eapply bms_step with (u := lift_reg_A); [| apply bms_refl].
        eapply buggy_beta_earg with (n := 0); reflexivity.
  Qed.

  Lemma buggy_msteps_leaf_inv hd u :
    buggy_msteps (Node [] hd) u -> u = Node [] hd.
  Proof.
    remember (Node [] hd) as t; intros H; induction H as [x | x y z H1 H2 IH]; [reflexivity |].
    subst x.
    assert (Ey : y = Node [] hd) by
      (inversion H1; [congruence | destruct m; discriminate | destruct m; discriminate | destruct m; discriminate]).
    transitivity y; [exact (IH Ey) | exact Ey].
  Qed.

  (** Formal refutation of confluence in the pre-fix implementation *)
  Theorem legacy_non_confluent :
    buggy_msteps lift_reg_S lift_reg_U0 /\
    buggy_msteps lift_reg_S lift_reg_A /\
    ~ (exists w, buggy_msteps lift_reg_U0 w /\ buggy_msteps lift_reg_A w).
  Proof.
    split; [exact legacy_S_path_inner_to_U0 | split; [exact legacy_S_path_outer_to_U1 |]].
    intros [w [H0 H1]].
    apply buggy_msteps_leaf_inv in H0; apply buggy_msteps_leaf_inv in H1.
    subst w; discriminate.
  Qed.

  (** Moreover, in the legacy model [buggy_Conv U_1 S] and [buggy_Conv S U_0] both hold *)
  Theorem legacy_conv_U1_S_and_S_U0 :
    buggy_Conv lift_reg_A lift_reg_S /\ buggy_Conv lift_reg_S lift_reg_U0.
  Proof.
    assert (HwS  : wf_raw lift_reg_S)  by (exists 0, 0; reflexivity).
    assert (HwU0 : wf_raw lift_reg_U0) by (exists 0, 0; reflexivity).
    assert (HwA  : wf_raw lift_reg_A)  by (exists 0, 0; reflexivity).
    split.
    - split; [exact HwA | split; [exact HwS | exists lift_reg_A; repeat split;
        [exact HwA | apply bms_refl | exact legacy_S_path_outer_to_U1]]].
    - split; [exact HwS | split; [exact HwU0 | exists lift_reg_U0; repeat split;
        [exact HwU0 | exact legacy_S_path_inner_to_U0 | apply bms_refl]]].
  Qed.

End LegacyBuggyModel.

(** ** 3. Post-Fix Verification: Typing [S : U_1], Path Convergence, and [~ Conv U_0 U_1] *)

Example lift_closed_identity :
  lift 4 1 0 lift_reg_P = lift_reg_P.
Proof. reflexivity. Qed.

(** Mechanized typing derivation [emp_ctx d0 d0 |- lift_reg_S : U_1] *)

Lemma ord_stage_wf C k : StageWf C (c_ord 0 k).
Proof.
  split.
  - cbn [H_scoped length]; unfold H_coord, H_bound, c_ord, eq_nat_ind; simpl; reflexivity.
  - simpl; intros H; discriminate.
Qed.

Lemma ord_stage_le C k1 k2 :
  k1 <= k2 -> StageLe C (c_ord 0 k1) (c_ord 0 k2).
Proof.
  intros Hle; split; [apply ord_stage_wf | split; [apply ord_stage_wf |]].
  intros F B _; unfold eval_stage, ord_le, ord_add, ord_lim; simpl; right; split; [reflexivity | lia].
Qed.

Lemma ord_stage_lt C k1 k2 :
  k1 < k2 -> StageLt C (c_ord 0 k1) (c_ord 0 k2).
Proof.
  intros Hlt; split; [apply ord_stage_wf | split; [apply ord_stage_wf |]].
  intros F B _; unfold eval_stage, ord_lt, ord_le, ord_add, ord_lim; simpl; right; split; [reflexivity | lia].
Qed.

Lemma lift_reg_D_typed C :
  WfCtx C -> HasType C lift_reg_D lift_reg_B.
Proof.
  intros Hw.
  assert (HA : HasType C lift_reg_A lift_reg_B)
    by (apply h_univ_derived; [exact Hw | reflexivity | apply ord_stage_lt; lia]).
  pose proof (dom_tm C lift_reg_A (c_ord 0 2) HA) as Hdom.
  eapply h_pi; [exact Hdom | apply ord_stage_le; lia | simpl].
  apply h_univ_derived; [exact (extend_local C _ _ Hdom) | reflexivity | apply ord_stage_lt; lia].
Qed.

Theorem lift_reg_S_typed :
  HasType (emp_ctx d0 d0) lift_reg_S lift_reg_A.
Proof.
  set (C0 := emp_ctx d0 d0).
  assert (Hw0 : WfCtx C0) by apply ctx_emp.
  assert (HU0 : HasType C0 lift_reg_U0 lift_reg_A)
    by (apply h_univ_derived; [exact Hw0 | reflexivity | apply ord_stage_lt; lia]).
  assert (HA0 : HasType C0 lift_reg_A lift_reg_B)
    by (apply h_univ_derived; [exact Hw0 | reflexivity | apply ord_stage_lt; lia]).
  assert (HD0 : HasType C0 lift_reg_D lift_reg_B)
    by (apply lift_reg_D_typed, Hw0).
  (* 1. Type [P = \w:A. w : D] in C0 *)
  pose proof (dom_tm C0 lift_reg_A (c_ord 0 2) HA0) as HdomA0.
  pose proof (extend_local C0 _ _ HdomA0) as HwA0.
  assert (HA_in_A0 : HasType (push_local (cell_decl 2 lift_reg_A) C0) lift_reg_A lift_reg_B)
    by (apply h_univ_derived; [exact HwA0 | reflexivity | apply ord_stage_lt; lia]).
  assert (HP : HasType C0 lift_reg_P lift_reg_D).
  { eapply h_decl_lam_derived; [exact HA0 | exact HA_in_A0 |].
    apply h_btm_derived; [exact HwA0 | reflexivity]. }
  (* 2. Type [\f:D. (\y:B. f) A : D -> D] in C0 *)
  pose proof (dom_tm C0 lift_reg_D (c_ord 0 2) HD0) as HdomD.
  set (Cf := push_local (cell_decl 2 lift_reg_D) C0).
  assert (Hwf : WfCtx Cf) by exact (extend_local C0 _ _ HdomD).
  assert (HD_f : HasType Cf lift_reg_D lift_reg_B) by (apply lift_reg_D_typed, Hwf).
  assert (HB_f : HasType Cf lift_reg_B lift_reg_U3)
    by (apply h_univ_derived; [exact Hwf | reflexivity | apply ord_stage_lt; lia]).
  assert (HA_f : HasType Cf lift_reg_A lift_reg_B)
    by (apply h_univ_derived; [exact Hwf | reflexivity | apply ord_stage_lt; lia]).
  pose proof (dom_tm Cf lift_reg_B (c_ord 0 3) HB_f) as HdomB.
  set (Cy := push_local (cell_decl 2 lift_reg_B) Cf).
  assert (Hwy : WfCtx Cy) by exact (extend_local Cf _ _ HdomB).
  assert (HD_y : HasType Cy lift_reg_D lift_reg_B) by (apply lift_reg_D_typed, Hwy).
  assert (Hlam_y : HasType Cf (cell_decl 1 lift_reg_B |> tm_btm 1)
                              (cell_decl 2 lift_reg_B |> lift_reg_D)).
  { eapply h_decl_lam_derived; [exact HB_f | exact HD_y |].
    apply h_btm_derived; [exact Hwy | reflexivity]. }
  assert (Happ_y : HasType Cf (cell_earg lift_reg_A |> (cell_decl 1 lift_reg_B |> tm_btm 1))
                              lift_reg_D).
  { change (HasType Cf (cell_earg lift_reg_A |> (cell_decl 1 lift_reg_B |> tm_btm 1))
                       (sub 4 lift_reg_A 0 lift_reg_D)).
    exact (h_earg_derived Cf _ _ _ _ Hlam_y HA_f). }
  assert (Hlam_f : HasType C0 (cell_decl 1 lift_reg_D |>
                               (cell_earg lift_reg_A |> (cell_decl 1 lift_reg_B |> tm_btm 1)))
                              (cell_decl 2 lift_reg_D |> lift_reg_D))
    by (eapply h_decl_lam_derived; [exact HD0 | exact HD_f | exact Happ_y]).
  (* 3. Apply to P and then to U_0 *)
  assert (Happ_P : HasType C0 (cell_earg lift_reg_P |>
                               (cell_decl 1 lift_reg_D |>
                                (cell_earg lift_reg_A |> (cell_decl 1 lift_reg_B |> tm_btm 1))))
                              lift_reg_D).
  { change (HasType C0 (cell_earg lift_reg_P |>
                        (cell_decl 1 lift_reg_D |>
                         (cell_earg lift_reg_A |> (cell_decl 1 lift_reg_B |> tm_btm 1))))
                       (sub 4 lift_reg_P 0 lift_reg_D)).
    exact (h_earg_derived C0 _ _ _ _ Hlam_f HP). }
  change (HasType C0 lift_reg_S (sub 4 lift_reg_U0 0 lift_reg_A)).
  exact (h_earg_derived C0 _ _ _ _ Happ_P HU0).
Qed.

(** Helper step lemmas for fixed [pstep] *)

Lemma cong_1arg_step c a e e' n :
  H_cell c = 0 ->
  is_seal_b c = false ->
  c_args c = [a] ->
  H_scoped (Z.to_nat (c_ds c * c_ds c)) 1 0 1 n a = 0 ->
  H_scoped 0 1 0 1 (n + Z.to_nat (c_dt c)) e = 0 ->
  pstep e e' ->
  pstep (c |> e) (c |> e').
Proof.
  intros Hc Hns Ea Ha He Hstep.
  apply ps_cell; [exact Hc | | apply same_header_refl | | exact Hstep].
  - split; [exists 0, (n + Z.to_nat (c_dt c)); exact He | split].
    + rewrite Ea; constructor; [exists 0, n; exact Ha | constructor].
    + intros Hs; congruence.
  - rewrite Ea; constructor; [eapply (H_scoped_pstep_refl a (Z.to_nat (c_ds c*c_ds c)) 1 0 1 n); [lia | lia | exact Ha] | constructor].
Qed.

Lemma beta_earg_step P A body res n :
  H_scoped 0 1 0 1 n P = 0 ->
  H_scoped 0 1 0 1 n A = 0 ->
  H_scoped 0 1 0 1 (S n) body = 0 ->
  sub 4 P 0 body = res ->
  pstep (cell_earg P |> (cell_decl 1 A |> body)) res.
Proof.
  intros HP HA Hbody <-.
  assert (Hm : H_scoped 0 1 0 1 n (cell_decl 1 A |> body) = 0)
    by (rewrite H_scoped_prepend; simpl; change (PosDef.Pos.to_nat 1) with 1; replace (n + 0 + 1) with (S n) by lia; lia).
  eapply ps_beta with (p := P) (p' := P)
                      (m' := cell_decl 1 A |> body) (b' := body).
  - reflexivity.
  - reflexivity.
  - split; [exists 0, n; exact Hm | split].
    + simpl; constructor; [exists 0, n; exact HP | constructor].
    + intros Hs; discriminate.
  - reflexivity.
  - eapply (H_scoped_pstep_refl P 0 1 0 1 n); [lia | lia | exact HP].
  - eapply (H_scoped_pstep_refl (cell_decl 1 A |> body) 0 1 0 1 n); [lia | lia | exact Hm].
  - intro E; rewrite peel_pos_prepend in E; discriminate.
  - rewrite peel_pos_prepend; reflexivity.
Qed.

(** Fixed Path 1 (inner-first): S ->* U_0 *)
Theorem fixed_S_path_inner_to_U0 :
  msteps lift_reg_S lift_reg_U0.
Proof.
  unfold lift_reg_S.
  eapply ms_step with
    (u := cell_earg lift_reg_U0 |>
          cell_earg lift_reg_P |>
          cell_decl 1 lift_reg_D |>
          tm_btm 0).
  - eapply cong_1arg_step with (a := lift_reg_U0) (n := 0); try reflexivity.
    eapply cong_1arg_step with (a := lift_reg_P) (n := 0); try reflexivity.
    eapply cong_1arg_step with (a := lift_reg_D) (n := 0); try reflexivity.
    eapply beta_earg_step with (n := 1); reflexivity.
  - eapply ms_step with (u := cell_earg lift_reg_U0 |> lift_reg_P).
    + eapply cong_1arg_step with (a := lift_reg_U0) (n := 0); try reflexivity.
      eapply beta_earg_step with (n := 0); reflexivity.
    + eapply ms_step with (u := lift_reg_U0); [| apply ms_refl].
      unfold lift_reg_P; eapply beta_earg_step with (n := 0); reflexivity.
Qed.

(** Fixed Path 2 (outer-first): S -> (((\y:B. \w:A. w) A) U_0) -> (\w:A. w) U_0 -> U_0 *)
Theorem fixed_S_path_outer_to_U0 :
  msteps lift_reg_S lift_reg_U0.
Proof.
  unfold lift_reg_S.
  eapply ms_step with
    (u := cell_earg lift_reg_U0 |>
          cell_earg lift_reg_A |>
          cell_decl 1 lift_reg_B |>
          cell_decl 1 lift_reg_A |>
          tm_btm 0).
  - eapply cong_1arg_step with (a := lift_reg_U0) (n := 0); try reflexivity.
    eapply beta_earg_step with (n := 0); reflexivity.
  - eapply ms_step with (u := cell_earg lift_reg_U0 |> lift_reg_P).
    + eapply cong_1arg_step with (a := lift_reg_U0) (n := 0); try reflexivity.
      eapply beta_earg_step with (n := 0); reflexivity.
    + eapply ms_step with (u := lift_reg_U0); [| apply ms_refl].
      unfold lift_reg_P; eapply beta_earg_step with (n := 0); reflexivity.
Qed.

(** Furthermore, [U_0] and [U_1] are provably non-convertible in [CoreSpec]! *)
Theorem fixed_U0_not_conv_U1 :
  ~ Conv lift_reg_U0 lift_reg_A.
Proof.
  apply conv_ord_univ_disjoint; right; lia.
Qed.

(** ** 4. Axis 2 & Axis 4 Regression Test Matrix (Acceptance Criterion 2) *)

Section RegressionMatrix.
  Let w1 : Coord := c_ord 1 0.
  Let w2 : Coord := c_ord 2 0.
  Let d_w1 : StageDecl := mkStageDecl 0 w1 [].

  (** 4.1 Inside binders: bound local variables on Axis 2 & Axis 4 are protected *)

  Example reg_lift2_inside_stage_binder :
    let t := stage_cell 1 d_w1 |> tm_univ (c_bstg 0 2) in
    lift 2 5 0 t = t.
  Proof. reflexivity. Qed.

  Example reg_lift4_inside_nested_term_binders :
    let t := cell_decl 1 lift_reg_A |> cell_decl 1 (tm_btm 0) |> tm_btm 1 in
    lift 4 3 0 t = t.
  Proof. reflexivity. Qed.

  Example reg_unlift2_and_unlift4_closed_binders :
    unlift 2 0 (stage_cell 1 d_w1 |> tm_univ (c_bstg 0 1)) =
      Some (stage_cell 1 d_w1 |> tm_univ (c_bstg 0 1)) /\
    unlift 4 0 lift_reg_P = Some lift_reg_P.
  Proof. split; reflexivity. Qed.

  Example reg_sub4_preserves_inner_bound :
    sub 4 lift_reg_U0 0 lift_reg_P = lift_reg_P.
  Proof. reflexivity. Qed.

  Example reg_sub2_preserves_inner_bound :
    let t := stage_cell 1 d_w1 |> tm_univ (c_bstg 0 3) in
    sub 2 (tm_stage (c_ord 0 7)) 0 t = t.
  Proof. reflexivity. Qed.

  (** 4.2 Outside binders: free local variables shifted/substituted/decremented *)

  Example reg_lift4_shifts_free_across_binder :
    lift 4 3 0 (cell_decl 1 (tm_btm 0) |> tm_btm 1) =
    (cell_decl 1 (tm_btm 3) |> tm_btm 4).
  Proof. reflexivity. Qed.

  Example reg_lift2_shifts_free_across_binder :
    let d_open0 := mkStageDecl 0 w1 [c_bstg 0 1] in
    let d_open3 := mkStageDecl 0 w1 [c_bstg 3 1] in
    lift 2 3 0 (stage_cell 1 d_open0 |> tm_univ (c_bstg 1 2)) =
    (stage_cell 1 d_open3 |> tm_univ (c_bstg 4 2)).
  Proof. reflexivity. Qed.

  (** Open argument [Q = \w:A. (free #0, bound #0)] substituted under [\y:B. _] *)
  Example reg_sub4_open_arg_under_binder :
    let Q := cell_decl 1 lift_reg_A |> cell_earg (tm_btm 0) |> tm_btm 1 in
    sub 4 Q 0 (cell_decl 1 lift_reg_B |> tm_btm 1) =
    (cell_decl 1 lift_reg_B |>
      cell_decl 1 lift_reg_A |>
      cell_earg (tm_btm 0) |>
      tm_btm 2).
  Proof. reflexivity. Qed.

  (** Open stage [(bstg 0)^{+2}] substituted under stage binder into [U((bstg 1)^{+3})] *)
  Example reg_sub2_open_stage_offset_fusion_under_binder :
    sub 2 (tm_stage (c_bstg 0 2)) 0
          (stage_cell 1 d_w1 |> tm_univ (c_bstg 1 3)) =
    (stage_cell 1 d_w1 |> tm_univ (c_bstg 1 5)).
  Proof. reflexivity. Qed.

  Example reg_sub2_and_sub4_decrement_higher_free_vars :
    sub 4 lift_reg_U0 0 (cell_decl 1 lift_reg_A |> tm_btm 3) =
      (cell_decl 1 lift_reg_A |> tm_btm 2) /\
    sub 2 (tm_stage (c_ord 0 0)) 0 (stage_cell 1 d_w1 |> tm_univ (c_bstg 3 1)) =
      (stage_cell 1 d_w1 |> tm_univ (c_bstg 2 1)).
  Proof. split; reflexivity. Qed.

  (** 4.3 Mixed stage/term spines & cross-axis capture prevention *)

  Example reg_mixed_spine_I_poly_invariant :
    lift 2 4 0 (I_poly_bounded w1) = I_poly_bounded w1 /\
    lift 4 4 0 (I_poly_bounded w1) = I_poly_bounded w1.
  Proof. split; reflexivity. Qed.

  (** [P_mix] has a bound stage #0 AND a free stage #0 (= #1 under its binder);
      substituting [P_mix] via [sub 4] across an outer [stage_cell] shifts ONLY the
      free stage (#1 -> #2) while keeping the bound stage (#0) intact! *)
  Example reg_sub4_across_stage_binder_no_capture :
    let P_mix := stage_cell 1 d_w1 |>
                 cell_decl 1 (tm_univ (c_bstg 0 0)) |>
                 tm_univ (c_bstg 1 2) in
    sub 4 P_mix 0 (stage_cell 1 d_w1 |> tm_btm 0) =
    (stage_cell 1 d_w1 |>
      stage_cell 1 d_w1 |>
      cell_decl 1 (tm_univ (c_bstg 0 0)) |>
      tm_univ (c_bstg 2 2)).
  Proof. reflexivity. Qed.

  Example reg_sub2_across_term_binder :
    sub 2 (tm_stage (c_ord 0 4)) 0
          (cell_decl 1 (tm_univ (c_bstg 0 1)) |> tm_btm 0) =
    (cell_decl 1 (tm_univ (c_ord 0 5)) |> tm_btm 0).
  Proof. reflexivity. Qed.

  Example reg_transfinite_self_app_reduces :
    let T0 := cell_earg (I_poly_bounded w1) |>
              cell_earg (Id_poly_ty w1) |>
              cell_estage (tm_stage w1) |>
              I_poly_bounded w2 in
    compl (compl (compl T0)) = I_poly_bounded w1.
  Proof. reflexivity. Qed.

  (** 4.4 All 5 Birkhoff Seal Modes: O(1) skipping vs sound traversal *)

  (** Mode (1, 1, 0, 0) Polymorphic Template Seal:
      skips [lift 4], [sub 4], [subst_free 3] in O(1),
      while traversing [lift 2], [sub 2], [subst_free 1]! *)
  Example reg_seal_1100_polymorphic_template :
    let body := cell_decl 1 (tm_univ (c_bstg 0 1)) |> tm_btm 0 in
    let sealed := cell_seal 1 1 0 0 |> body in
    lift 4 5 0 sealed = sealed /\
    sub 4 lift_reg_U0 0 sealed = sealed /\
    lift 2 3 0 sealed =
      (cell_seal 1 1 0 0 |> cell_decl 1 (tm_univ (c_bstg 3 1)) |> tm_btm 0) /\
    op_step (cell_estage (tm_stage w1) |> I_poly_template_sealed w2) =
      (cell_seal 1 1 0 0 |>
        cell_decl 1 (tm_univ w1) |>
        cell_decl 1 (tm_btm 0) |>
        tm_btm 0).
  Proof. repeat split; reflexivity. Qed.

  (** Mode (1, 0, 1, 0) Locally Closed Seal:
      skips ALL local operations ([lift 2/4], [sub 2/4]), admits [subst_free 1/3] *)
  Example reg_seal_1010_locally_closed :
    let payload := cell_decl 1 (tm_univ (c_fstg d0 1)) |> tm_ftm d0 in
    let sealed  := cell_seal 1 0 1 0 |> payload in
    lift 2 5 0 sealed = sealed /\
    lift 4 5 0 sealed = sealed /\
    sub 2 (tm_stage (c_ord 0 3)) 0 sealed = sealed /\
    sub 4 lift_reg_U0 0 sealed = sealed /\
    subst_free 1 (fun _ => tm_stage (c_ord 0 2)) sealed =
      (cell_seal 1 0 1 0 |> cell_decl 1 (tm_univ (c_ord 0 3)) |> tm_ftm d0) /\
    subst_free 3 (fun _ => lift_reg_U0) sealed =
      (cell_seal 1 0 1 0 |> cell_decl 1 (tm_univ (c_fstg d0 1)) |> lift_reg_U0).
  Proof. repeat split; reflexivity. Qed.

  (** Mode (1, 1, 1, 0) Term-Closed Seal:
      skips [lift 4]/[sub 4], admits [lift 2]/[sub 2] and [subst_free 1/3] *)
  Example reg_seal_1110_term_closed :
    let sealed := cell_seal 1 1 1 0 |> cell_decl 1 (tm_univ (c_bstg 0 0)) |> tm_ftm d0 in
    lift 4 2 0 sealed = sealed /\
    sub 4 lift_reg_U0 0 sealed = sealed /\
    sub 2 (tm_stage (c_ord 0 1)) 0 sealed =
      (cell_seal 1 1 1 0 |> cell_decl 1 lift_reg_A |> tm_ftm d0) /\
    subst_free 3 (fun _ => lift_reg_U0) sealed =
      (cell_seal 1 1 1 0 |> cell_decl 1 (tm_univ (c_bstg 0 0)) |> lift_reg_U0).
  Proof. repeat split; reflexivity. Qed.

  (** Modes (1, 0, 0, 0) and (0, 0, 0, 0):
      skip local axes and axis 3; (1,0,0,0) admits axis 1 while (0,0,0,0) skips all 4! *)
  Example reg_seal_1000_and_0000 :
    let s1000 := cell_seal 1 0 0 0 |> tm_univ (c_fstg d0 0) in
    let s0000 := cell_seal 0 0 0 0 |> lift_reg_P in
    lift 2 2 0 s1000 = s1000 /\
    subst_free 3 (fun _ => lift_reg_U0) s1000 = s1000 /\
    subst_free 1 (fun _ => tm_stage (c_ord 0 1)) s1000 =
      (cell_seal 1 0 0 0 |> lift_reg_A) /\
    lift 2 2 0 s0000 = s0000 /\
    lift 4 2 0 s0000 = s0000 /\
    subst_free 1 (fun _ => tm_stage (c_ord 0 1)) s0000 = s0000 /\
    subst_free 3 (fun _ => lift_reg_U0) s0000 = s0000.
  Proof. repeat split; reflexivity. Qed.

End RegressionMatrix.
