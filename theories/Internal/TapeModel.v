(** Internal proof-only arithmetic representation for the native tape.
    It contains no typing judgments, contexts, or equality kernel.
    AlgebraicKernel is the sole executable calculus; this auxiliary
    representation supports scope/edit algebra and confluence proofs. *)

From Stdlib Require Import List Arith Lia ZArith Bool.
Import ListNotations.

(** ** 1. Integer keys [D] *)

Record D := mkD { d_val : Z }.

(** ** 2. Pure Numerical Syntax: [Coord], [Cell], and 1D Tape [tm] *)

Record Coord := mkCoord {
  co_sort   : nat; (** 0 = Stage atom, 1 = Universe head U(s), 2 = Term var *)
  co_axis   : nat; (** 0 = Ord const, 1 = D_stg, 2 = N_stg, 3 = D_tm, 4 = N_tm *)
  co_index  : Z;   (** >= 0 on even axes {0,2,4}; arbitrary Z on free-variable axes {1,3} *)
  co_offset : nat  (** (+offset) successor iteration for sorts {0,1}; 0 for sort 2 *)
}.

Record Cell (T : Type) := mkCell {
  c_role : nat;    (** 1 = term/elim/seal, 2 = Pi classifier *)
  c_k1   : nat;    (** D_stg mask in {0,1} *)
  c_k2   : nat;    (** N_stg mask in {0,1} *)
  c_k3   : nat;    (** D_tm  mask in {0,1} *)
  c_k4   : nat;    (** N_tm  mask in {0,1} *)
  c_ds   : Z;      (** local stage binder delta in {-1, 0, +1} *)
  c_dt   : Z;      (** local term binder delta in {-1, 0, +1} *)
  c_lim  : nat;    (** 1 = limit stage restriction (only on c_ds = +1), else 0 *)
  c_args : list T  (** Side branches *)
}.

Arguments mkCell {T}.
Arguments c_role {T}.
Arguments c_k1 {T}.
Arguments c_k2 {T}.
Arguments c_k3 {T}.
Arguments c_k4 {T}.
Arguments c_ds {T}.
Arguments c_dt {T}.
Arguments c_lim {T}.
Arguments c_args {T}.

Unset Elimination Schemes.
Inductive tm : Type :=
| Node (cells : list (Cell tm)) (head : Coord).
Set Elimination Schemes.

(** Standard atomic coordinate constructors *)
Definition c_ord  (t off : nat) : Coord := mkCoord 0 0 (Z.of_nat t) off.
Definition c_fstg (x : D) (off : nat) : Coord := mkCoord 0 1 (d_val x) off.
Definition c_bstg (j off : nat) : Coord := mkCoord 0 2 (Z.of_nat j) off.
Definition c_univ (s : Coord) : Coord :=
  mkCoord 1 (co_axis s) (co_index s) (co_offset s).
Definition c_to_stage (h : Coord) : Coord :=
  mkCoord 0 (co_axis h) (co_index h) (co_offset h).
Definition c_ftm  (x : D) : Coord := mkCoord 2 3 (d_val x) 0.
Definition c_btm  (y : nat) : Coord := mkCoord 2 4 (Z.of_nat y) 0.

(** Standard 0-cell leaf constructors *)
Definition tm_stage (s : Coord) : tm := Node [] (c_to_stage s).
Definition tm_btm   (y : nat) : tm := Node [] (c_btm y).

(** Internal seal header and side-tree replacement. *)
Definition cell_seal (k1 k2 k3 k4 : nat) : Cell tm :=
  mkCell 1 k1 k2 k3 k4 0%Z 0%Z 0 [].


Definition with_args {T : Type} (args : list T) (c : Cell T) : Cell T :=
  mkCell (c_role c) (c_k1 c) (c_k2 c) (c_k3 c) (c_k4 c)
         (c_ds c) (c_dt c) (c_lim c) args.




Definition prepend_cell (c : Cell tm) (t : tm) : tm :=
  match t with Node cs hd => Node (c :: cs) hd end.

Infix "|>" := prepend_cell (at level 60, right associativity).

(** Mutual structural induction principle for [tm] *)
Section TmInd.
  Variables (P : tm -> Prop) (Pcell : Cell tm -> Prop) (Plist : list tm -> Prop).
  Hypothesis Hnil  : Plist [].
  Hypothesis Hcons : forall u us, P u -> Plist us -> Plist (u :: us).
  Hypothesis Hcell : forall c, Plist (c_args c) -> Pcell c.
  Hypothesis Hnode : forall cs hd, Forall Pcell cs -> P (Node cs hd).

  Fixpoint tm_ind_full (t : tm) : P t :=
    let fix go_tms (ts : list tm) : Plist ts :=
      match ts with
      | [] => Hnil
      | u :: us => Hcons u us (tm_ind_full u) (go_tms us)
      end
    in
    let fix go_cells (cs : list (Cell tm)) : Forall Pcell cs :=
      match cs with
      | [] => Forall_nil Pcell
      | c :: rest => Forall_cons c (Hcell c (go_tms (c_args c))) (go_cells rest)
      end
    in
    match t with
    | Node cs hd => Hnode cs hd (go_cells cs)
    end.
End TmInd.

(** Standard [Forall]-specialized structural induction on [tm] *)
Lemma tm_ind (P : tm -> Prop)
  (Hnode : forall cs hd,
     Forall (fun c => Forall P (c_args c)) cs -> P (Node cs hd)) :
  forall t, P t.
Proof.
  apply (tm_ind_full P (fun c => Forall P (c_args c)) (Forall P)).
  - exact (Forall_nil P).
  - intros u us Hu Hus; exact (Forall_cons u Hu Hus).
  - intros c Hargs; exact Hargs.
  - exact Hnode.
Qed.

(** ** 3. Structural and scoping checks [H = 0] *)

Definition sqZ (z : Z) : nat := Z.to_nat (z * z).
Definition eq_nat_ind (c a : nat) : nat := 1 - ((a - c) + (c - a)).

Lemma sqZ_eq_0 z : sqZ z = 0 <-> z = 0%Z.
Proof.
  unfold sqZ; split; [| intros ->; reflexivity].
  destruct z as [|p|p]; [reflexivity | |]; simpl; intros H;
    pose proof (Pos2Nat.is_pos (p * p)); lia.
Qed.

Definition H_coord (h : Coord) : nat :=
  let s   := Z.of_nat (co_sort h) in
  let a   := Z.of_nat (co_axis h) in
  let i   := co_index h in
  let off := Z.of_nat (co_offset h) in
  sqZ (s * (s - 1) * (s - 2)) +
  sqZ (s * (s - 1) * (a - 3) * (a - 4)) +
  sqZ ((s - 2) * a * (a - 1) * (a - 2)) +
  sqZ ((a - 1) * (a - 3) * Z.of_nat (Z.to_nat (- i))) +
  sqZ (s * (s - 1) * off).

Definition H_cell {T : Type} (c : Cell T) : nat :=
  let r  := Z.of_nat (c_role c) in
  let k1 := Z.of_nat (c_k1 c) in
  let k2 := Z.of_nat (c_k2 c) in
  let k3 := Z.of_nat (c_k3 c) in
  let k4 := Z.of_nat (c_k4 c) in
  let ds := c_ds c in
  let dt := c_dt c in
  let L  := Z.of_nat (c_lim c) in
  let A  := length (c_args c) in
  let AZ := Z.of_nat A in
  let K  := (k1 * k2 * k3 * k4)%Z in
  let S  := (ds * ds + dt * dt)%Z in
  let Q  := (ds + dt)%Z in
  sqZ (k1 * (k1 - 1)) + sqZ (k2 * (k2 - 1)) +
  sqZ (k3 * (k3 - 1)) + sqZ (k4 * (k4 - 1)) +
  sqZ (L * (L - 1)) +
  sqZ (k2 * (1 - k1)) + sqZ (k3 * (1 - k1)) +
  sqZ (k4 * (1 - k2)) + sqZ (k4 * (1 - k3)) +
  sqZ (S - K) +
  sqZ ((r - 1) * (r - 2)) + sqZ ((1 - Q) * (r - 1)) +
  sqZ (L * (ds - 1)) +
  sqZ ((1 - S) * AZ) +
  sqZ (S * Z.of_nat (1 - A)) +
  sqZ (S * (ds - 1) * (AZ - 1)).

Definition H_bound (l1 m l3 n : nat) (h : Coord) : nat :=
  let a   := co_axis h in
  let idx := Z.to_nat (co_index h) in
  eq_nat_ind 1 a * (1 - l1) +
  eq_nat_ind 2 a * ((idx + 1) - m) +
  eq_nat_ind 3 a * (1 - l3) +
  eq_nat_ind 4 a * ((idx + 1) - n).

Fixpoint H_scoped (sigma l1 m l3 n : nat) (t : tm) : nat :=
  let fix go_list (sig l1' m' l3' n' : nat) (ts : list tm) : nat :=
    match ts with
    | [] => 0
    | u :: us => H_scoped sig l1' m' l3' n' u + go_list sig l1' m' l3' n' us
    end
  in
  let fix go_cells (l1' m' l3' n' : nat) (cs : list (Cell tm)) (hd : Coord) : nat :=
    match cs with
    | [] =>
        H_coord hd +
        H_bound l1' m' l3' n' hd +
        (1 - sigma) * (1 - co_sort hd) +
        sigma * co_sort hd
    | c :: rest =>
        let sig_arg := Z.to_nat (c_ds c * c_ds c) in
        let nl1 := c_k1 c * l1' in
        let nm  := c_k2 c * m' + Z.to_nat (c_ds c) in
        let nl3 := c_k3 c * l3' in
        let nn  := c_k4 c * n' + Z.to_nat (c_dt c) in
        H_cell c +
        go_list sig_arg l1' m' l3' n' (c_args c) +
        go_cells nl1 nm nl3 nn rest hd
    end
  in
  match t with
  | Node cs hd =>
      (sigma - 1) + sigma * length cs + go_cells l1 m l3 n cs hd
  end.

Definition wf_raw (t : tm) : Prop :=
  exists m n, H_scoped 0 1 m 1 n t = 0.

(** ** 4. 4-Axis Unified Scope Algebra with O(1) Seal Skipping *)

Definition cell_mask (ax : nat) {T : Type} (c : Cell T) : nat :=
  eq_nat_ind 1 ax * c_k1 c +
  eq_nat_ind 2 ax * c_k2 c +
  eq_nat_ind 3 ax * c_k3 c +
  eq_nat_ind 4 ax * c_k4 c.

Definition cell_disp (ax : nat) {T : Type} (c : Cell T) : Z :=
  if Nat.eqb ax 2 then c_ds c
  else if Nat.eqb ax 4 then c_dt c
  else 0%Z.

Definition cell_delta (ax : nat) {T : Type} (c : Cell T) : nat :=
  Z.to_nat (cell_disp ax c).

(** Local lifting [lift ax amount cutoff t]:
    Compares [Z.of_nat c] (the updated inner cutoff, fixing Issue #1) against
    [co_index hd] directly in Z so negative raw coordinates are never clamped. *)
Fixpoint lift (ax amount cutoff : nat) (t : tm) : tm :=
  let fix go_list (c : nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => lift ax amount c u :: go_list c us
    end
  in
  let fix go_cells (c : nat) (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] =>
        if andb (Nat.eqb (co_axis hd) ax) (Z.leb (Z.of_nat c) (co_index hd))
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

Fixpoint unlift (ax cutoff : nat) (t : tm) : option tm :=
  let fix go_list (c : nat) (ts : list tm) : option (list tm) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match unlift ax c u, go_list c us with
        | Some u', Some us' => Some (u' :: us')
        | _, _ => None
        end
    end
  in
  let fix go_cells (c : nat) (cs : list (Cell tm)) (hd : Coord) : option tm :=
    match cs with
    | [] =>
        if Nat.eqb (co_axis hd) ax then
          if Z.ltb (co_index hd) (Z.of_nat c) then Some (Node [] hd)
          else if Z.eqb (co_index hd) (Z.of_nat c) then None
          else Some (Node [] (mkCoord (co_sort hd) (co_axis hd)
                                      (co_index hd - 1)%Z (co_offset hd)))
        else Some (Node [] hd)
    | cell :: rest =>
        match go_list c (c_args cell) with
        | None => None
        | Some args' =>
            let cell' := with_args args' cell in
            if Nat.eqb (cell_mask ax cell) 0 then
              Some (Node (cell' :: rest) hd)
            else
              option_map (prepend_cell cell')
                         (go_cells (c + cell_delta ax cell) rest hd)
        end
    end
  in
  match t with Node cs hd => go_cells cutoff cs hd end.

Definition splice_coord (hd hd_p : Coord) : Coord :=
  mkCoord (co_sort hd_p + (2 - co_sort hd) * co_sort hd)
          (co_axis hd_p)
          (co_index hd_p)
          (co_offset hd_p + co_offset hd).

Definition splice_tm (hd : Coord) (p : tm) : tm :=
  match p with
  | Node cs_p hd_p => Node cs_p (splice_coord hd hd_p)
  end.

(** 2D-lifted local substitution at explicit local depths [(d2, d4)] *)
Fixpoint sub_at (ax : nat) (p : tm) (d2 d4 : nat) (t : tm) : tm :=
  let fix go_list (e2 e4 : nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => sub_at ax p e2 e4 u :: go_list e2 e4 us
    end
  in
  let fix go_cells (e2 e4 : nat) (cs : list (Cell tm)) (hd : Coord) : tm :=
    let target := if Nat.eqb ax 2 then e2 else e4 in
    match cs with
    | [] =>
        if Nat.eqb (co_axis hd) ax then
          if Z.ltb (co_index hd) (Z.of_nat target) then Node [] hd
          else if Z.eqb (co_index hd) (Z.of_nat target) then
            let p' := if Nat.eqb ax 2 then lift 2 e2 0 p
                      else lift 2 e2 0 (lift 4 e4 0 p) in
            splice_tm hd p'
          else
            Node [] (mkCoord (co_sort hd) (co_axis hd)
                             (co_index hd - 1)%Z (co_offset hd))
        else Node [] hd
    | cell :: rest =>
        let cell' := with_args (go_list e2 e4 (c_args cell)) cell in
        if Nat.eqb (cell_mask ax cell) 0 then
          Node (cell' :: rest) hd
        else
          let nd2 := c_k2 cell * e2 + Z.to_nat (c_ds cell) in
          let nd4 := c_k4 cell * e4 + Z.to_nat (c_dt cell) in
          cell' |> go_cells nd2 nd4 rest hd
    end
  in
  match t with Node cs hd => go_cells d2 d4 cs hd end.

Definition sub (ax : nat) (p : tm) (cutoff : nat) (t : tm) : tm :=
  sub_at ax p (eq_nat_ind 2 ax * cutoff) (eq_nat_ind 4 ax * cutoff) t.

Fixpoint subst_free (ax : nat) (rho : D -> tm) (t : tm) : tm :=
  let fix go_list (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => subst_free ax rho u :: go_list us
    end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] =>
        if Nat.eqb (co_axis hd) ax then
          splice_tm hd (rho (mkD (co_index hd)))
        else Node [] hd
    | cell :: rest =>
        let cell' := with_args (go_list (c_args cell)) cell in
        if Nat.eqb (cell_mask ax cell) 0 then
          Node (cell' :: rest) hd
        else
          cell' |> go_cells rest hd
    end
  in
  match t with Node cs hd => go_cells cs hd end.

(** ** 5. Non-Chaining Dipole Annihilation and Parallel Development *)

Definition is_seal_b {T : Type} (c : Cell T) : bool :=
  andb (Z.eqb (c_ds c) 0%Z) (Z.eqb (c_dt c) 0%Z).

Definition is_neg_b {T : Type} (c : Cell T) : bool :=
  andb (Nat.eqb (c_role c) 1) (Z.ltb (c_ds c + c_dt c)%Z 0%Z).

Definition neg_axis {T : Type} (c : Cell T) : nat :=
  if Z.eqb (c_ds c) (-1)%Z then 2 else 4.

Fixpoint peel_pos_cells (ax : nat) (cs : list (Cell tm)) (hd : Coord) : option tm :=
  match cs with
  | [] => None
  | c :: rest =>
      if is_seal_b c then peel_pos_cells ax rest hd
      else if andb (Nat.eqb (c_role c) 1) (Z.eqb (cell_disp ax c) 1%Z)
      then Some (Node rest hd)
      else None
  end.

Definition peel_pos (ax : nat) (m : tm) : option tm :=
  match m with Node cs hd => peel_pos_cells ax cs hd end.

Definition same_header {T1 T2 : Type} (c1 : Cell T1) (c2 : Cell T2) : Prop :=
  c_role c1 = c_role c2 /\
  c_k1 c1 = c_k1 c2 /\ c_k2 c1 = c_k2 c2 /\
  c_k3 c1 = c_k3 c2 /\ c_k4 c1 = c_k4 c2 /\
  c_ds c1 = c_ds c2 /\ c_dt c1 = c_dt c2 /\
  c_lim c1 = c_lim c2.

Definition cell_subsort_ok (c : Cell tm) (e : tm) : Prop :=
  wf_raw e /\
  let sig := Z.to_nat (c_ds c * c_ds c) in
  Forall (fun u => exists m n, H_scoped sig 1 m 1 n u = 0) (c_args c) /\
  (is_seal_b c = true ->
   exists m, H_scoped 0 (c_k1 c) (c_k2 c * m) (c_k3 c) 0 e = 0).

(** Nonrecursive cell result selection. The beta case keeps the original
    redex guard as well as the reduced-body guard (non-chaining). *)
Definition CellResult (c c' : Cell tm) (m m' out : tm) : Prop :=
  out = (c' |> m') \/
  (is_seal_b c = true /\ out = m') \/
  (is_neg_b c = true /\
   exists p p' b', c_args c = [p] /\ c_args c' = [p'] /\
     peel_pos (neg_axis c) m <> None /\
     peel_pos (neg_axis c) m' = Some b' /\
     out = sub (neg_axis c) p' 0 b').

Inductive pstep : tm -> tm -> Prop :=
| ps_head hd :
    H_coord hd = 0 ->
    pstep (Node [] hd) (Node [] hd)
| ps_node c c' m m' out :
    H_cell c = 0 ->
    cell_subsort_ok c m ->
    same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') ->
    pstep m m' ->
    CellResult c c' m m' out ->
    pstep (c |> m) out.

Lemma ps_cell c c' m m' :
    H_cell c = 0 -> cell_subsort_ok c m -> same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') -> pstep m m' ->
    pstep (c |> m) (c' |> m').
Proof. intros; eapply ps_node; eauto; left; reflexivity. Qed.

Lemma seal_args_empty (c : Cell tm) : H_cell c = 0 -> is_seal_b c = true -> c_args c = [].
Proof.
  intros Hc Hs. unfold is_seal_b in Hs.
  apply andb_true_iff in Hs as [Hs Ht].
  apply Z.eqb_eq in Hs, Ht. unfold H_cell in Hc; rewrite Hs, Ht in Hc.
  assert (Hlen : sqZ (Z.of_nat (length (c_args c))) = 0).
  { replace ((1 - (0 * 0 + 0 * 0)) * Z.of_nat (length (c_args c)))%Z
      with (Z.of_nat (length (c_args c))) in Hc by ring; lia. }
  apply sqZ_eq_0 in Hlen; apply length_zero_iff_nil; lia.
Qed.

Lemma ps_seal_out c m m' :
    H_cell c = 0 -> is_seal_b c = true -> cell_subsort_ok c m ->
    pstep m m' -> pstep (c |> m) m'.
Proof.
  intros Hc Hs Hsub Hm; eapply ps_node with (c' := c) (m' := m');
    try assumption.
  - unfold same_header; repeat split; reflexivity.
  - rewrite (seal_args_empty c Hc Hs); constructor.
  - right; left; auto.
Qed.

Lemma ps_beta c p p' m m' b' :
    H_cell c = 0 -> is_neg_b c = true -> cell_subsort_ok c m ->
    c_args c = [p] -> pstep p p' -> pstep m m' ->
    peel_pos (neg_axis c) m <> None ->
    peel_pos (neg_axis c) m' = Some b' ->
    pstep (c |> m) (sub (neg_axis c) p' 0 b').
Proof.
  intros Hc Hneg Hsub Ha Hp Hm He1 He2.
  eapply ps_node with (c' := with_args [p'] c) (m' := m');
    try assumption.
  - unfold same_header, with_args; simpl; repeat split; reflexivity.
  - rewrite Ha; simpl; constructor; [exact Hp | constructor].
  - right; right; split; [exact Hneg | exists p, p', b'; simpl; auto].
Qed.

Fixpoint compl (t : tm) : tm :=
  let fix go_list (ts : list tm) : list tm :=
    match ts with [] => [] | u :: us => compl u :: go_list us end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] => Node [] hd
    | c :: rest =>
        let c' := with_args (go_list (c_args c)) c in
        let orig_m := Node rest hd in
        let cm := go_cells rest hd in
        if is_seal_b c then cm
        else if is_neg_b c then
          let ax := neg_axis c in
          match peel_pos ax orig_m, c_args c', peel_pos ax cm with
          | Some _, [p'], Some body' => sub ax p' 0 body'
          | _, _, _ => c' |> cm
          end
        else c' |> cm
    end
  in
  match t with Node cs hd => go_cells cs hd end.

Definition mask_eqb {T1 T2 : Type} (c1 : Cell T1) (c2 : Cell T2) : bool :=
  Nat.eqb (c_k1 c1) (c_k1 c2) && Nat.eqb (c_k2 c1) (c_k2 c2) &&
  Nat.eqb (c_k3 c1) (c_k3 c2) && Nat.eqb (c_k4 c1) (c_k4 c2).

Fixpoint op_step (t : tm) : tm :=
  let fix go_list (ts : list tm) : list tm :=
    match ts with [] => [] | u :: us => op_step u :: go_list us end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] => Node [] hd
    | c :: rest =>
        let c' := with_args (go_list (c_args c)) c in
        let orig_m := Node rest hd in
        let cm := go_cells rest hd in
        if is_neg_b c then
          let ax := neg_axis c in
          match peel_pos ax orig_m, c_args c', peel_pos ax cm with
          | Some _, [p'], Some body' =>
              match cm, p' with
              | Node (sc :: _) _, Node (sp :: rest_p) hd_p =>
                  if is_seal_b sc && is_seal_b sp && mask_eqb sc sp then
                    cell_seal (c_k1 sc) (c_k2 sc) (c_k3 sc) (c_k4 sc) |>
                      sub ax (Node rest_p hd_p) 0 body'
                  else sub ax p' 0 body'
              | _, _ => sub ax p' 0 body'
              end
          | _, _, _ => c' |> cm
          end
        else c' |> cm
    end
  in
  match t with Node cs hd => go_cells cs hd end.

Inductive msteps : tm -> tm -> Prop :=
| ms_refl t : msteps t t
| ms_step t u v : pstep t u -> msteps u v -> msteps t v.

Definition Conv (t1 t2 : tm) : Prop :=
  wf_raw t1 /\ wf_raw t2 /\ exists w, wf_raw w /\ msteps t1 w /\ msteps t2 w.

