(** * CoreSpec.v: Unified Untagged Arithmetic Cell-Tape Type Theory
      System: V^{Tape}_{LN,Box} + M_{(D_stg x N_stg) x (D_tm x N_tm)}

    Self-contained, zero-Admitted Rocq reference specification implementing:
    1. 2x2 Orthogonal LN axes (1: D_stg, 2: N_stg, 3: D_tm, 4: N_tm) + 0: Ord,
       with Birkhoff's 5 downward-closed O(1) seal modes.
    2. Universe U(s) absorbed into 4-field [Coord] (co_sort = 1), removing
       [cell_univ], [c_star], [c_top], and all negative magic indices.
    3. 5 Cross-Polytope basis cells {(+-1,0), (0,+-1), (0,0)} with S = K.
    4. Single branchless [splice_coord]/[splice_tm], exact Z-cutoff [lift]/[unlift],
       2D-lifted [sub_at]/[sub] (Issue #1 fix), and 2-rule [pstep].
    5. Collapsed Cell-Driven Judgment Kernel (notes/03_judgment_collapse.md):
       - Bundled [Ctx] + polymorphic [lookup_free]/[lookup_local] + [step_ctx]
       - [WfCtx] (3 rules) + [Check] (2 rules; WfDom/WfArg are aliases)
       - [HasType] (6 rules: h_head, h_lam, h_pi, h_elim, h_seal, ty_cumul)
       - [DefEq] (5 rules: eq_conv, eq_trans, eq_cumul, eq_eta_dir, eq_frame)
       - [WfSpine] (structural predicate) + complete Qed proofs deriving the specialized
         stage/term typing, congruence, and eta rules without axioms. *)

From Stdlib Require Import List Arith Lia ZArith Bool.
Import ListNotations.

(** ** 1. Ordered Z-Torsor [D] (opaque affine coordinate wrapper) *)

Record D := mkD { d_val : Z }.
Definition d0 : D := mkD 0%Z.
Definition d_shift (x : D) (k : Z) : D := mkD (d_val x + k)%Z.
Definition d_diff (y x : D) : Z := (d_val y - d_val x)%Z.
Definition d_lt (x y : D) : Prop := (0 < d_diff y x)%Z.
Definition d_le (x y : D) : Prop := (0 <= d_diff y x)%Z.
Definition d_eqb (x y : D) : bool := Z.eqb (d_diff x y) 0%Z.
Definition d_ltb (x y : D) : bool := Z.ltb 0%Z (d_diff y x).

(** ** 2. Pure Numerical Syntax: [Coord], [Cell], and 1D Tape [tm] *)

Record Coord := mkCoord {
  co_sort   : nat; (** 0 = Stage atom, 1 = Universe head U(s), 2 = Term var *)
  co_axis   : nat; (** 0 = Ord const, 1 = D_stg, 2 = N_stg, 3 = D_tm, 4 = N_tm *)
  co_index  : Z;   (** >= 0 on even axes {0,2,4}; arbitrary Z on odd torsors {1,3} *)
  co_offset : nat  (** (+offset) successor iteration for sorts {0,1}; 0 for sort 2 *)
}.

Record Cell (T : Type) := mkCell {
  c_role : nat;    (** 1 = term/elim/seal, 2 = Pi classifier *)
  c_k1   : nat;    (** D_stg mask in {0,1} *)
  c_k2   : nat;    (** N_stg mask in {0,1} *)
  c_k3   : nat;    (** D_tm  mask in {0,1} *)
  c_k4   : nat;    (** N_tm  mask in {0,1} *)
  c_ds   : Z;      (** N_stg charge in {-1, 0, +1} *)
  c_dt   : Z;      (** N_tm  charge in {-1, 0, +1} *)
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
Definition c_succ (s : Coord) : Coord :=
  mkCoord (co_sort s) (co_axis s) (co_index s) (S (co_offset s)).
Definition c_univ (s : Coord) : Coord :=
  mkCoord 1 (co_axis s) (co_index s) (co_offset s).
Definition c_to_stage (h : Coord) : Coord :=
  mkCoord 0 (co_axis h) (co_index h) (co_offset h).
Definition c_ftm  (x : D) : Coord := mkCoord 2 3 (d_val x) 0.
Definition c_btm  (y : nat) : Coord := mkCoord 2 4 (Z.of_nat y) 0.

(** Standard 0-cell leaf constructors *)
Definition tm_stage (s : Coord) : tm := Node [] (c_to_stage s).
Definition tm_univ  (s : Coord) : tm := Node [] (c_univ s).
Definition tm_ftm   (x : D) : tm := Node [] (c_ftm x).
Definition tm_btm   (y : nat) : tm := Node [] (c_btm y).

(** The 5 Cross-Polytope Standard Basis Cells and Cell Transformers *)
Definition cell_stage (r lim : nat) (u : tm) (lows : list tm) : Cell tm :=
  mkCell r 1 1 1 1 1%Z 0%Z lim (u :: lows).
Definition cell_estage (s : tm) : Cell tm :=
  mkCell 1 1 1 1 1 (-1)%Z 0%Z 0 [s].
Definition cell_decl (r : nat) (A : tm) : Cell tm :=
  mkCell r 1 1 1 1 0%Z 1%Z 0 [A].
Definition cell_earg (P : tm) : Cell tm :=
  mkCell 1 1 1 1 1 0%Z (-1)%Z 0 [P].
Definition cell_seal (k1 k2 k3 k4 : nat) : Cell tm :=
  mkCell 1 k1 k2 k3 k4 0%Z 0%Z 0 [].

Definition with_role (r : nat) {T : Type} (c : Cell T) : Cell T :=
  mkCell r (c_k1 c) (c_k2 c) (c_k3 c) (c_k4 c)
         (c_ds c) (c_dt c) (c_lim c) (c_args c).

Definition with_args {T : Type} (args : list T) (c : Cell T) : Cell T :=
  mkCell (c_role c) (c_k1 c) (c_k2 c) (c_k3 c) (c_k4 c)
         (c_ds c) (c_dt c) (c_lim c) args.

Definition dual_elim (c : Cell tm) (P : tm) : Cell tm :=
  mkCell 1 1 1 1 1 (- c_ds c)%Z (- c_dt c)%Z 0 [P].

Definition pos_axis {T : Type} (c : Cell T) : nat :=
  if Z.eqb (c_ds c) 1%Z then 2 else 4.

Definition var0_for {T : Type} (c : Cell T) : tm :=
  Node [] (mkCoord (2 * Z.to_nat (c_dt c)) (pos_axis c) 0%Z 0).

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

(** ** 3. Branchless Polynomial / Monus Hamiltonians [H = 0] *)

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

Fixpoint free_below (is_bound it_bound : D) (t : tm) : Prop :=
  let fix go_list (it : D) (ts : list tm) : Prop :=
    match ts with
    | [] => True
    | u :: us => free_below is_bound it u /\ go_list it us
    end
  in
  let fix go_cells (it : D) (cs : list (Cell tm)) (hd : Coord) : Prop :=
    match cs with
    | [] =>
        (co_axis hd = 1 -> d_lt (mkD (co_index hd)) is_bound) /\
        (co_axis hd = 3 -> d_lt (mkD (co_index hd)) it)
    | c :: rest =>
        go_list it (c_args c) /\
        ((c_k1 c = 0 /\ c_k3 c = 0) \/
         (c_k1 c = 1 /\ c_k3 c = 0 /\
            go_cells d0 rest hd) \/
         (c_k1 c = 1 /\ c_k3 c = 1 /\ go_cells it rest hd))
    end
  in
  match t with Node cs hd => go_cells it_bound cs hd end.

(** Constructive idempotent gauge projections onto [H_coord = 0] and [H_cell = 0] *)
Definition synthesize_coord (g : Coord) : Coord :=
  let s := Nat.min 2 (co_sort g) in
  let is_tm := s / 2 in
  let a := (1 - is_tm) * Nat.min 2 (co_axis g) +
           is_tm * (3 + Nat.min 1 (co_axis g - 3)) in
  let odd := eq_nat_ind 1 a + eq_nat_ind 3 a in
  let idx := if Nat.eqb odd 1 then co_index g
             else Z.of_nat (Z.to_nat (co_index g)) in
  let off := (1 - is_tm) * co_offset g in
  mkCoord s a idx off.

Definition synthesize_cell {T : Type} (def : T) (c : Cell T) : Cell T :=
  let k1 := Nat.min 1 (c_k1 c) in
  let k2 := k1 * Nat.min 1 (c_k2 c) in
  let k3 := k1 * Nat.min 1 (c_k3 c) in
  let k4 := k2 * k3 * Nat.min 1 (c_k4 c) in
  if Nat.eqb k4 0 then
    mkCell 1 k1 k2 k3 0 0%Z 0%Z 0 []
  else
    let '(ds, dt) :=
      if Z.ltb 0%Z (c_ds c) then (1%Z, 0%Z)
      else if Z.ltb (c_ds c) 0%Z then ((-1)%Z, 0%Z)
      else if Z.leb 0%Z (c_dt c) then (0%Z, 1%Z)
      else (0%Z, (-1)%Z)
    in
    let r := if Z.eqb (ds + dt)%Z 1%Z
             then 1 + Nat.min 1 (c_role c - 1) else 1 in
    let lim := if Z.eqb ds 1%Z then Nat.min 1 (c_lim c) else 0 in
    let args :=
      if Z.eqb ds 1%Z then
        match c_args c with [] => [def] | xs => xs end
      else
        match c_args c with [] => [def] | x :: _ => [x] end
    in
    mkCell r 1 1 1 1 ds dt lim args.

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

Definition shift_free (ax : nat) (k : Z) (t : tm) : tm :=
  subst_free ax (fun x =>
    if Nat.eqb ax 1 then tm_stage (c_fstg (d_shift x k) 0)
    else tm_ftm (d_shift x k)) t.

Definition open_stg (i : D) (t : tm) : tm := sub 2 (tm_stage (c_fstg i 0)) 0 t.
Definition open_tm  (i : D) (t : tm) : tm := sub 4 (tm_ftm i) 0 t.

(** Unified dependent eta-expansion across both local axes (2 and 4) *)
Definition eta_expand (c : Cell tm) (M : tm) : tm :=
  with_role 1 c |> (dual_elim c (var0_for c) |> lift (pos_axis c) 1 0 M).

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

(** ** 6. Bundled 4-Axis Context [Ctx], Two-Sided omega^2 Stages, and [Cumul] *)

Record ord_w2 := Ord { ord_tier : nat; ord_fin : nat }.
Definition ord_zero : ord_w2 := Ord 0 0.
Definition ord_lim  (t : nat) : ord_w2 := Ord t 0.
Definition ord_add  (a : ord_w2) (m : nat) : ord_w2 :=
  Ord (ord_tier a) (ord_fin a + m).
Definition ord_le (a b : ord_w2) : Prop :=
  ord_tier a < ord_tier b \/ (ord_tier a = ord_tier b /\ ord_fin a <= ord_fin b).
Definition ord_lt (a b : ord_w2) : Prop := ord_le (ord_add a 1) b.
Definition is_limit_ord (a : ord_w2) : Prop := 1 <= ord_tier a /\ ord_fin a = 0.

Record StageDecl := mkStageDecl {
  sd_lim  : nat;       (** 0 = any ordinal, 1 = limit ordinal (omega * t, t >= 1) *)
  sd_up   : Coord;     (** Upper bound U (co_sort = 0) *)
  sd_lows : list Coord (** Lower bounds [s_1; ...; s_k] (each co_sort = 0) *)
}.

(** Canonical embedding & inverse projection between [StageDecl] and [Cell tm] *)
Definition stage_cell (r : nat) (d : StageDecl) : Cell tm :=
  cell_stage r (sd_lim d) (tm_stage (sd_up d)) (map tm_stage (sd_lows d)).

Definition unstage_tm (t : tm) : Coord :=
  match t with Node _ hd => c_to_stage hd end.

Definition cell_to_sdecl (c : Cell tm) : StageDecl :=
  match c_args c with
  | u :: lows => mkStageDecl (c_lim c) (unstage_tm u) (map unstage_tm lows)
  | [] => mkStageDecl 0 (c_ord 0 0) []
  end.

Definition cell_to_dom (c : Cell tm) : tm :=
  match c_args c with
  | A :: _ => A
  | [] => tm_univ (c_ord 0 0)
  end.

(** Unified 4-layer context record and polymorphic free/local lookups *)
Record Ctx := mkCtx {
  ctx_Gs : list (D * StageDecl); ctx_is : D;
  ctx_Sg : list StageDecl;       ctx_m  : nat;
  ctx_Gt : list (D * tm);        ctx_it : D;
  ctx_Dl : list tm;              ctx_n  : nat
}.

Definition emp_ctx (is_b it_b : D) : Ctx :=
  mkCtx [] is_b [] 0 [] it_b [] 0.

Definition pad_ctx (rs rt : nat) (C : Ctx) : Ctx :=
  mkCtx (ctx_Gs C) (d_shift (ctx_is C) (Z.of_nat rs))
        (ctx_Sg C) (ctx_m C)
        (ctx_Gt C) (d_shift (ctx_it C) (Z.of_nat rt))
        (ctx_Dl C) (ctx_n C).

Fixpoint lookup_free {V : Type} (G : list (D * V)) (x : D) : option V :=
  match G with
  | [] => None
  | (y, v) :: G' => if d_eqb x y then Some v else lookup_free G' x
  end.

Fixpoint lookup_local {V : Type} (lift1 : V -> V) (L : list V) (idx : nat) : option V :=
  match L with
  | [] => None
  | v :: L' =>
      option_map lift1
        (match idx with 0 => Some v | S idx' => lookup_local lift1 L' idx' end)
  end.

Definition lift_coord_stg (amount cutoff : nat) (c : Coord) : Coord :=
  if andb (Nat.eqb (co_axis c) 2) (Z.leb (Z.of_nat cutoff) (co_index c))
  then mkCoord (co_sort c) (co_axis c) (co_index c + Z.of_nat amount)%Z (co_offset c)
  else c.

Definition lift_sdecl (amount cutoff : nat) (d : StageDecl) : StageDecl :=
  mkStageDecl (sd_lim d)
              (lift_coord_stg amount cutoff (sd_up d))
              (map (lift_coord_stg amount cutoff) (sd_lows d)).

(** Uniform cell-driven context transitions *)
Definition project_ctx (c : Cell tm) (C : Ctx) : Ctx :=
  if is_seal_b c then
    mkCtx (if Nat.eqb (c_k1 c) 1 then ctx_Gs C else [])
          (if Nat.eqb (c_k1 c) 1 then ctx_is C else d0)
          (if Nat.eqb (c_k2 c) 1 then ctx_Sg C else [])
          (if Nat.eqb (c_k2 c) 1 then ctx_m  C else 0)
          (if Nat.eqb (c_k3 c) 1 then ctx_Gt C else [])
          (if Nat.eqb (c_k3 c) 1 then ctx_it C else d0)
          (if Nat.eqb (c_k4 c) 1 then ctx_Dl C else [])
          (if Nat.eqb (c_k4 c) 1 then ctx_n  C else 0)
  else C.

Definition push_local (c : Cell tm) (C : Ctx) : Ctx :=
  if Z.eqb (c_ds c) 1%Z then
    mkCtx (ctx_Gs C) (ctx_is C)
          (cell_to_sdecl c :: ctx_Sg C) (S (ctx_m C))
          (ctx_Gt C) (ctx_it C)
          (map (lift 2 1 0) (ctx_Dl C)) (ctx_n C)
  else if Z.eqb (c_dt c) 1%Z then
    mkCtx (ctx_Gs C) (ctx_is C)
          (ctx_Sg C) (ctx_m C)
          (ctx_Gt C) (ctx_it C)
          (cell_to_dom c :: ctx_Dl C) (S (ctx_n C))
  else C.

Definition push_free (c : Cell tm) (C : Ctx) : Ctx :=
  if Z.eqb (c_ds c) 1%Z then
    mkCtx ((ctx_is C, cell_to_sdecl c) :: ctx_Gs C) (d_shift (ctx_is C) 1)
          (ctx_Sg C) (ctx_m C)
          (ctx_Gt C) (ctx_it C)
          (ctx_Dl C) (ctx_n C)
  else if Z.eqb (c_dt c) 1%Z then
    mkCtx (ctx_Gs C) (ctx_is C)
          (ctx_Sg C) (ctx_m C)
          ((ctx_it C, cell_to_dom c) :: ctx_Gt C) (d_shift (ctx_it C) 1)
          (ctx_Dl C) (ctx_n C)
  else C.

Definition step_ctx (c : Cell tm) (C : Ctx) : Ctx :=
  push_local c (project_ctx c C).

(** Stage interval semantics on [Ctx] *)
Definition eval_stage (F : D -> ord_w2) (B : nat -> ord_w2) (s : Coord) : ord_w2 :=
  let base :=
    match co_axis s with
    | 0 => ord_lim (Z.to_nat (co_index s))
    | 1 => F (mkD (co_index s))
    | 2 => B (Z.to_nat (co_index s))
    | _ => ord_zero
    end
  in ord_add base (co_offset s).

Definition sat_decl (F : D -> ord_w2) (B : nat -> ord_w2)
                    (val : ord_w2) (d : StageDecl) : Prop :=
  (sd_lim d = 1 -> is_limit_ord val) /\
  ord_lt val (eval_stage F B (sd_up d)) /\
  Forall (fun low => ord_lt (eval_stage F B low) val) (sd_lows d).

Definition ValidStageVal (C : Ctx) (F : D -> ord_w2) (B : nat -> ord_w2) : Prop :=
  (forall x d, d_lt x (ctx_is C) -> lookup_free (ctx_Gs C) x = Some d ->
     sat_decl F (fun _ => ord_zero) (F x) d) /\
  (forall j d, j < ctx_m C -> lookup_local (lift_sdecl 1 0) (ctx_Sg C) j = Some d ->
     sat_decl F B (B j) d).

Definition StageWf (C : Ctx) (s : Coord) : Prop :=
  H_scoped 1 1 (ctx_m C) 1 0 (Node [] s) = 0 /\
  (co_axis s = 1 -> exists d, d_lt (mkD (co_index s)) (ctx_is C) /\
                              lookup_free (ctx_Gs C) (mkD (co_index s)) = Some d).

Definition StageDeclWf (C : Ctx) (d : StageDecl) : Prop :=
  (sd_lim d = 0 \/ sd_lim d = 1) /\
  StageWf C (sd_up d) /\
  Forall (StageWf C) (sd_lows d).

Definition Inhabited (C : Ctx) (d : StageDecl) : Prop :=
  StageDeclWf C d /\
  forall F B, ValidStageVal C F B ->
    exists alpha : ord_w2, sat_decl F B alpha d.

Definition StageIn (C : Ctx) (s : Coord) (d : StageDecl) : Prop :=
  StageWf C s /\ StageDeclWf C d /\
  forall F B, ValidStageVal C F B -> sat_decl F B (eval_stage F B s) d.

Definition StageLe (C : Ctx) (s1 s2 : Coord) : Prop :=
  StageWf C s1 /\ StageWf C s2 /\
  forall F B, ValidStageVal C F B ->
    ord_le (eval_stage F B s1) (eval_stage F B s2).

Definition StageLt (C : Ctx) (s1 s2 : Coord) : Prop :=
  StageWf C s1 /\ StageWf C s2 /\
  forall F B, ValidStageVal C F B ->
    ord_lt (eval_stage F B s1) (eval_stage F B s2).

Definition Cumul (C : Ctx) (A B : tm) : Prop :=
  Conv A B \/ exists s1 s2, Conv A (tm_univ s1) /\
    StageLe C s1 s2 /\ Conv (tm_univ s2) B.

Lemma cum_conv C A B : Conv A B -> Cumul C A B.
Proof. unfold Cumul; auto. Qed.
Lemma cum_u C A B s1 s2 :
  Conv A (tm_univ s1) -> StageLe C s1 s2 -> Conv (tm_univ s2) B ->
  Cumul C A B.
Proof. intros; right; exists s1, s2; auto. Qed.

(** ** 7. Minimal Cell-Driven Judgment Kernel ([WfCtx], [HasType], [DefEq]) *)

Definition HeadType (C : Ctx) (hd : Coord) (T : tm) : Prop :=
  match co_sort hd, co_axis hd with
  | 1, _ => exists s2, StageLt C (c_to_stage hd) s2 /\ T = tm_univ s2
  | 2, 3 => d_lt (mkD (co_index hd)) (ctx_it C) /\
            lookup_free (ctx_Gt C) (mkD (co_index hd)) = Some T
  | 2, 4 => lookup_local (lift 4 1 0) (ctx_Dl C) (Z.to_nat (co_index hd)) = Some T
  | _, _ => False
  end.

(** A single positive-cell check: left queries its universe level, right
    queries an actual argument. No recursive premise is hidden in a match. *)
Definition CheckQuery := (Coord + tm)%type.

Definition query_subject (A : tm) (q : CheckQuery) : tm :=
  match q with inl _ => A | inr P => P end.

Definition query_type (A : tm) (q : CheckQuery) : tm :=
  match q with inl s => tm_univ s | inr _ => A end.

Definition StageCheck (C : Ctx) (d : StageDecl) (q : CheckQuery) : Prop :=
  match q with
  | inl s => s = sd_up d /\ Inhabited C d
  | inr P => exists s, P = tm_stage s /\ StageIn C s d
  end.

Inductive WfCtx : Ctx -> Prop :=
| ctx_emp is_b it_b :
    WfCtx (emp_ctx is_b it_b)
| ctx_free_pad C c s rs rt :
    WfCtx C ->
    ctx_m C = 0 ->
    ctx_n C = 0 ->
    Check C c (inl s) ->
    WfCtx (pad_ctx rs rt (push_free c C))
| ctx_local C c s :
    WfCtx C ->
    Check C c (inl s) ->
    WfCtx (push_local c C)

with Check : Ctx -> Cell tm -> CheckQuery -> Prop :=
| check_stg C d q :
    WfCtx C ->
    StageCheck C d q ->
    Check C (stage_cell 2 d) q
| check_tm C A q :
    HasType C (query_subject A q) (query_type A q) ->
    Check C (cell_decl 2 A) q

with HasType : Ctx -> tm -> tm -> Prop :=
| h_head C hd T :
    WfCtx C ->
    H_coord hd = 0 ->
    HeadType C hd T ->
    HasType C (Node [] hd) T
| h_lam C c M B s_dom s_cod :
    Check C c (inl s_dom) ->
    HasType (push_local c C) B (tm_univ s_cod) ->
    HasType (push_local c C) M B ->
    HasType C (with_role 1 c |> M) (c |> B)
| h_pi C c B s_dom s :
    Check C c (inl s_dom) ->
    StageLe C s_dom s ->
    HasType (push_local c C) B (lift 2 (Z.to_nat (c_ds c)) 0 (tm_univ s)) ->
    HasType C (c |> B) (tm_univ s)
| h_elim C c P M B :
    HasType C M (c |> B) ->
    Check C c (inr P) ->
    HasType C (dual_elim c P |> M) (sub (pos_axis c) P 0 B)
| h_seal C c E T s :
    WfCtx C ->
    H_cell c = 0 ->
    is_seal_b c = true ->
    HasType (project_ctx c C) T (tm_univ s) ->
    HasType (project_ctx c C) E T ->
    HasType C (c |> E) T
| ty_cumul C M A B s :
    HasType C M A ->
    Cumul C A B ->
    HasType C B (tm_univ s) ->
    HasType C M B.

Definition WfDom (C : Ctx) (c : Cell tm) (s : Coord) : Prop :=
  Check C c (inl s).
Definition WfArg (C : Ctx) (P : tm) (c : Cell tm) : Prop :=
  Check C c (inr P).

Lemma dom_stg C d : WfCtx C -> Inhabited C d ->
    WfDom C (stage_cell 2 d) (sd_up d).
Proof. intros; apply check_stg; simpl; auto. Qed.
Lemma dom_tm C A s : HasType C A (tm_univ s) -> WfDom C (cell_decl 2 A) s.
Proof. exact (check_tm C A (inl s)). Qed.
Lemma arg_stg C s d : WfCtx C -> StageIn C s d ->
    WfArg C (tm_stage s) (stage_cell 2 d).
Proof. intros; apply check_stg; simpl; eauto. Qed.
Lemma arg_tm C P A : HasType C P A -> WfArg C P (cell_decl 2 A).
Proof. exact (check_tm C A (inr P)). Qed.

Scheme wfctx_mut_ind := Induction for WfCtx Sort Prop
  with check_mut_ind := Induction for Check Sort Prop
  with hastype_mut_ind := Induction for HasType Sort Prop.
Combined Scheme kernel_ind from wfctx_mut_ind, check_mut_ind, hastype_mut_ind.

Lemma pad_ctx_zero C : pad_ctx 0 0 C = C.
Proof. destruct C as [Gs [is_b] Sg m Gt [it_b] Dl n].
  unfold pad_ctx, d_shift; simpl; now rewrite !Z.add_0_r.
Qed.
Lemma pad_ctx_add C rs rt ss st :
  pad_ctx ss st (pad_ctx rs rt C) = pad_ctx (rs + ss) (rt + st) C.
Proof. destruct C as [Gs [is_b] Sg m Gt [it_b] Dl n].
  unfold pad_ctx, d_shift; simpl; rewrite !Nat2Z.inj_add; f_equal; f_equal; lia.
Qed.

Lemma ctx_free C c s :
  WfCtx C -> ctx_m C = 0 -> ctx_n C = 0 -> WfDom C c s ->
  WfCtx (push_free c C).
Proof. intros; rewrite <- (pad_ctx_zero (push_free c C)); eauto using ctx_free_pad. Qed.

Lemma ctx_pad rs rt C :
  ctx_m C = 0 -> ctx_n C = 0 -> WfCtx C -> WfCtx (pad_ctx rs rt C).
Proof.
  intros Hm Hn Hw; induction Hw as [is_b it_b | C c s ps pt Hw IH Hm0 Hn0 Hd | C c s Hw IH Hd].
  - exact (ctx_emp (d_shift is_b (Z.of_nat rs)) (d_shift it_b (Z.of_nat rt))).
  - rewrite pad_ctx_add; eauto using ctx_free_pad.
  - inversion Hd; subst; simpl in Hm, Hn; lia.
Qed.

(** A one-hole cell frame: None denotes the continuation, Some m a
    singleton term argument with fixed continuation m. *)
Definition EqFrame := (Cell tm * option tm)%type.
Definition frame_ok (f : EqFrame) : Prop :=
  match snd f with None => True | Some _ => c_ds (fst f) = 0%Z end.
Definition frame_ctx (f : EqFrame) (C : Ctx) : Ctx :=
  match snd f with None => step_ctx (fst f) C | Some _ => C end.
Definition frame_fill (f : EqFrame) (x : tm) : tm :=
  match snd f with
  | None => fst f |> x
  | Some m => with_args [x] (fst f) |> m
  end.

Inductive DefEq : Ctx -> tm -> tm -> tm -> Prop :=
| eq_conv C M N T :
    HasType C M T ->
    HasType C N T ->
    Conv M N ->
    DefEq C M N T
| eq_trans C M N P T :
    DefEq C M N T ->
    DefEq C N P T ->
    DefEq C M P T
| eq_cumul C M N A B s :
    DefEq C M N A ->
    Cumul C A B ->
    HasType C B (tm_univ s) ->
    DefEq C M N B
| eq_eta_dir C c M B (forward : bool) :
    H_cell c = 0 ->
    c_role c = 2 ->
    HasType C M (c |> B) ->
    DefEq C (if forward then eta_expand c M else M)
            (if forward then M else eta_expand c M) (c |> B)
| eq_frame C f M N T U :
    frame_ok f ->
    HasType C (frame_fill f M) T ->
    HasType C (frame_fill f N) T ->
    DefEq (frame_ctx f C) M N U ->
    DefEq C (frame_fill f M) (frame_fill f N) T.

Lemma eq_eta C c M B :
    H_cell c = 0 -> c_role c = 2 -> HasType C M (c |> B) ->
    DefEq C (eta_expand c M) M (c |> B).
Proof. exact (eq_eta_dir C c M B true). Qed.

Lemma eq_sym C M N T : DefEq C M N T -> DefEq C N M T.
Proof.
  induction 1.
  - apply eq_conv; auto. destruct H1 as [HM [HN [w [Hw [Hmw Hnw]]]]].
    repeat split; auto; exists w; auto.
  - eauto using eq_trans.
  - eauto using eq_cumul.
  - destruct forward; [exact (eq_eta_dir C c M B false H H0 H1) |
                       exact (eq_eta_dir C c M B true H H0 H1)].
  - eauto using eq_frame.
Qed.

Lemma eq_body C c M M' T U :
    HasType C (c |> M) T -> HasType C (c |> M') T ->
    DefEq (step_ctx c C) M M' U ->
    DefEq C (c |> M) (c |> M') T.
Proof. exact (eq_frame C (c, None) M M' T U I). Qed.

Lemma eq_arg C c a a' M T U :
    c_ds c = 0%Z -> c_args c = [a] ->
    HasType C (c |> M) T ->
    HasType C (with_args [a'] c |> M) T ->
    DefEq C a a' U ->
    DefEq C (c |> M) (with_args [a'] c |> M) T.
Proof.
  intros Hd Ha HL HR HE.
  assert (Ec : with_args [a] c = c).
  { destruct c; simpl in *; subst; reflexivity. }
  pose proof (eq_frame C (c, Some M) a a' T U Hd) as Hf.
  change (HasType C (with_args [a] c |> M) T ->
    HasType C (with_args [a'] c |> M) T -> DefEq C a a' U ->
    DefEq C (with_args [a] c |> M) (with_args [a'] c |> M) T) in Hf.
  rewrite Ec in Hf; exact (Hf HL HR HE).
Qed.

(** ** 8. Mixed Stage/Term Spine Telescopes & Kernel Sanity Proofs *)

Lemma wfctx_lengths C :
  WfCtx C -> length (ctx_Sg C) = ctx_m C /\ length (ctx_Dl C) = ctx_n C.
Proof.
  induction 1 as [is_b it_b | C0 c s rs rt HWf IHWf Hm Hn HDom
                 | C0 c s HWf IHWf HDom].
  - simpl; split; reflexivity.
  - inversion HDom; subst; simpl; exact IHWf.
  - destruct IHWf as [HSg HDl]; inversion HDom; subst; simpl;
      [rewrite length_map |]; split; lia.
Qed.

Lemma check_typing_wfctx :
  (forall C, WfCtx C -> WfCtx C) /\
  (forall C c q, Check C c q -> WfCtx C) /\
  (forall C M T, HasType C M T -> WfCtx C).
Proof. apply kernel_ind; intros; eauto using ctx_emp, ctx_free_pad, ctx_local. Qed.

Lemma typing_wfctx :
  (forall C M T, HasType C M T -> WfCtx C) /\
  (forall C c s, WfDom C c s -> WfCtx C) /\
  (forall C P c, WfArg C P c -> WfCtx C).
Proof.
  destruct check_typing_wfctx as [_ [HC HT]]; repeat split; intros;
    eauto using HT, HC.
Qed.

Lemma hastype_wfctx C M T : HasType C M T -> WfCtx C.
Proof. apply (proj1 typing_wfctx). Qed.

Lemma wfdom_wfctx C c s : WfDom C c s -> WfCtx C.
Proof. apply (proj1 (proj2 typing_wfctx)). Qed.

Lemma extend_local C c s : WfDom C c s -> WfCtx (push_local c C).
Proof. intros H; exact (ctx_local C c s (wfdom_wfctx C c s H) H). Qed.

Lemma stage_coord_wf C s : StageWf C s -> co_sort s = 0.
Proof.
  intros [H _]; cbn [H_scoped length] in H; lia.
Qed.

Lemma H_coord_c_univ s : H_coord s = 0 -> co_sort s = 0 -> H_coord (c_univ s) = 0.
Proof.
  intros Hc Es; destruct s as [srt ax idx off]; simpl in Es; subst srt.
  change (0 + 0 + sqZ ((-2) * Z.of_nat ax * (Z.of_nat ax - 1) * (Z.of_nat ax - 2)) +
          sqZ ((Z.of_nat ax - 1) * (Z.of_nat ax - 3) * Z.of_nat (Z.to_nat (- idx))) + 0 = 0) in Hc.
  assert (H3 : sqZ ((-2) * Z.of_nat ax * (Z.of_nat ax - 1) * (Z.of_nat ax - 2)) = 0) by lia.
  assert (H4 : sqZ ((Z.of_nat ax - 1) * (Z.of_nat ax - 3) * Z.of_nat (Z.to_nat (- idx))) = 0) by lia.
  apply sqZ_eq_0 in H3.
  assert (H3' : ((-1) * Z.of_nat ax * (Z.of_nat ax - 1) * (Z.of_nat ax - 2) = 0)%Z) by nia.
  change (0 + 0 + sqZ ((-1) * Z.of_nat ax * (Z.of_nat ax - 1) * (Z.of_nat ax - 2)) +
          sqZ ((Z.of_nat ax - 1) * (Z.of_nat ax - 3) * Z.of_nat (Z.to_nat (- idx))) + 0 = 0).
  rewrite H3', H4; reflexivity.
Qed.

Lemma sdecl_roundtrip C d :
  StageDeclWf C d -> cell_to_sdecl (stage_cell 2 d) = d.
Proof.
  intros [_ [Hu Hl]]; destruct d as [lim up lows]; simpl in *.
  pose proof (stage_coord_wf C up Hu) as Eu.
  unfold cell_to_sdecl, stage_cell, cell_stage; simpl.
  f_equal.
  - destruct up; simpl in *; subst; reflexivity.
  - induction lows as [|x xs IH]; [reflexivity |].
    inversion Hl as [| ? ? Hx Hxs]; subst; simpl; f_equal; [| exact (IH Hxs)].
    pose proof (stage_coord_wf C x Hx); destruct x; simpl in *; subst; reflexivity.
Qed.

(** Structural [WfSpine] typing arbitrarily interleaved stage and term telescopes *)
Fixpoint push_spine (cs : list (Cell tm)) (C : Ctx) : Ctx :=
  match cs with
  | [] => C
  | c :: rest => push_spine rest (push_local c C)
  end.

Fixpoint lift_spine_stg (cs : list (Cell tm)) (s : Coord) : Coord :=
  match cs with
  | [] => s
  | c :: rest => lift_spine_stg rest (lift_coord_stg (Z.to_nat (c_ds c)) 0 s)
  end.

Fixpoint pi_spine (cs : list (Cell tm)) (B : tm) : tm :=
  match cs with
  | [] => B
  | c :: rest => c |> pi_spine rest B
  end.

Fixpoint lam_spine (cs : list (Cell tm)) (M : tm) : tm :=
  match cs with
  | [] => M
  | c :: rest => with_role 1 c |> lam_spine rest M
  end.

Fixpoint WfSpine (C : Ctx) (cs : list (Cell tm)) (s : Coord) : Prop :=
  match cs with
  | [] => WfCtx C /\ StageWf C s
  | c :: rest => exists s_dom, WfDom C c s_dom /\ StageLe C s_dom s /\
      WfSpine (push_local c C) rest (lift_coord_stg (Z.to_nat (c_ds c)) 0 s)
  end.

Lemma sp_nil C s : WfCtx C -> StageWf C s -> WfSpine C [] s.
Proof. simpl; auto. Qed.
Lemma sp_cons C c cs s_dom s : WfDom C c s_dom -> StageLe C s_dom s ->
    WfSpine (push_local c C) cs (lift_coord_stg (Z.to_nat (c_ds c)) 0 s) ->
    WfSpine C (c :: cs) s.
Proof. simpl; intros; eauto. Qed.

Lemma lift_univ_stg delta s :
  lift 2 delta 0 (tm_univ s) = tm_univ (lift_coord_stg delta 0 s).
Proof.
  unfold tm_univ, c_univ, lift_coord_stg; simpl.
  destruct (Nat.eqb (co_axis s) 2), (Z.leb 0 (co_index s)); reflexivity.
Qed.

Theorem hastype_pi_spine C cs s B :
  WfSpine C cs s ->
  HasType (push_spine cs C) B (tm_univ (lift_spine_stg cs s)) ->
  HasType C (pi_spine cs B) (tm_univ s).
Proof.
  revert C s B; induction cs as [|c cs IH]; intros C s B H HB;
    simpl in *; [exact HB |].
  destruct H as [s_dom [Hdom [Hle Hsp]]].
  eapply h_pi; [exact Hdom | exact Hle |].
  rewrite lift_univ_stg; eapply IH; eauto.
Qed.

Theorem hastype_lam_spine C cs s B M :
  WfSpine C cs s ->
  HasType (push_spine cs C) B (tm_univ (lift_spine_stg cs s)) ->
  HasType (push_spine cs C) M B ->
  HasType C (lam_spine cs M) (pi_spine cs B).
Proof.
  revert C s B M; induction cs as [|c cs IH]; intros C s B M H HB HM;
    simpl in *; [exact HM |].
  destruct H as [s_dom [Hdom [Hle Hsp]]].
  eapply h_lam; [exact Hdom | exact (hastype_pi_spine _ _ _ _ Hsp HB) | eapply IH; eauto].
Qed.

(** ** 9. Derivability of Specialized Typing, Congruence, and Eta Rules *)

Lemma h_btm_derived C y T :
  WfCtx C -> lookup_local (lift 4 1 0) (ctx_Dl C) y = Some T ->
  HasType C (tm_btm y) T.
Proof.
  intros Hw Hlk; apply h_head; [exact Hw | destruct y; reflexivity |].
  unfold HeadType; simpl; rewrite Nat2Z.id; exact Hlk.
Qed.

Lemma h_ftm_derived C x T :
  WfCtx C -> d_lt x (ctx_it C) -> lookup_free (ctx_Gt C) x = Some T ->
  HasType C (tm_ftm x) T.
Proof.
  intros Hw Hlt Hlk; apply h_head; [exact Hw | reflexivity |].
  unfold HeadType; simpl; destruct x; simpl in *; exact (conj Hlt Hlk).
Qed.

Lemma h_univ_derived C s1 s2 :
  WfCtx C -> co_sort s1 = 0 -> StageLt C s1 s2 ->
  HasType C (tm_univ s1) (tm_univ s2).
Proof.
  intros Hw Es Hlt.
  pose proof Hlt as [[Hs1 _] _].
  cbn [H_scoped length] in Hs1.
  assert (Hc1 : H_coord s1 = 0) by lia.
  apply h_head; [exact Hw | exact (H_coord_c_univ s1 Hc1 Es) |].
  unfold HeadType; simpl; exists s2; split; [| reflexivity].
  destruct s1; simpl in *; subst; exact Hlt.
Qed.

Lemma h_decl_lam_derived C A B M sa sb :
  HasType C A (tm_univ sa) ->
  HasType (push_local (cell_decl 2 A) C) B (tm_univ sb) ->
  HasType (push_local (cell_decl 2 A) C) M B ->
  HasType C (cell_decl 1 A |> M) (cell_decl 2 A |> B).
Proof.
  intros HA HB HM; exact (h_lam C (cell_decl 2 A) M B sa sb (dom_tm C A sa HA) HB HM).
Qed.

Lemma h_stg_lam_derived C d B M sb :
  WfCtx C ->
  Inhabited C d ->
  HasType (push_local (stage_cell 2 d) C) B (tm_univ sb) ->
  HasType (push_local (stage_cell 2 d) C) M B ->
  HasType C (stage_cell 1 d |> M) (stage_cell 2 d |> B).
Proof.
  intros Hw Hinh HB HM.
  exact (h_lam C (stage_cell 2 d) M B (sd_up d) sb (dom_stg C d Hw Hinh) HB HM).
Qed.

Lemma h_earg_derived C M P A B :
  HasType C M (cell_decl 2 A |> B) ->
  HasType C P A ->
  HasType C (cell_earg P |> M) (sub 4 P 0 B).
Proof.
  intros HM HP; exact (h_elim C (cell_decl 2 A) P M B HM (arg_tm C P A HP)).
Qed.

Lemma h_estage_derived C M s d B :
  HasType C M (stage_cell 2 d |> B) ->
  StageIn C s d ->
  HasType C (cell_estage (tm_stage s) |> M) (sub 2 (tm_stage s) 0 B).
Proof.
  intros HM Hs.
  exact (h_elim C (stage_cell 2 d) (tm_stage s) M B HM
                (arg_stg C s d (hastype_wfctx _ _ _ HM) Hs)).
Qed.

Section DerivedDefEq.
  Hypothesis Heta :
    forall C c M B,
      H_cell c = 0 -> c_role c = 2 ->
      HasType C M (c |> B) ->
      HasType C (eta_expand c M) (c |> B).

  Theorem defeq_typed C M N T :
    DefEq C M N T -> HasType C M T /\ HasType C N T.
  Proof.
    induction 1; try (destruct forward); intuition eauto using ty_cumul.
  Qed.

  Lemma eq_decl_lam_derived C A A' B M M' sa sb :
    DefEq C A A' (tm_univ sa) ->
    HasType (push_local (cell_decl 2 A) C) B (tm_univ sb) ->
    DefEq (push_local (cell_decl 2 A) C) M M' B ->
    HasType C (cell_decl 1 A' |> M') (cell_decl 2 A |> B) ->
    DefEq C (cell_decl 1 A |> M) (cell_decl 1 A' |> M') (cell_decl 2 A |> B).
  Proof.
    intros HA HB HM Hrhs.
    destruct (defeq_typed _ _ _ _ HA) as [HA_l _].
    destruct (defeq_typed _ _ _ _ HM) as [HM_l HM_r].
    pose proof (h_decl_lam_derived C A B M sa sb HA_l HB HM_l) as Hlhs.
    pose proof (h_decl_lam_derived C A B M' sa sb HA_l HB HM_r) as Hmid.
    eapply eq_trans;
      [ exact (eq_body C (cell_decl 1 A) M M' _ B Hlhs Hmid HM)
      | exact (eq_arg C (cell_decl 1 A) A A' M' _ (tm_univ sa)
                      eq_refl eq_refl Hmid Hrhs HA) ].
  Qed.

  Lemma eq_earg_derived C M M' P P' A B :
    DefEq C M M' (cell_decl 2 A |> B) ->
    DefEq C P P' A ->
    HasType C (cell_earg P' |> M') (sub 4 P 0 B) ->
    DefEq C (cell_earg P |> M) (cell_earg P' |> M') (sub 4 P 0 B).
  Proof.
    intros HM HP Hrhs.
    destruct (defeq_typed _ _ _ _ HM) as [HM_l HM_r].
    destruct (defeq_typed _ _ _ _ HP) as [HP_l _].
    pose proof (h_earg_derived C M P A B HM_l HP_l) as Hlhs.
    pose proof (h_earg_derived C M' P A B HM_r HP_l) as Hmid.
    eapply eq_trans;
      [ exact (eq_body C (cell_earg P) M M' _ (cell_decl 2 A |> B) Hlhs Hmid HM)
      | exact (eq_arg C (cell_earg P) P P' M' _ A eq_refl eq_refl Hmid Hrhs HP) ].
  Qed.

  Lemma eq_stg_lam_derived C d B M M' sb :
    WfCtx C ->
    Inhabited C d ->
    HasType (push_local (stage_cell 2 d) C) B (tm_univ sb) ->
    DefEq (push_local (stage_cell 2 d) C) M M' B ->
    DefEq C (stage_cell 1 d |> M) (stage_cell 1 d |> M') (stage_cell 2 d |> B).
  Proof.
    intros Hw Hinh HB HM.
    destruct (defeq_typed _ _ _ _ HM) as [HM_l HM_r].
    exact (eq_body C (stage_cell 1 d) M M' _ B
             (h_stg_lam_derived C d B M sb Hw Hinh HB HM_l)
             (h_stg_lam_derived C d B M' sb Hw Hinh HB HM_r) HM).
  Qed.

  Lemma eq_seal_derived C c E E' T s :
    WfCtx C ->
    H_cell c = 0 ->
    is_seal_b c = true ->
    HasType (project_ctx c C) T (tm_univ s) ->
    DefEq (project_ctx c C) E E' T ->
    DefEq C (c |> E) (c |> E') T.
  Proof.
    intros Hw Hc Hs HT HE.
    destruct (defeq_typed _ _ _ _ HE) as [HE_l HE_r].
    assert (Hstep : step_ctx c C = project_ctx c C).
    { unfold step_ctx, push_local, is_seal_b in *.
      apply andb_true_iff in Hs as [Eds Edt].
      apply Z.eqb_eq in Eds; apply Z.eqb_eq in Edt; rewrite Eds, Edt; reflexivity. }
    eapply eq_body;
      [ exact (h_seal C c E T s Hw Hc Hs HT HE_l)
      | exact (h_seal C c E' T s Hw Hc Hs HT HE_r)
      | rewrite Hstep; exact HE ].
  Qed.
End DerivedDefEq.

(** ** 10. Canonical Polymorphic Examples via Mixed 3-Cell Spine *)

Definition id_poly_spine (u : Coord) : list (Cell tm) :=
  [ stage_cell 2 (mkStageDecl 0 u []);
    cell_decl  2 (tm_univ (c_bstg 0 0));
    cell_decl  2 (tm_btm 0) ].

Definition Id_poly_ty (u : Coord) : tm :=
  pi_spine (id_poly_spine u) (tm_btm 1).

Definition I_poly_bounded (u : Coord) : tm :=
  lam_spine (id_poly_spine u) (tm_btm 0).

Definition I_poly_template_sealed (u : Coord) : tm :=
  stage_cell 1 (mkStageDecl 0 u []) |>
    (cell_seal 1 1 0 0 |>
      lam_spine [cell_decl 2 (tm_univ (c_bstg 0 0)); cell_decl 2 (tm_btm 0)]
                (tm_btm 0)).
