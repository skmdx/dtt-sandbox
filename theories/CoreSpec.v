(** * CoreSpec.v: Unified Untagged Arithmetic Cell-Tape Type Theory
      System: V^{Tape}_{LN,Box} + M_{(D_stg x N_stg) x (D_tm x N_tm)}

    Self-contained Rocq reference specification implementing the 4 unifying
    principles from [notes/01_audit_and_redesign.md]:
    1. 2x2 Orthogonal LN axes (1: D_stg, 2: N_stg, 3: D_tm, 4: N_tm) + 0: Ord,
       with Birkhoff's 5 downward-closed O(1) seal modes.
    2. Universe U(s) absorbed into 4-field [Coord] (co_sort = 1), removing
       [cell_univ], [c_star], [c_top], and all negative magic indices.
    3. 5 Cross-Polytope basis cells {(+-1,0), (0,+-1), (0,0)} with S = K,
       removing stuck empty-argument GC cells to preserve Canonicity.
    4. Single branchless [splice_coord], 2D-lifted [sub], and non-chaining
       parallel reduction [pstep] / [compl] / [op_step]. *)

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

(** Zero custom sum types and zero booleans in the syntax data structures. *)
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

(** The 5 Cross-Polytope Standard Basis Cells *)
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

Definition prepend_cell (c : Cell tm) (t : tm) : tm :=
  match t with Node cs hd => Node (c :: cs) hd end.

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

(** ** 3. Branchless Polynomial / Monus Hamiltonians [H = 0] *)

Definition sqZ (z : Z) : nat := Z.to_nat (z * z).
Definition eq_nat_ind (c a : nat) : nat := 1 - ((a - c) + (c - a)).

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
  let K  := k1 * k2 * k3 * k4 in
  let S  := ds * ds + dt * dt in
  let Q  := ds + dt in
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

(** Raw untyped well-formedness for terms/types (sigma = 0) *)
Definition wf_raw (t : tm) : Prop :=
  exists m n, H_scoped 0 1 m 1 n t = 0.

(** Free torsor bound check (x < i_s on axis 1, x < i_t on axis 3), O(1)-skipping seals *)
Fixpoint free_below (is_bound it_bound : D) (t : tm) : Prop :=
  let fix go_list (ts : list tm) : Prop :=
    match ts with
    | [] => True
    | u :: us => free_below is_bound it_bound u /\ go_list us
    end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : Prop :=
    match cs with
    | [] =>
        (co_axis hd = 1 -> d_lt (mkD (co_index hd)) is_bound) /\
        (co_axis hd = 3 -> d_lt (mkD (co_index hd)) it_bound)
    | c :: rest =>
        go_list (c_args c) /\
        ((c_k1 c = 0 /\ c_k3 c = 0) \/
         (c_k1 c = 1 /\ c_k3 c = 0 /\
            free_below is_bound d0 (Node rest hd)) \/
         (c_k1 c = 1 /\ c_k3 c = 1 /\ go_cells rest hd))
    end
  in
  match t with Node cs hd => go_cells cs hd end.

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

Definition map_cell (f : tm -> tm) (c : Cell tm) : Cell tm :=
  mkCell (c_role c) (c_k1 c) (c_k2 c) (c_k3 c) (c_k4 c)
         (c_ds c) (c_dt c) (c_lim c) (map f (c_args c)).

(** Local lifting [lift ax amount cutoff t] for ax in {2, 4} (O(1) on k_ax = 0) *)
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
        if andb (Nat.eqb (co_axis hd) ax) (Nat.leb cutoff (Z.to_nat (co_index hd)))
        then Node [] (mkCoord (co_sort hd) (co_axis hd)
                              (co_index hd + Z.of_nat amount)%Z (co_offset hd))
        else Node [] hd
    | cell :: rest =>
        let args' := go_list c (c_args cell) in
        let cell' := mkCell (c_role cell) (c_k1 cell) (c_k2 cell) (c_k3 cell) (c_k4 cell)
                            (c_ds cell) (c_dt cell) (c_lim cell) args' in
        if Nat.eqb (cell_mask ax cell) 0 then
          Node (cell' :: rest) hd
        else
          prepend_cell cell' (go_cells (c + cell_delta ax cell) rest hd)
    end
  in
  match t with Node cs hd => go_cells cutoff cs hd end.

(** Partial left-inverse [unlift ax cutoff t] characterizing the fresh_1 counit image *)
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
          let idx := Z.to_nat (co_index hd) in
          if Nat.ltb idx c then Some (Node [] hd)
          else if Nat.eqb idx c then None
          else Some (Node [] (mkCoord (co_sort hd) (co_axis hd)
                                      (Z.of_nat (idx - 1)) (co_offset hd)))
        else Some (Node [] hd)
    | cell :: rest =>
        match go_list c (c_args cell) with
        | None => None
        | Some args' =>
            let cell' := mkCell (c_role cell) (c_k1 cell) (c_k2 cell) (c_k3 cell) (c_k4 cell)
                                (c_ds cell) (c_dt cell) (c_lim cell) args' in
            if Nat.eqb (cell_mask ax cell) 0 then
              Some (Node (cell' :: rest) hd)
            else
              option_map (prepend_cell cell')
                         (go_cells (c + cell_delta ax cell) rest hd)
        end
    end
  in
  match t with Node cs hd => go_cells cutoff cs hd end.

(** Branchless leaf coordinate splicing for all 4 axes:
    (s_h, s_p) : (0,0)->0, (1,0)->1, (2,1)->1, (2,2)->2 *)
Definition splice_coord (hd hd_p : Coord) : Coord :=
  mkCoord (co_sort hd_p + (2 - co_sort hd) * co_sort hd)
          (co_axis hd_p)
          (co_index hd_p)
          (co_offset hd_p + co_offset hd).

(** Unified 2D-lifted local substitution [sub ax p cutoff t] for ax in {2, 4}.
    Tracks both local stage depth d2 and local term depth d4 to prevent
    cross-axis local stage variable capture when [sub 4] crosses [cell_stage]. *)
Fixpoint sub (ax : nat) (p : tm) (cutoff : nat) (t : tm) : tm :=
  let fix go_list (d2 d4 : nat) (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => sub_at d2 d4 u :: go_list d2 d4 us
    end
  with sub_at (d2 d4 : nat) (u : tm) : tm :=
    match u with Node cs hd => go_cells d2 d4 cs hd end
  with go_cells (d2 d4 : nat) (cs : list (Cell tm)) (hd : Coord) : tm :=
    let target := if Nat.eqb ax 2 then d2 else d4 in
    match cs with
    | [] =>
        if Nat.eqb (co_axis hd) ax then
          let idx := Z.to_nat (co_index hd) in
          if Nat.ltb idx target then Node [] hd
          else if Nat.eqb idx target then
            let p' := lift 2 d2 0 (lift 4 d4 0 p) in
            match p' with
            | Node cs_p hd_p => Node cs_p (splice_coord hd hd_p)
            end
          else
            Node [] (mkCoord (co_sort hd) (co_axis hd)
                             (Z.of_nat (idx - 1)) (co_offset hd))
        else Node [] hd
    | cell :: rest =>
        let args' := go_list d2 d4 (c_args cell) in
        let cell' := mkCell (c_role cell) (c_k1 cell) (c_k2 cell) (c_k3 cell) (c_k4 cell)
                            (c_ds cell) (c_dt cell) (c_lim cell) args' in
        if Nat.eqb (cell_mask ax cell) 0 then
          Node (cell' :: rest) hd
        else
          let nd2 := c_k2 cell * d2 + Z.to_nat (c_ds cell) in
          let nd4 := c_k4 cell * d4 + Z.to_nat (c_dt cell) in
          prepend_cell cell' (go_cells nd2 nd4 rest hd)
    end
  in
  let init_d2 := eq_nat_ind 2 ax * cutoff in
  let init_d4 := eq_nat_ind 4 ax * cutoff in
  sub_at init_d2 init_d4 t.

(** Zero-shift parallel free-parameter substitution [subst_free ax rho t]
    for ax in {1, 3} (ax = 1: free stages; ax = 3: free terms).
    Requires each [rho x] to be locally closed (m = 0, n = 0); O(1) skips k_ax = 0. *)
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
          match rho (mkD (co_index hd)) with
          | Node cs_p hd_p => Node cs_p (splice_coord hd hd_p)
          end
        else Node [] hd
    | cell :: rest =>
        let args' := go_list (c_args cell) in
        let cell' := mkCell (c_role cell) (c_k1 cell) (c_k2 cell) (c_k3 cell) (c_k4 cell)
                            (c_ds cell) (c_dt cell) (c_lim cell) args' in
        if Nat.eqb (cell_mask ax cell) 0 then
          Node (cell' :: rest) hd
        else
          prepend_cell cell' (go_cells rest hd)
    end
  in
  match t with Node cs hd => go_cells cs hd end.

(** Diagonal torsor shift [shift_free ax k t] *)
Definition shift_free (ax : nat) (k : Z) (t : tm) : tm :=
  subst_free ax (fun x =>
    if Nat.eqb ax 1 then tm_stage (c_fstg (d_shift x k) 0)
    else tm_ftm (d_shift x k)) t.

(** Orthogonal LN opening bridges (both special cases of unified [sub]!) *)
Definition open_stg (i : D) (t : tm) : tm := sub 2 (tm_stage (c_fstg i 0)) 0 t.
Definition open_tm  (i : D) (t : tm) : tm := sub 4 (tm_ftm i) 0 t.

(** ** 5. Non-Chaining Dipole Annihilation and Parallel Development *)

Definition is_seal_b {T : Type} (c : Cell T) : bool :=
  andb (Z.eqb (c_ds c) 0%Z) (Z.eqb (c_dt c) 0%Z).

Definition is_neg_b {T : Type} (c : Cell T) : bool :=
  andb (Nat.eqb (c_role c) 1) (Z.ltb (c_ds c + c_dt c)%Z 0%Z).

Definition neg_axis {T : Type} (c : Cell T) : nat :=
  if Z.eqb (c_ds c) (-1)%Z then 2 else 4.

(** Peels transparent seals to expose a matching positive lambda-binder on [ax] *)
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

(** Sort & seal boundary invariant: ensures [wf_raw] closure and O(1) seal soundness *)
Definition cell_subsort_ok (c : Cell tm) (e : tm) : Prop :=
  wf_raw e /\
  let sig := Z.to_nat (c_ds c * c_ds c) in
  Forall (fun u => exists m n, H_scoped sig 1 m 1 n u = 0) (c_args c) /\
  (is_seal_b c = true ->
   exists m, H_scoped 0 (c_k1 c) (c_k2 c * m) (c_k3 c) 0 e = 0).

(** Parallel reduction [pstep] (4 constructors covering all 5 cells and seals) *)
Inductive pstep : tm -> tm -> Prop :=
| ps_head hd :
    H_coord hd = 0 ->
    pstep (Node [] hd) (Node [] hd)
| ps_cell c c' m m' :
    H_cell c = 0 ->
    cell_subsort_ok c m ->
    same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') ->
    pstep m m' ->
    pstep (prepend_cell c m) (prepend_cell c' m')
| ps_seal_out c m m' :
    H_cell c = 0 ->
    is_seal_b c = true ->
    cell_subsort_ok c m ->
    pstep m m' ->
    pstep (prepend_cell c m) m'
| ps_beta c p p' m m' b' :
    H_cell c = 0 ->
    is_neg_b c = true ->
    cell_subsort_ok c m ->
    c_args c = [p] ->
    pstep p p' ->
    pstep m m' ->
    peel_pos (neg_axis c) m <> None ->
    peel_pos (neg_axis c) m' = Some b' ->
    pstep (prepend_cell c m) (sub (neg_axis c) p' 0 b').

(** Maximal parallel development [compl]: unwraps all seals and contracts
    only dipoles originally present in the source tape (Tait-Martin-Lof target). *)
Fixpoint compl (t : tm) : tm :=
  let fix go_list (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => compl u :: go_list us
    end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] => Node [] hd
    | c :: rest =>
        let c' := mkCell (c_role c) (c_k1 c) (c_k2 c) (c_k3 c) (c_k4 c)
                         (c_ds c) (c_dt c) (c_lim c) (go_list (c_args c)) in
        let orig_m := Node rest hd in
        let cm := go_cells rest hd in
        if is_seal_b c then cm
        else if is_neg_b c then
          let ax := neg_axis c in
          match peel_pos ax orig_m, c_args c', peel_pos ax cm with
          | Some _, [p'], Some body' => sub ax p' 0 body'
          | _, _, _ => prepend_cell c' cm
          end
        else prepend_cell c' cm
    end
  in
  match t with Node cs hd => go_cells cs hd end.

(** Seal-preserving operational parallel evaluator [op_step] with constant folding *)
Definition mask_eqb {T1 T2 : Type} (c1 : Cell T1) (c2 : Cell T2) : bool :=
  Nat.eqb (c_k1 c1) (c_k1 c2) && Nat.eqb (c_k2 c1) (c_k2 c2) &&
  Nat.eqb (c_k3 c1) (c_k3 c2) && Nat.eqb (c_k4 c1) (c_k4 c2).

Fixpoint op_step (t : tm) : tm :=
  let fix go_list (ts : list tm) : list tm :=
    match ts with
    | [] => []
    | u :: us => op_step u :: go_list us
    end
  in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] => Node [] hd
    | c :: rest =>
        let c' := mkCell (c_role c) (c_k1 c) (c_k2 c) (c_k3 c) (c_k4 c)
                         (c_ds c) (c_dt c) (c_lim c) (go_list (c_args c)) in
        let orig_m := Node rest hd in
        let cm := go_cells rest hd in
        if is_neg_b c then
          let ax := neg_axis c in
          match peel_pos ax orig_m, c_args c', peel_pos ax cm with
          | Some _, [p'], Some body' =>
              match cm, p' with
              | Node (sc :: _) _, Node (sp :: rest_p) hd_p =>
                  if is_seal_b sc && is_seal_b sp && mask_eqb sc sp then
                    prepend_cell (cell_seal (c_k1 sc) (c_k2 sc) (c_k3 sc) (c_k4 sc))
                                 (sub ax (Node rest_p hd_p) 0 body')
                  else sub ax p' 0 body'
              | _, _ => sub ax p' 0 body'
              end
          | _, _, _ => prepend_cell c' cm
          end
        else prepend_cell c' cm
    end
  in
  match t with Node cs hd => go_cells cs hd end.

(** Multi-step parallel reduction and untyped conversion [Conv] *)
Inductive msteps : tm -> tm -> Prop :=
| ms_refl t : msteps t t
| ms_step t u v : pstep t u -> msteps u v -> msteps t v.

Definition Conv (t1 t2 : tm) : Prop :=
  wf_raw t1 /\ wf_raw t2 /\ exists w, wf_raw w /\ msteps t1 w /\ msteps t2 w.

(** ** 6. Pure Stage Contexts, Two-Sided omega^2 Interval Semantics, and Cumul *)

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

Definition fstctx := list (D * StageDecl). (** Gamma_stg *)
Definition lstctx := list StageDecl.       (** Sigma *)
Definition ftmctx := list (D * tm).        (** Gamma_tm *)
Definition ltmctx := list tm.              (** Delta *)

Fixpoint lookup_fstg (Gs : fstctx) (x : D) : option StageDecl :=
  match Gs with
  | [] => None
  | (y, decl) :: Gs' => if d_eqb x y then Some decl else lookup_fstg Gs' x
  end.

Definition lift_coord_stg (amount cutoff : nat) (c : Coord) : Coord :=
  if andb (Nat.eqb (co_axis c) 2) (Nat.leb cutoff (Z.to_nat (co_index c)))
  then mkCoord (co_sort c) 2 (co_index c + Z.of_nat amount)%Z (co_offset c)
  else c.

Definition lift_sdecl (amount cutoff : nat) (d : StageDecl) : StageDecl :=
  mkStageDecl (sd_lim d)
              (lift_coord_stg amount cutoff (sd_up d))
              (map (lift_coord_stg amount cutoff) (sd_lows d)).

Fixpoint lookup_lstg (Sg : lstctx) (j : nat) : option StageDecl :=
  match Sg with
  | [] => None
  | d :: Sg' =>
      option_map (lift_sdecl 1 0)
                 (match j with 0 => Some d | S j' => lookup_lstg Sg' j' end)
  end.

Fixpoint lookup_ftm (Gt : ftmctx) (x : D) : option tm :=
  match Gt with
  | [] => None
  | (y, A) :: Gt' => if d_eqb x y then Some A else lookup_ftm Gt' x
  end.

Fixpoint lookup_ltm (Dl : ltmctx) (y : nat) : option tm :=
  match Dl with
  | [] => None
  | A :: Dl' =>
      option_map (lift 4 1 0)
                 (match y with 0 => Some A | S y' => lookup_ltm Dl' y' end)
  end.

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

Definition ValidStageVal (Gs : fstctx) (Sg : lstctx) (is_b : D) (m : nat)
                         (F : D -> ord_w2) (B : nat -> ord_w2) : Prop :=
  (forall x d, d_lt x is_b -> lookup_fstg Gs x = Some d ->
     sat_decl F (fun _ => ord_zero) (F x) d) /\
  (forall j d, j < m -> lookup_lstg Sg j = Some d ->
     sat_decl F B (B j) d).

Definition StageWf (Gs : fstctx) (is_b : D) (m : nat) (s : Coord) : Prop :=
  H_scoped 1 1 m 1 0 (Node [] s) = 0 /\
  (co_axis s = 1 -> exists d, d_lt (mkD (co_index s)) is_b /\
                              lookup_fstg Gs (mkD (co_index s)) = Some d).

Definition StageDeclWf (Gs : fstctx) (is_b : D) (m : nat) (d : StageDecl) : Prop :=
  (sd_lim d = 0 \/ sd_lim d = 1) /\
  StageWf Gs is_b m (sd_up d) /\
  Forall (StageWf Gs is_b m) (sd_lows d).

Definition Inhabited (Gs : fstctx) (Sg : lstctx) (is_b : D) (m : nat)
                     (d : StageDecl) : Prop :=
  StageDeclWf Gs is_b m d /\
  forall F B, ValidStageVal Gs Sg is_b m F B ->
    exists alpha : ord_w2, sat_decl F B alpha d.

(** Pure stage context well-formedness (completely decoupled from Typing!) *)
Inductive WfStageCtx : fstctx -> lstctx -> D -> nat -> Prop :=
| wsc_emp is_b :
    WfStageCtx [] [] is_b 0
| wsc_pad Gs is_b r :
    WfStageCtx Gs [] is_b 0 ->
    WfStageCtx Gs [] (d_shift is_b (Z.of_nat r)) 0
| wsc_fstg Gs is_b d :
    WfStageCtx Gs [] is_b 0 ->
    Inhabited Gs [] is_b 0 d ->
    WfStageCtx ((is_b, d) :: Gs) [] (d_shift is_b 1) 0
| wsc_lstg Gs Sg is_b m d :
    WfStageCtx Gs Sg is_b m ->
    Inhabited Gs Sg is_b m d ->
    WfStageCtx Gs (d :: Sg) is_b (S m).

Definition StageLe (Gs : fstctx) (Sg : lstctx) (is_b : D) (m : nat)
                   (s1 s2 : Coord) : Prop :=
  StageWf Gs is_b m s1 /\ StageWf Gs is_b m s2 /\
  forall F B, ValidStageVal Gs Sg is_b m F B ->
    ord_le (eval_stage F B s1) (eval_stage F B s2).

Definition StageLt (Gs : fstctx) (Sg : lstctx) (is_b : D) (m : nat)
                   (s1 s2 : Coord) : Prop :=
  StageWf Gs is_b m s1 /\ StageWf Gs is_b m s2 /\
  forall F B, ValidStageVal Gs Sg is_b m F B ->
    ord_lt (eval_stage F B s1) (eval_stage F B s2).

(** 2-Rule Strong Cumulative Subtyping [Cumul] *)
Inductive Cumul (Gs : fstctx) (Sg : lstctx) (is_b : D) (m : nat) : tm -> tm -> Prop :=
| cum_conv A B :
    Conv A B ->
    Cumul Gs Sg is_b m A B
| cum_u A B s1 s2 :
    Conv A (tm_univ s1) ->
    StageLe Gs Sg is_b m s1 s2 ->
    Conv (tm_univ s2) B ->
    Cumul Gs Sg is_b m A B.

(** ** 7. 4-Layer Context Projection and Pure Fibrant Typing [HasType] / [DefEq] *)

Record SealEnv := mkSealEnv {
  se_Gs : fstctx; se_is : D;
  se_Sg : lstctx; se_m  : nat;
  se_Gt : ftmctx; se_it : D;
  se_Dl : ltmctx; se_n  : nat
}.

Definition project_env (k1 k2 k3 k4 : nat)
  (Gs : fstctx) (Sg : lstctx) (Gt : ftmctx) (Dl : ltmctx)
  (is_b : D) (m : nat) (it_b : D) (n : nat) : SealEnv :=
  mkSealEnv
    (if Nat.eqb k1 1 then Gs else [])   (if Nat.eqb k1 1 then is_b else d0)
    (if Nat.eqb k2 1 then Sg else [])   (if Nat.eqb k2 1 then m else 0)
    (if Nat.eqb k3 1 then Gt else [])   (if Nat.eqb k3 1 then it_b else d0)
    (if Nat.eqb k4 1 then Dl else [])   (if Nat.eqb k4 1 then n else 0).

Definition parse_stage_tm (u : tm) (c : Coord) : Prop :=
  u = Node [] c /\ co_sort c = 0.

Fixpoint parse_stage_list (us : list tm) (cs : list Coord) : Prop :=
  match us, cs with
  | [], [] => True
  | u :: us', c :: cs' => parse_stage_tm u c /\ parse_stage_list us' cs'
  | _, _ => False
  end.

Inductive WfCtx : fstctx -> lstctx -> ftmctx -> ltmctx -> D -> nat -> D -> nat -> Prop :=
| ctx_base Gs is_b it_b :
    WfStageCtx Gs [] is_b 0 ->
    WfCtx Gs [] [] [] is_b 0 it_b 0
| ctx_pad_stg Gs Gt is_b it_b r :
    WfCtx Gs [] Gt [] is_b 0 it_b 0 ->
    WfCtx Gs [] Gt [] (d_shift is_b (Z.of_nat r)) 0 it_b 0
| ctx_fstg Gs Gt is_b it_b d :
    WfCtx Gs [] Gt [] is_b 0 it_b 0 ->
    Inhabited Gs [] is_b 0 d ->
    WfCtx ((is_b, d) :: Gs) [] Gt [] (d_shift is_b 1) 0 it_b 0
| ctx_pad_tm Gs Gt is_b it_b r :
    WfCtx Gs [] Gt [] is_b 0 it_b 0 ->
    WfCtx Gs [] Gt [] is_b 0 (d_shift it_b (Z.of_nat r)) 0
| ctx_ftm Gs Gt is_b it_b A s :
    WfCtx Gs [] Gt [] is_b 0 it_b 0 ->
    HasType Gs [] Gt [] is_b 0 it_b 0 A (tm_univ s) ->
    WfCtx Gs [] ((it_b, A) :: Gt) [] is_b 0 (d_shift it_b 1) 0
| ctx_lstg Gs Sg Gt Dl is_b m it_b n d :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    Inhabited Gs Sg is_b m d ->
    WfCtx Gs (d :: Sg) Gt (map (lift 2 1 0) Dl) is_b (S m) it_b n
| ctx_ltm Gs Sg Gt Dl is_b m it_b n A s :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    HasType Gs Sg Gt Dl is_b m it_b n A (tm_univ s) ->
    WfCtx Gs Sg Gt (A :: Dl) is_b m it_b (S n)

with HasType : fstctx -> lstctx -> ftmctx -> ltmctx ->
               D -> nat -> D -> nat -> tm -> tm -> Prop :=
| h_btm Gs Sg Gt Dl is_b m it_b n y T :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    lookup_ltm Dl y = Some T ->
    HasType Gs Sg Gt Dl is_b m it_b n (tm_btm y) T
| h_ftm Gs Sg Gt Dl is_b m it_b n x T :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    d_lt x it_b ->
    lookup_ftm Gt x = Some T ->
    HasType Gs Sg Gt Dl is_b m it_b n (tm_ftm x) T
| h_univ Gs Sg Gt Dl is_b m it_b n s1 s2 :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    StageLt Gs Sg is_b m s1 s2 ->
    HasType Gs Sg Gt Dl is_b m it_b n (tm_univ s1) (tm_univ s2)
| h_decl_lam Gs Sg Gt Dl is_b m it_b n A B M sa sb :
    HasType Gs Sg Gt Dl is_b m it_b n A (tm_univ sa) ->
    HasType Gs Sg Gt (A :: Dl) is_b m it_b (S n) B (tm_univ sb) ->
    HasType Gs Sg Gt (A :: Dl) is_b m it_b (S n) M B ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_decl 1 A) M)
            (prepend_cell (cell_decl 2 A) B)
| h_decl_pi Gs Sg Gt Dl is_b m it_b n A B s :
    HasType Gs Sg Gt Dl is_b m it_b n A (tm_univ s) ->
    HasType Gs Sg Gt (A :: Dl) is_b m it_b (S n) B (tm_univ s) ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_decl 2 A) B)
            (tm_univ s)
| h_stg_lam Gs Sg Gt Dl is_b m it_b n lim u_tm low_tms U L B M sb :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    parse_stage_tm u_tm U ->
    parse_stage_list low_tms L ->
    Inhabited Gs Sg is_b m (mkStageDecl lim U L) ->
    HasType Gs (mkStageDecl lim U L :: Sg) Gt (map (lift 2 1 0) Dl)
            is_b (S m) it_b n B (tm_univ sb) ->
    HasType Gs (mkStageDecl lim U L :: Sg) Gt (map (lift 2 1 0) Dl)
            is_b (S m) it_b n M B ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_stage 1 lim u_tm low_tms) M)
            (prepend_cell (cell_stage 2 lim u_tm low_tms) B)
| h_stg_pi Gs Sg Gt Dl is_b m it_b n lim u_tm low_tms U L B s :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    parse_stage_tm u_tm U ->
    parse_stage_list low_tms L ->
    Inhabited Gs Sg is_b m (mkStageDecl lim U L) ->
    StageLe Gs Sg is_b m U s ->
    HasType Gs (mkStageDecl lim U L :: Sg) Gt (map (lift 2 1 0) Dl)
            is_b (S m) it_b n B (tm_univ (lift_coord_stg 1 0 s)) ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_stage 2 lim u_tm low_tms) B)
            (tm_univ s)
| h_earg Gs Sg Gt Dl is_b m it_b n M P A B :
    HasType Gs Sg Gt Dl is_b m it_b n M (prepend_cell (cell_decl 2 A) B) ->
    HasType Gs Sg Gt Dl is_b m it_b n P A ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_earg P) M)
            (sub 4 P 0 B)
| h_estage Gs Sg Gt Dl is_b m it_b n M s_tm s lim u_tm low_tms U L B :
    HasType Gs Sg Gt Dl is_b m it_b n M
            (prepend_cell (cell_stage 2 lim u_tm low_tms) B) ->
    parse_stage_tm s_tm s ->
    parse_stage_tm u_tm U ->
    parse_stage_list low_tms L ->
    StageWf Gs is_b m s ->
    (forall F Bv, ValidStageVal Gs Sg is_b m F Bv ->
       sat_decl F Bv (eval_stage F Bv s) (mkStageDecl lim U L)) ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_estage s_tm) M)
            (sub 2 s_tm 0 B)
| h_seal Gs Sg Gt Dl is_b m it_b n k1 k2 k3 k4 E T s :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    H_cell (cell_seal k1 k2 k3 k4) = 0 ->
    let env := project_env k1 k2 k3 k4 Gs Sg Gt Dl is_b m it_b n in
    HasType (se_Gs env) (se_Sg env) (se_Gt env) (se_Dl env)
            (se_is env) (se_m env) (se_it env) (se_n env) T (tm_univ s) ->
    HasType (se_Gs env) (se_Sg env) (se_Gt env) (se_Dl env)
            (se_is env) (se_m env) (se_it env) (se_n env) E T ->
    HasType Gs Sg Gt Dl is_b m it_b n
            (prepend_cell (cell_seal k1 k2 k3 k4) E) T
| ty_cumul Gs Sg Gt Dl is_b m it_b n M A B s :
    HasType Gs Sg Gt Dl is_b m it_b n M A ->
    Cumul Gs Sg is_b m A B ->
    HasType Gs Sg Gt Dl is_b m it_b n B (tm_univ s) ->
    HasType Gs Sg Gt Dl is_b m it_b n M B.

(** Definitional Equality [DefEq] with both orthogonal zero-shift boundary (eta) rules *)
Inductive DefEq : fstctx -> lstctx -> ftmctx -> ltmctx ->
                  D -> nat -> D -> nat -> tm -> tm -> tm -> Prop :=
| eq_refl Gs Sg Gt Dl is_b m it_b n M T :
    HasType Gs Sg Gt Dl is_b m it_b n M T ->
    DefEq Gs Sg Gt Dl is_b m it_b n M M T
| eq_sym Gs Sg Gt Dl is_b m it_b n M N T :
    DefEq Gs Sg Gt Dl is_b m it_b n M N T ->
    DefEq Gs Sg Gt Dl is_b m it_b n N M T
| eq_trans Gs Sg Gt Dl is_b m it_b n M N P T :
    DefEq Gs Sg Gt Dl is_b m it_b n M N T ->
    DefEq Gs Sg Gt Dl is_b m it_b n N P T ->
    DefEq Gs Sg Gt Dl is_b m it_b n M P T
| eq_pstep Gs Sg Gt Dl is_b m it_b n M N T :
    HasType Gs Sg Gt Dl is_b m it_b n M T ->
    pstep M N ->
    DefEq Gs Sg Gt Dl is_b m it_b n M N T
| eq_cumul Gs Sg Gt Dl is_b m it_b n M N A B s :
    DefEq Gs Sg Gt Dl is_b m it_b n M N A ->
    Cumul Gs Sg is_b m A B ->
    HasType Gs Sg Gt Dl is_b m it_b n B (tm_univ s) ->
    DefEq Gs Sg Gt Dl is_b m it_b n M N B
| eq_eta_tm Gs Sg Gt Dl is_b m it_b n M A B :
    HasType Gs Sg Gt Dl is_b m it_b n M (prepend_cell (cell_decl 2 A) B) ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_decl 1 A)
            (prepend_cell (cell_earg (tm_btm 0)) (lift 4 1 0 M)))
          M
          (prepend_cell (cell_decl 2 A) B)
| eq_eta_stg Gs Sg Gt Dl is_b m it_b n M lim u_tm low_tms B :
    HasType Gs Sg Gt Dl is_b m it_b n M
            (prepend_cell (cell_stage 2 lim u_tm low_tms) B) ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_stage 1 lim u_tm low_tms)
            (prepend_cell (cell_estage (tm_stage (c_bstg 0 0))) (lift 2 1 0 M)))
          M
          (prepend_cell (cell_stage 2 lim u_tm low_tms) B)
| eq_decl_lam Gs Sg Gt Dl is_b m it_b n A A' B M M' sa sb :
    DefEq Gs Sg Gt Dl is_b m it_b n A A' (tm_univ sa) ->
    HasType Gs Sg Gt (A :: Dl) is_b m it_b (S n) B (tm_univ sb) ->
    DefEq Gs Sg Gt (A :: Dl) is_b m it_b (S n) M M' B ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_decl 1 A) M)
          (prepend_cell (cell_decl 1 A') M')
          (prepend_cell (cell_decl 2 A) B)
| eq_decl_pi Gs Sg Gt Dl is_b m it_b n A A' B B' s :
    DefEq Gs Sg Gt Dl is_b m it_b n A A' (tm_univ s) ->
    DefEq Gs Sg Gt (A :: Dl) is_b m it_b (S n) B B' (tm_univ s) ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_decl 2 A) B)
          (prepend_cell (cell_decl 2 A') B')
          (tm_univ s)
| eq_stg_lam Gs Sg Gt Dl is_b m it_b n lim u_tm low_tms U L B M M' sb :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    parse_stage_tm u_tm U ->
    parse_stage_list low_tms L ->
    Inhabited Gs Sg is_b m (mkStageDecl lim U L) ->
    HasType Gs (mkStageDecl lim U L :: Sg) Gt (map (lift 2 1 0) Dl)
            is_b (S m) it_b n B (tm_univ sb) ->
    DefEq Gs (mkStageDecl lim U L :: Sg) Gt (map (lift 2 1 0) Dl)
          is_b (S m) it_b n M M' B ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_stage 1 lim u_tm low_tms) M)
          (prepend_cell (cell_stage 1 lim u_tm low_tms) M')
          (prepend_cell (cell_stage 2 lim u_tm low_tms) B)
| eq_stg_pi Gs Sg Gt Dl is_b m it_b n lim u_tm low_tms U L B B' s :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    parse_stage_tm u_tm U ->
    parse_stage_list low_tms L ->
    Inhabited Gs Sg is_b m (mkStageDecl lim U L) ->
    StageLe Gs Sg is_b m U s ->
    DefEq Gs (mkStageDecl lim U L :: Sg) Gt (map (lift 2 1 0) Dl)
          is_b (S m) it_b n B B' (tm_univ (lift_coord_stg 1 0 s)) ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_stage 2 lim u_tm low_tms) B)
          (prepend_cell (cell_stage 2 lim u_tm low_tms) B')
          (tm_univ s)
| eq_earg Gs Sg Gt Dl is_b m it_b n M M' P P' A B :
    DefEq Gs Sg Gt Dl is_b m it_b n M M' (prepend_cell (cell_decl 2 A) B) ->
    DefEq Gs Sg Gt Dl is_b m it_b n P P' A ->
    HasType Gs Sg Gt Dl is_b m it_b n (prepend_cell (cell_earg P') M') (sub 4 P 0 B) ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_earg P) M)
          (prepend_cell (cell_earg P') M')
          (sub 4 P 0 B)
| eq_estage Gs Sg Gt Dl is_b m it_b n M M' s_tm s lim u_tm low_tms U L B :
    DefEq Gs Sg Gt Dl is_b m it_b n M M'
          (prepend_cell (cell_stage 2 lim u_tm low_tms) B) ->
    parse_stage_tm s_tm s ->
    parse_stage_tm u_tm U ->
    parse_stage_list low_tms L ->
    StageWf Gs is_b m s ->
    (forall F Bv, ValidStageVal Gs Sg is_b m F Bv ->
       sat_decl F Bv (eval_stage F Bv s) (mkStageDecl lim U L)) ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_estage s_tm) M)
          (prepend_cell (cell_estage s_tm) M')
          (sub 2 s_tm 0 B)
| eq_seal Gs Sg Gt Dl is_b m it_b n k1 k2 k3 k4 E E' T s :
    WfCtx Gs Sg Gt Dl is_b m it_b n ->
    H_cell (cell_seal k1 k2 k3 k4) = 0 ->
    let env := project_env k1 k2 k3 k4 Gs Sg Gt Dl is_b m it_b n in
    HasType (se_Gs env) (se_Sg env) (se_Gt env) (se_Dl env)
            (se_is env) (se_m env) (se_it env) (se_n env) T (tm_univ s) ->
    DefEq (se_Gs env) (se_Sg env) (se_Gt env) (se_Dl env)
          (se_is env) (se_m env) (se_it env) (se_n env) E E' T ->
    DefEq Gs Sg Gt Dl is_b m it_b n
          (prepend_cell (cell_seal k1 k2 k3 k4) E)
          (prepend_cell (cell_seal k1 k2 k3 k4) E') T.

(** ** 8. Canonical Examples: Bounded Polymorphic Identity & Template Sealing *)

Definition Id_poly_ty (u : Coord) : tm :=
  Node [ cell_stage 2 0 (tm_stage u) [];
         cell_decl  2 (tm_univ (c_bstg 0 0));
         cell_decl  2 (tm_btm 0) ]
       (c_btm 1).

Definition I_poly_bounded (u : Coord) : tm :=
  Node [ cell_stage 1 0 (tm_stage u) [];
         cell_decl  1 (tm_univ (c_bstg 0 0));
         cell_decl  1 (tm_btm 0) ]
       (c_btm 0).

(** Polymorphic Template Seal (1, 1, 0, 0): skips all term substitutions O(1)
    while soundly admitting both local and free stage instantiations! *)
Definition I_poly_template_sealed (u : Coord) : tm :=
  Node [ cell_stage 1 0 (tm_stage u) [];
         cell_seal  1 1 0 0;
         cell_decl  1 (tm_univ (c_bstg 0 0));
         cell_decl  1 (tm_btm 0) ]
       (c_btm 0).

(** Transfinite self-application at omega < omega * 2 *)
Definition I_poly_omega_self_app_tm : tm :=
  let w1 := c_ord 1 0 in
  let w2 := c_ord 2 0 in
  prepend_cell (cell_earg   (I_poly_bounded w1))
    (prepend_cell (cell_earg   (Id_poly_ty w1))
      (prepend_cell (cell_estage (tm_stage w1))
        (I_poly_bounded w2))).
