(** * Native scope and context actions on the algebraic tape.
    The verified arithmetic judgment kernel is reused via the exact
    representation isomorphism, not by comparing packed numerical headers. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Confluence AlgebraicScope AlgebraicSyntax AlgebraicEquivalence.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition Depth := ScopeAxis -> nat.
Definition depth4 (l1 m l3 n : nat) : Depth :=
  fun a => match a with
           | Free Stage => l1 | Local Stage => m
           | Free Term => l3 | Local Term => n
           end.
Definition sort_num (a : Axis) : nat := match a with Stage => 1 | Term => 0 end.
Definition axis_num (a : Axis) : nat := match a with Stage => 2 | Term => 4 end.
Definition ref_scoped (a : Axis) (x : Depth) (v : Ref) : bool :=
  match v with
  | FVar _ => Nat.leb 1 (x (Free a))
  | BVar i => Nat.ltb i (x (Local a))
  end.
Definition stage_scoped (x : Depth) (s : StageExpr) : bool :=
  match base s with Ordinal _ => true | StageVar v => ref_scoped Stage x v end.
Definition coord_scoped (a : Axis) (x : Depth) (h : Coord) : bool :=
  match a,h with
  | Stage, StageCoord Atom s | Term, StageCoord Universe s => stage_scoped x s
  | Term, TermCoord v => ref_scoped Term x v
  | _, _ => false
  end.

Fixpoint scoped (a : Axis) (x : Depth) (t : tm) : bool :=
  let fix go_args (sort : Axis) (d : Depth) (xs : list tm) : bool :=
    match xs with [] => true | u :: us => scoped sort d u && go_args sort d us end in
  let fix go_cells (d : Depth) (cs : list (Cell tm)) (hd : Coord) : bool :=
    match cs, a with
    | [], _ => coord_scoped a d hd
    | _ :: _, Stage => false
    | c :: rest, Term =>
        arity_ok (shape c) (length (args c)) &&
        go_args (argument_sort (shape c)) d (args c) &&
        go_cells (run_action (shape_action (shape c)) d) rest hd
    end in
  match t with Node cs hd => go_cells x cs hd end.
Definition raw_wf (t : tm) : Prop :=
  exists m n, scoped Term (depth4 1 m 1 n) t = true.

Lemma scoped_prepend x c m :
  scoped Term x (c |>> m) =
  (arity_ok (shape c) (length (args c)) &&
   forallb (scoped (argument_sort (shape c)) x) (args c) &&
   scoped Term (run_action (shape_action (shape c)) x) m).
Proof. destruct m; simpl; f_equal; f_equal; induction (args c); simpl; congruence. Qed.

Lemma scope_axis_transition sh x :
  (run_action (shape_action sh) x (Free Stage) =
      bit (keep (shape_action sh) (Free Stage)) * x (Free Stage)) /\
  (run_action (shape_action sh) x (Local Stage) =
      bit (keep (shape_action sh) (Local Stage)) * x (Local Stage) +
      Z.to_nat (charge sh Stage)) /\
  (run_action (shape_action sh) x (Free Term) =
      bit (keep (shape_action sh) (Free Term)) * x (Free Term)) /\
  (run_action (shape_action sh) x (Local Term) =
      bit (keep (shape_action sh) (Local Term)) * x (Local Term) +
      Z.to_nat (charge sh Term)).
Proof.
  destruct sh as [m|b r|a]; [destruct m as [[s t]|]; try destruct s,t |
    destruct b; destruct r | destruct a]; unfold run_action, shape_action, charge; simpl; repeat split; lia.
Qed.

Lemma arg_sort_num sh :
  sort_num (argument_sort sh) = Z.to_nat (charge sh Stage * charge sh Stage).
Proof. destruct sh as [m|b r|a]; [|destruct b|destruct a]; reflexivity. Qed.

Lemma scope_coord_compat a x h :
  coord_scoped a x h = true <->
  O.H_scoped (sort_num a) (x (Free Stage)) (x (Local Stage))
    (x (Free Term)) (x (Local Term)) (O.Node [] (erase_coord h)) = 0.
Proof.
  pose proof (erased_coord_valid h) as Hv.
  destruct a, h as [[] [[n|[[z]|i]] off]|[[z]|i]];
    unfold coord_scoped, stage_scoped, ref_scoped, sort_num, erase_coord, stage_atom,
      O.c_ord, O.c_fstg, O.c_bstg, O.c_univ, O.c_ftm, O.c_btm in *;
    cbn [O.H_scoped length O.co_sort O.co_axis O.co_index O.co_offset] in *;
    rewrite Hv; unfold O.H_bound, O.eq_nat_ind; simpl; try rewrite Nat2Z.id;
    try rewrite Nat.leb_le; try rewrite Nat.ltb_lt; try (intuition lia); destruct (x (Free Stage)), (x (Free Term)); simpl; intuition lia.
Qed.

Theorem scoped_equiv t : forall a x,
  scoped a x t = true <->
  O.H_scoped (sort_num a) (x (Free Stage)) (x (Local Stage))
    (x (Free Term)) (x (Local Term)) (erase t) = 0.
Proof.
  induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind; intros a x.
  - exact (scope_coord_compat a x hd).
  - destruct a.
    + rewrite erase_prepend.
      split.
      * destruct m; discriminate.
      * intros H.
        destruct (H_scoped_stage_inv _ _ _ _ _ _ eq_refl H) as [h [E _]].
        destruct (erase m); discriminate.
    + rewrite scoped_prepend, erase_prepend.
      cbn [sort_num].
      rewrite H_scoped_prepend.
      pose proof (scope_axis_transition (shape c) x) as [E1 [E2 [E3 E4]]].
      rewrite andb_true_iff, andb_true_iff.
      rewrite (IHm Term (run_action (shape_action (shape c)) x)).
      cbn [sort_num] in *; rewrite E1, E2, E3, E4.
      assert (Eh : O.H_cell (erase_header (shape c) (map erase (args c))) = 0 <->
                    arity_ok (shape c) (length (args c)) = true).
      { rewrite header_arity_equiv, length_map; reflexivity. }
      pose proof (H_scoped_list_iff
        (sort_num (argument_sort (shape c))) (x (Free Stage)) (x (Local Stage))
        (x (Free Term)) (x (Local Term)) (map erase (args c))) as El.
      assert (Ea : forallb (scoped (argument_sort (shape c)) x) (args c) = true <->
        H_scoped_list (sort_num (argument_sort (shape c))) (x (Free Stage)) (x (Local Stage))
          (x (Free Term)) (x (Local Term)) (map erase (args c)) = 0).
      { rewrite El, forallb_forall, Forall_forall. rewrite Forall_forall in IHargs.
        split; intros H u Hu.
        - apply in_map_iff in Hu as [v [<- Hv]]; apply (IHargs v Hv); auto.
        - apply (IHargs u Hu); apply H, in_map; auto. }
      cbn [erase_header O.c_k1 O.c_k2 O.c_k3 O.c_k4 O.c_ds O.c_dt O.c_args].
      rewrite <- arg_sort_num.
      rewrite <- Eh, Ea.
      lia.
Qed.

Theorem raw_wf_equiv t : raw_wf t <-> O.wf_raw (erase t).
Proof.
  unfold raw_wf, O.wf_raw; split; intros [m [n H]]; exists m,n;
    [apply (scoped_equiv t Term (depth4 1 m 1 n)) in H |
     apply (scoped_equiv t Term (depth4 1 m 1 n))]; exact H.
Qed.

(** Lifting is a native fold over the same projection and increment action. *)
Definition lift_ref (amount cutoff : nat) (v : Ref) : Ref :=
  match v with
  | FVar _ => v
  | BVar i => BVar (if Nat.leb cutoff i then i + amount else i)
  end.
Definition lift_stage (amount cutoff : nat) (s : StageExpr) : StageExpr :=
  mkStage (match base s with
    | StageVar v => StageVar (lift_ref amount cutoff v)
    | Ordinal n => Ordinal n
    end) (offset s).
Definition lift_coord (a : Axis) (amount cutoff : nat) (hd : Coord) : Coord :=
  match a,hd with
  | Stage, StageCoord u s => StageCoord u (lift_stage amount cutoff s)
  | Term, TermCoord v => TermCoord (lift_ref amount cutoff v)
  | _, _ => hd
  end.
Fixpoint lift (a : Axis) (amount cutoff : nat) (t : tm) : tm :=
  let fix go_args (k : nat) (xs : list tm) : list tm :=
    match xs with [] => [] | u :: us => lift a amount k u :: go_args k us end in
  let fix go_cells (k : nat) (cs : list (Cell tm)) (hd : Coord) : tm :=
    match cs with
    | [] => Node [] (lift_coord a amount k hd)
    | c :: rest =>
        let c' := Algebraic.with_args (go_args k (args c)) c in
        if keep (shape_action (shape c)) (Local a) then
          c' |>> go_cells (k + increment (shape_action (shape c)) (Local a)) rest hd
        else Node (c' :: rest) hd
    end in
  match t with Node cs hd => go_cells cutoff cs hd end.
Lemma lift_prepend_native a amount cutoff c m :
  lift a amount cutoff (c |>> m) =
  (Algebraic.with_args (map (lift a amount cutoff) (args c)) c |>>
    if keep (shape_action (shape c)) (Local a)
    then lift a amount (cutoff + increment (shape_action (shape c)) (Local a)) m
    else m).
Proof.
  destruct m; cbn [Algebraic.prepend lift].
  assert (E : (fix go_args (k : nat) (xs : list tm) : list tm :=
    match xs with [] => [] | u :: us => lift a amount k u :: go_args k us end)
    cutoff (args c) = map (lift a amount cutoff) (args c)).
  { induction (args c); simpl; congruence. }
  rewrite E; destruct (keep (shape_action (shape c)) (Local a)); reflexivity.
Qed.

Lemma lift_leaf_compat a amount cutoff h :
  erase (Node [] (lift_coord a amount cutoff h)) =
  O.lift (axis_num a) amount cutoff (erase (Node [] h)).
Proof.
  destruct a, h as [[] [[n|[[z]|i]] off]|[[z]|i]];
    unfold lift_coord, lift_stage, lift_ref, axis_num, erase_coord, stage_atom,
      O.c_ord, O.c_fstg, O.c_bstg, O.c_univ, O.c_ftm, O.c_btm;
    cbn [erase base offset O.lift O.co_axis O.co_index O.co_sort O.co_offset Nat.eqb];
    try reflexivity.
  all: assert (EZ : Z.leb (Z.of_nat cutoff) (Z.of_nat i) = Nat.leb cutoff i)
    by (destruct (Nat.leb cutoff i) eqn:EN; [apply Nat.leb_le in EN; apply Z.leb_le; lia |
       apply Nat.leb_gt in EN; apply Z.leb_gt; lia]).
  all: unfold erase_coord, stage_atom, O.c_bstg, O.c_btm, O.c_univ; simpl; rewrite EZ; destruct (Nat.leb cutoff i); simpl; try rewrite Nat2Z.inj_add; reflexivity.
Qed.

Lemma header_mask a {T} sh (xs : list T) :
  O.cell_mask (axis_num a) (erase_header sh xs) =
    bit (keep (shape_action sh) (Local a)).
Proof. destruct a; [rewrite cell_mask_2|rewrite cell_mask_4]; reflexivity. Qed.
Lemma header_delta a {T} sh (xs : list T) :
  O.cell_delta (axis_num a) (erase_header sh xs) =
    increment (shape_action sh) (Local a).
Proof.
  destruct a, sh as [m|b r|a]; try destruct a; try destruct b;
    try destruct m as [[s t]|]; reflexivity.
Qed.

Theorem lift_erase t : forall a amount cutoff,
  erase (lift a amount cutoff t) = O.lift (axis_num a) amount cutoff (erase t).
Proof.
  induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind; intros a amount cutoff.
  - exact (lift_leaf_compat a amount cutoff hd).
  - rewrite lift_prepend_native, !erase_prepend, lift_prepend.
    cbn [Algebraic.with_args args shape].
    assert (E : map erase (map (lift a amount cutoff) (args c)) =
                map (O.lift (axis_num a) amount cutoff) (map erase (args c))).
    { rewrite !map_map; apply map_ext_in; intros u Hu.
      rewrite Forall_forall in IHargs; apply (IHargs u Hu). }
    rewrite E, header_mask, header_delta.
    destruct (keep (shape_action (shape c)) (Local a)); simpl;
      [rewrite IHm|]; reflexivity.
Qed.

(** Six independent fields, grouped into two equally structured layers. *)
Record Layer (A : Type) := mkLayer {
  free_decls : list (O.D * A);
  next_free : O.D;
  local_decls : list A
}.
Arguments mkLayer {A}.
Arguments free_decls {A}.
Arguments next_free {A}.
Arguments local_decls {A}.
Record StageDecl := mkDecl {
  limiting : bool;
  upper : StageExpr;
  lowers : list StageExpr
}.
Record Context := mkContext {
  stages : Layer StageDecl;
  terms : Layer tm
}.
Definition depth_stage (C : Context) := length (local_decls (stages C)).
Definition depth_term (C : Context) := length (local_decls (terms C)).
Definition erase_decl d : O.StageDecl :=
  O.mkStageDecl (bit (limiting d)) (stage_atom (upper d)) (map stage_atom (lowers d)).
Definition erase_free {T U} (f : T -> U) (xs : list (O.D * T)) : list (O.D * U) :=
  map (fun p => (fst p, f (snd p))) xs.
Definition erase_ctx C : O.Ctx :=
  O.mkCtx (erase_free erase_decl (free_decls (stages C))) (next_free (stages C))
    (map erase_decl (local_decls (stages C))) (depth_stage C)
    (erase_free erase (free_decls (terms C))) (next_free (terms C))
    (map erase (local_decls (terms C))) (depth_term C).

Definition emp_ctx (s t : O.D) : Context :=
  mkContext (mkLayer [] s []) (mkLayer [] t []).
Definition pad_layer {A} k (l : Layer A) : Layer A :=
  mkLayer (free_decls l) (O.d_shift (next_free l) (Z.of_nat k)) (local_decls l).
Definition pad_ctx rs rt C := mkContext (pad_layer rs (stages C)) (pad_layer rt (terms C)).
Theorem erase_pad rs rt C : erase_ctx (pad_ctx rs rt C) = O.pad_ctx rs rt (erase_ctx C).
Proof. reflexivity. Qed.
Theorem erase_emp s t : erase_ctx (emp_ctx s t) = O.emp_ctx s t.
Proof. reflexivity. Qed.

Definition project_layer {A} (kf kl : bool) (l : Layer A) : Layer A :=
  mkLayer (if kf then free_decls l else [])
          (if kf then next_free l else O.d0)
          (if kl then local_decls l else []).
Definition project_ctx (sh : Shape) C : Context :=
  match sh with
  | Seal m => mkContext
      (project_layer (seal_mask m (Free Stage)) (seal_mask m (Local Stage)) (stages C))
      (project_layer (seal_mask m (Free Term)) (seal_mask m (Local Term)) (terms C))
  | _ => C
  end.
Theorem project_ctx_erase sh (xs : list O.tm) C :
  erase_ctx (project_ctx sh C) = O.project_ctx (erase_header sh xs) (erase_ctx C).
Proof.
  destruct sh as [m|b r|a]; [destruct m as [[s t]|]; try destruct s,t |
    destruct b; destruct r | destruct a]; reflexivity.
Qed.

(** Scope-independent typing predicates are the exact transport of the
    verified reference rules. This keeps their proof corpus as a reusable
    implementation rather than introducing a second unverified type system. *)
Definition WfCtx C := O.WfCtx (erase_ctx C).
Definition HasType C M T := O.HasType (erase_ctx C) (erase M) (erase T).
Definition DefEq C M N T := O.DefEq (erase_ctx C) (erase M) (erase N) (erase T).
Definition Conv M N := O.Conv (erase M) (erase N).
Definition Cumul C A B := O.Cumul (erase_ctx C) (erase A) (erase B).

(** Checked reference operators: invalid raw results are reported as None.
    In particular arbitrary free substitutions across seals are not asserted
    to preserve scoped terms. The native lift above avoids this conversion. *)
Definition unlift a cutoff t : option tm :=
  match O.unlift (axis_num a) cutoff (erase t) with
  | Some u => import_checked u | None => None end.
Definition sub_at a p d2 d4 t : option tm :=
  import_checked (O.sub_at (axis_num a) (erase p) d2 d4 (erase t)).
Definition sub a p cutoff t : option tm :=
  sub_at a p (if axis_eqb a Stage then cutoff else 0)
             (if axis_eqb a Term then cutoff else 0) t.
Definition subst_free a rho t : option tm :=
  import_checked (O.subst_free (match a with Stage => 1 | Term => 3 end)
    (fun x => erase (rho x)) (erase t)).
Definition develop t : option tm := import_checked (O.compl (erase t)).
Definition op_step t : option tm := import_checked (O.op_step (erase t)).
Theorem sub_at_erase a p d2 d4 t u :
  sub_at a p d2 d4 t = Some u <->
  structuralb u = true /\ erase u = O.sub_at (axis_num a) (erase p) d2 d4 (erase t).
Proof. apply checked_import_exact. Qed.
Theorem unlift_erase a cutoff t u :
  unlift a cutoff t = Some u <->
  structuralb u = true /\ O.unlift (axis_num a) cutoff (erase t) = Some (erase u).
Proof.
  unfold unlift; destruct (O.unlift (axis_num a) cutoff (erase t)) as [v|] eqn:E.
  - rewrite checked_import_exact; split; intros [Hw H]; split; auto;
      inversion H; auto.
  - split; [discriminate|intros [_ H]; discriminate].
Qed.

Lemma sub_erase a p cutoff t u :
  sub a p cutoff t = Some u <->
  structuralb u = true /\ erase u = O.sub (axis_num a) (erase p) cutoff (erase t).
Proof.
  unfold sub; rewrite sub_at_erase. destruct a; cbn [axis_eqb axis_num];
    [rewrite sub_2_eq | rewrite sub_4_eq]; reflexivity.
Qed.

(** Native dipole detection: seals are skipped; only a Lambda of the
    matching axis is a positive redex. No numeric role/mask comparison. *)
Fixpoint peel_cells (a : Axis) (cs : list (Cell tm)) (hd : Coord) : option tm :=
  match cs with
  | [] => None
  | c :: rest => match shape c with
    | Seal _ => peel_cells a rest hd
    | Positive b Lambda =>
        if axis_eqb a (binder_axis b) then Some (Node rest hd) else None
    | _ => None
    end
  end.
Definition peel (a : Axis) (t : tm) : option tm :=
  match t with Node cs hd => peel_cells a cs hd end.
Lemma peel_prepend a c t :
  peel a (c |>> t) =
  match shape c with
  | Seal _ => peel a t
  | Positive b Lambda => if axis_eqb a (binder_axis b) then Some t else None
  | _ => None
  end.
Proof. destruct t; reflexivity. Qed.
Theorem peel_erase a t :
  O.peel_pos (axis_num a) (erase t) = option_map erase (peel a t).
Proof.
  induction t as [hd|c m IHargs IHm] using Algebraic.tape_ind.
  - reflexivity.
  - rewrite erase_prepend, peel_prepend.
    unfold O.peel_pos; destruct (erase m) as [cs hd] eqn:E;
      cbn [O.prepend_cell O.peel_pos_cells].
    destruct a, (shape c) as [mode|b r|a]; try destruct mode as [[s t]|];
      try destruct s,t; try destruct b; try destruct limit; try destruct r; try destruct a;
      try reflexivity; simpl; try rewrite E; try reflexivity; exact IHm.
Qed.

(** A single target-header construction is shared by all three results.
    Side branches use the same native scope fold as the outer tape. *)
Definition side_ok (sh : Shape) (xs : list tm) (m : tm) : Prop :=
  raw_wf m /\
  Forall (fun u => exists i j, scoped (argument_sort sh) (depth4 1 i 1 j) u = true) xs /\
  (is_seal sh = true ->
   exists i, scoped Term (run_action (shape_action sh) (depth4 1 i 1 0)) m = true).

Lemma side_ok_equiv sh xs m :
  side_ok sh xs m <-> O.cell_subsort_ok (erase_header sh (map erase xs)) (erase m).
Proof.
  unfold side_ok, O.cell_subsort_ok.
  rewrite raw_wf_equiv.
  cbn [erase_header O.c_ds O.c_args O.c_k1 O.c_k2 O.c_k3].
  rewrite <- arg_sort_num.
  assert (Ea : Forall (fun u => exists i j,
          scoped (argument_sort sh) (depth4 1 i 1 j) u = true) xs <->
     Forall (fun u => exists i j, O.H_scoped (sort_num (argument_sort sh)) 1 i 1 j u = 0)
       (map erase xs)).
  { rewrite !Forall_forall; split; intros H u Hu.
    - apply in_map_iff in Hu as [v [<- Hv]]; destruct (H v Hv) as [i [j E]].
      exists i,j; exact (proj1 (scoped_equiv v (argument_sort sh) (depth4 1 i 1 j)) E).
    - destruct (H (erase u) (in_map erase _ _ Hu)) as [i [j E]].
      exists i,j; exact (proj2 (scoped_equiv u (argument_sort sh) (depth4 1 i 1 j)) E). }
  rewrite Ea.
  assert (Es : (is_seal sh = true ->
       exists i, scoped Term (run_action (shape_action sh) (depth4 1 i 1 0)) m = true) <->
    (O.is_seal_b (erase_header sh (map erase xs)) = true ->
       exists i, O.H_scoped 0 (bit (keep (shape_action sh) (Free Stage)))
          (bit (keep (shape_action sh) (Local Stage)) * i)
          (bit (keep (shape_action sh) (Free Term))) 0 (erase m) = 0)).
  { destruct sh as [s|b r|a].
    - assert (Eseal : O.is_seal_b (erase_header (Seal s) (map erase xs)) = true)
        by (destruct s as [[p q]|]; reflexivity).
      split; intros H _; destruct (H eq_refl) as [i Hi]; exists i.
      + apply scoped_equiv in Hi.
        destruct s as [[p q]|]; try destruct p,q;
          unfold run_action, shape_action, depth4, seal_mask, bit in *;
          simpl in *; try rewrite !Nat.add_0_r in *; exact Hi.
      + apply scoped_equiv.
        destruct s as [[p q]|]; try destruct p,q;
          unfold run_action, shape_action, depth4, seal_mask, bit in *;
          simpl in *; try rewrite !Nat.add_0_r in *; exact Hi.
    - destruct b,r; split; intros H E; discriminate.
    - destruct a; split; intros H E; discriminate. }
  tauto.
Qed.

Definition Result (sh : Shape) (xs ys : list tm) (m m' out : tm) : Prop :=
  out = (mkCell sh ys |>> m') \/
  (is_seal sh = true /\ out = m') \/
  exists a p p' b', sh = Negative a /\ xs = [p] /\ ys = [p'] /\
    peel a m <> None /\ peel a m' = Some b' /\ sub a p' 0 b' = Some out.

Inductive Step : tm -> tm -> Prop :=
| step_leaf hd : Step (Node [] hd) (Node [] hd)
| step_cell sh xs ys m m' out :
    arity_ok sh (length xs) = true ->
    side_ok sh xs m ->
    Forall2 Step xs ys ->
    Step m m' ->
    Result sh xs ys m m' out ->
    Step (mkCell sh xs |>> m) out.

Section StepInd.
  Variable P : tm -> tm -> Prop.
  Hypothesis Hhead : forall hd, P (Node [] hd) (Node [] hd).
  Hypothesis Hcell : forall sh xs ys m m' out,
    arity_ok sh (length xs) = true -> side_ok sh xs m ->
    Forall2 Step xs ys -> Forall2 P xs ys ->
    Step m m' -> P m m' -> Result sh xs ys m m' out ->
    P (mkCell sh xs |>> m) out.
  Fixpoint Step_ind_full t u (H : Step t u) {struct H} : P t u :=
    let fix go_args l r (Hargs : Forall2 Step l r) : Forall2 P l r :=
      match Hargs with
      | @Forall2_nil _ _ _ => @Forall2_nil _ _ P
      | @Forall2_cons _ _ _ x y xs ys Hxy Hxs =>
          @Forall2_cons _ _ P x y xs ys
            (Step_ind_full x y Hxy) (go_args xs ys Hxs)
      end
    in
    match H with
    | step_leaf hd => Hhead hd
    | step_cell sh xs ys m m' out Ha Hs Hxs Hm Hr =>
        Hcell sh xs ys m m' out Ha Hs Hxs (go_args xs ys Hxs) Hm (Step_ind_full m m' Hm) Hr
    end.
End StepInd.

Lemma header_same {T U} sh (xs : list T) (ys : list U) :
  O.same_header (erase_header sh xs) (erase_header sh ys).
Proof. unfold O.same_header; repeat split; reflexivity. Qed.
Lemma header_seal {T} sh (xs : list T) :
  O.is_seal_b (erase_header sh xs) = is_seal sh.
Proof. destruct sh as [m|b r|a]; try destruct b; try destruct r; try destruct a; reflexivity. Qed.
Lemma header_neg {T} a (xs : list T) :
  O.is_neg_b (erase_header (Negative a) xs) = true.
Proof. destruct a; reflexivity. Qed.
Lemma header_neg_axis {T} a (xs : list T) :
  O.neg_axis (erase_header (Negative a) xs) = axis_num a.
Proof. destruct a; reflexivity. Qed.

Lemma Forall2_map_both {A B} (S : B -> B -> Prop) (f : A -> B) (xs ys : list A) :
  Forall2 (fun x y => S (f x) (f y)) xs ys -> Forall2 S (map f xs) (map f ys).
Proof. induction 1; simpl; constructor; auto. Qed.

Theorem step_sound t u : Step t u -> O.pstep (erase t) (erase u).
Proof.
  induction 1 as [h|sh xs ys m m' out Ha Hs Hxy IHxy Hm IHm Hr] using Step_ind_full.
  - apply O.ps_head, erased_coord_valid.
  - rewrite erase_prepend; cbn [shape args].
    apply side_ok_equiv in Hs.
    assert (HC : O.H_cell (erase_header sh (map erase xs)) = 0).
    { apply erased_header_valid; now rewrite length_map. }
    assert (Hargs : Forall2 O.pstep (map erase xs) (map erase ys)).
    { apply Forall2_map_both; exact IHxy. }
    destruct Hr as [-> | [[Hs' ->] | Hr]].
    + rewrite erase_prepend; cbn [shape args]. apply O.ps_cell; auto using header_same.
    + eapply O.ps_seal_out; eauto. now rewrite header_seal.
    + destruct Hr as [a [p [p' [b [Es [Ex [Ey [H1 [H2 H3]]]]]]]]]; subst sh xs ys.
      apply sub_erase in H3 as [_ E].
      rewrite E.
      inversion Hargs as [|? ? ? ? Hp Hrest]; subst.
      rewrite <- (header_neg_axis a (map erase [p])).
      eapply O.ps_beta with (p := erase p) (p' := erase p') (m' := erase m');
        try exact HC; try exact Hs; try reflexivity; try apply header_neg; try exact Hp; try exact IHm.
      * rewrite header_neg_axis, peel_erase. destruct (peel a m); simpl; congruence.
      * rewrite header_neg_axis, peel_erase, H2; reflexivity.
Qed.

Lemma side_args_struct c m : O.cell_subsort_ok c m -> Forall wf_struct (O.c_args c).
Proof.
  intros [_ [Ha _]]. eapply Forall_impl; [|exact Ha].
  intros u [i [j Hu]]; eapply H_scoped_wf_struct; exact Hu.
Qed.
Lemma read_header_full c m : O.H_cell c = 0 -> O.cell_subsort_ok c m ->
  erase_header (read_shape c) (map erase (map read (O.c_args c))) = c.
Proof.
  intros Hc Hs; rewrite map_map.
  rewrite (map_id_forall (fun x => erase (read x))).
  - now apply erase_header_read.
  - eapply Forall_impl; [|apply side_args_struct with m; exact Hs].
    intros u; apply erase_read.
Qed.
Lemma side_ok_read c m : O.H_cell c = 0 -> O.cell_subsort_ok c m ->
    side_ok (read_shape c) (map read (O.c_args c)) (read m).
Proof.
  intros Hc Hs; apply side_ok_equiv. rewrite (read_header_full c m Hc Hs).
  rewrite erase_read; [exact Hs| apply wf_raw_wf_struct; exact (proj1 Hs)].
Qed.
Lemma arity_read {T} (c : O.Cell T) : O.H_cell c = 0 ->
  arity_ok (read_shape c) (length (O.c_args c)) = true.
Proof.
  intro H; apply erased_header_arity; now rewrite erase_header_read.
Qed.
Lemma arity_read_map c : O.H_cell c = 0 ->
  arity_ok (read_shape c) (length (map read (O.c_args c))) = true.
Proof. rewrite length_map; apply arity_read. Qed.
Lemma shape_read_same {T U} (c : O.Cell T) (d : O.Cell U) :
  O.same_header c d -> read_shape c = read_shape d.
Proof.
  intros [Er [K1 [K2 [K3 [K4 [Eds [Edt El]]]]]]].
  unfold read_shape, O.is_seal_b, O.is_neg_b; now rewrite Er,K1,K2,K3,Eds,Edt,El.
Qed.

Lemma read_seal_shape {T} (c : O.Cell T) : O.is_seal_b c = true ->
  is_seal (read_shape c) = true.
Proof. intro E; unfold read_shape; rewrite E; reflexivity. Qed.
Definition read_neg_axis {T} (c : O.Cell T) : Axis :=
  if Z.eqb (O.c_ds c) (-1)%Z then Stage else Term.
Lemma read_negative_shape {T} (c : O.Cell T) :
  O.H_cell c = 0 -> O.is_neg_b c = true -> read_shape c = Negative (read_neg_axis c).
Proof.
  intros H En; pose proof (H_cell_neg_inv c H En) as [Es _].
  unfold read_shape, read_neg_axis; now rewrite Es, En.
Qed.
Lemma read_neg_axis_num {T} (c : O.Cell T) : axis_num (read_neg_axis c) = O.neg_axis c.
Proof. unfold read_neg_axis,O.neg_axis; destruct (Z.eqb (O.c_ds c) (-1)%Z); reflexivity. Qed.

Lemma peel_read a m : wf_struct m ->
  peel a (read m) = option_map read (O.peel_pos (axis_num a) m).
Proof.
  intros H; pose proof (peel_erase a (read m)) as E.
  rewrite erase_read in E by exact H.
  destruct (peel a (read m)), (O.peel_pos (axis_num a) m); simpl in *;
    try discriminate; try reflexivity. injection E as ->; rewrite read_erase; reflexivity.
Qed.

Theorem step_read t u : O.pstep t u -> Step (read t) (read u).
Proof.
  induction 1 as
    [hd Hc
    | c c' m m' Hc Hs Hhdr Hargs IHargs Hm IHm
    | c m m' Hc Es Hs Hm IHm
    | c p p' m m' b' Hc En Hs Eargs Hp IHp Hm IHm H1 H2]
    using pstep_ind_full.
  - apply step_leaf.
  - rewrite !read_prepend, <- (shape_read_same c c' Hhdr).
    eapply step_cell with (ys := map read (O.c_args c')) (m' := read m').
    + apply arity_read_map, Hc.
    + now apply side_ok_read.
    + apply Forall2_map_both; exact IHargs.
    + exact IHm.
    + left; reflexivity.
  - rewrite read_prepend.
    pose proof (H_cell_seal_inv c Hc Es) as [_ [_ [_ [_ [_ Ea]]]]].
    eapply step_cell with (ys := []) (m' := read m').
    + apply arity_read_map, Hc.
    + now apply side_ok_read.
    + rewrite Ea; constructor.
    + exact IHm.
    + right; left; split; [now apply read_seal_shape|reflexivity].
  - rewrite read_prepend.
    pose proof (read_negative_shape c Hc En) as Eshape.
    pose proof (read_neg_axis_num c) as Eaxis.
    destruct (pstep_wf_struct _ _ Hp) as [Hpf Hpf'].
    destruct (pstep_wf_struct _ _ Hm) as [Hmf Hmf'].
    pose proof (peel_pos_wf_struct _ _ _ H2 Hmf') as Hb.
    assert (Hout : wf_struct (O.sub (O.neg_axis c) p' 0 b')).
    { apply (proj2 (pstep_wf_struct _ _ (O.ps_beta c p p' m m' b'
                                Hc En Hs Eargs Hp Hm H1 H2))). }
    eapply step_cell with (ys := [read p']) (m' := read m').
    + apply arity_read_map, Hc.
    + now apply side_ok_read.
    + rewrite Eargs; constructor; [exact IHp|constructor].
    + exact IHm.
    + right; right.
      exists (read_neg_axis c), (read p), (read p'), (read b').
      split; [exact Eshape|].
      split; [now rewrite Eargs|].
      split; [reflexivity|].
      split.
      * rewrite peel_read by exact Hmf; rewrite Eaxis.
        destruct (O.peel_pos (O.neg_axis c) m); simpl; congruence.
      * split.
        -- rewrite peel_read by exact Hmf'; rewrite Eaxis,H2; reflexivity.
        -- apply sub_erase; split.
           ++ apply structural_equiv; now rewrite erase_read by exact Hout.
           ++ rewrite !erase_read by assumption. now rewrite Eaxis.
Qed.

Theorem step_equiv t u : Step t u <-> O.pstep (erase t) (erase u).
Proof.
  split; [apply step_sound|].
  intro H; pose proof (step_read _ _ H) as E.
  now rewrite !read_erase in E.
Qed.

Inductive Steps : tm -> tm -> Prop :=
| steps_refl t : Steps t t
| steps_next t u v : Step t u -> Steps u v -> Steps t v.
Lemma steps_sound t u : Steps t u -> O.msteps (erase t) (erase u).
Proof. induction 1; eauto using O.ms_refl, O.ms_step, step_sound. Qed.
Lemma steps_read t u : O.msteps t u -> Steps (read t) (read u).
Proof. induction 1; eauto using steps_refl, steps_next, step_read. Qed.
Theorem steps_equiv t u : Steps t u <-> O.msteps (erase t) (erase u).
Proof.
  split; [apply steps_sound|].
  intro H; pose proof (steps_read _ _ H) as E; now rewrite !read_erase in E.
Qed.
Theorem algebraic_confluence t u v :
  Steps t u -> Steps t v ->
  structuralb t = true ->
  exists w, Steps u w /\ Steps v w /\ structuralb w = true.
Proof.
  intros Hu Hv Ht; apply steps_equiv in Hu,Hv.
  destruct (msteps_confluence _ _ _ Hu Hv) as [w [Huw Hvw]].
  assert (E : wf_struct w).
  { assert (Hs : forall x y, O.msteps x y -> wf_struct x -> wf_struct y).
    { intros x y H; induction H; auto.
      intro Hw; apply IHmsteps; exact (proj2 (pstep_wf_struct _ _ H)). }
    eapply Hs; [eapply msteps_trans; [exact Hu|exact Huw]|now apply structural_equiv]. }
  exists (read w); split; [|split].
  - apply steps_equiv; now rewrite erase_read by exact E.
  - apply steps_equiv; now rewrite erase_read by exact E.
  - apply structural_equiv; now rewrite erase_read by exact E.
Qed.

Definition AlgebraicConv t u :=
  raw_wf t /\ raw_wf u /\ exists w, raw_wf w /\ Steps t w /\ Steps u w.
Theorem algebraic_conv_equiv t u : AlgebraicConv t u <-> Conv t u.
Proof.
  unfold AlgebraicConv, Conv, O.Conv; rewrite !raw_wf_equiv; split.
  - intros [Ht [Hu [w [Hw [Htw Huw]]]]]; repeat split; auto.
    exists (erase w); split; [now apply raw_wf_equiv | split; now apply steps_equiv].
  - intros [Ht [Hu [w [Hw [Htw Huw]]]]]; repeat split; auto.
    pose proof (wf_raw_wf_struct w Hw) as E.
    exists (read w); split; [apply raw_wf_equiv; now rewrite erase_read by exact E | split; apply steps_equiv; now rewrite erase_read by exact E].
Qed.

(** Domains carry exactly their stage or term payload; projection does not
    parse arbitrary numerical side trees to discover a domain. *)
Inductive Domain := StageDomain (d : StageDecl) | TermDomain (A : tm).
Definition domain_axis (d : Domain) : Axis :=
  match d with StageDomain _ => Stage | TermDomain _ => Term end.
Definition domain_cell (r : Role) (d : Domain) : Cell tm :=
  match d with
  | StageDomain D => cell_stage r (limiting D) (upper D) (lowers D)
  | TermDomain A => cell_term r A
  end.
Definition erase_cell (c : Cell tm) : O.Cell O.tm :=
  erase_header (shape c) (map erase (args c)).
Definition append_local {A} (d : A) (l : Layer A) : Layer A :=
  mkLayer (free_decls l) (next_free l) (d :: local_decls l).
Definition append_free {A} (d : A) (l : Layer A) : Layer A :=
  mkLayer ((next_free l,d) :: free_decls l) (O.d_shift (next_free l) 1%Z) (local_decls l).
Definition map_local {A} (f : A -> A) (l : Layer A) : Layer A :=
  mkLayer (free_decls l) (next_free l) (map f (local_decls l)).
Definition push_local (d : Domain) C :=
  match d with
  | StageDomain D => mkContext (append_local D (stages C)) (map_local (lift Stage 1 0) (terms C))
  | TermDomain A => mkContext (stages C) (append_local A (terms C))
  end.
Definition push_free (d : Domain) C :=
  match d with
  | StageDomain D => mkContext (append_free D (stages C)) (terms C)
  | TermDomain A => mkContext (stages C) (append_free A (terms C))
  end.

Lemma stage_atom_identity s : O.c_to_stage (stage_atom s) = stage_atom s.
Proof. destruct s as [[n|[x|i]] off]; reflexivity. Qed.
Lemma erase_stage s : erase (stage s) = O.tm_stage (stage_atom s).
Proof. unfold stage, O.tm_stage; rewrite stage_atom_identity; reflexivity. Qed.
Lemma erase_univ s : erase (univ s) = O.tm_univ (stage_atom s).
Proof. reflexivity. Qed.
Lemma erase_stage_domain r d :
  erase_cell (domain_cell r (StageDomain d)) = O.stage_cell (role_num r) (erase_decl d).
Proof.
  destruct d as [lim up lows].
  assert (E : map erase (map stage (up :: lows)) =
              map O.tm_stage (map stage_atom (up :: lows))).
  { rewrite !map_map; apply map_ext; apply erase_stage. }
  change (erase_header (Positive (Stg lim) r) (map erase (map stage (up :: lows))) =
          O.stage_cell (role_num r) (O.mkStageDecl (bit lim) (stage_atom up) (map stage_atom lows))).
  rewrite E; destruct r,lim; reflexivity.
Qed.
Lemma erase_term_domain r A :
  erase_cell (domain_cell r (TermDomain A)) = O.cell_decl (role_num r) (erase A).
Proof. destruct r; reflexivity. Qed.
Lemma erase_domain_lambda d :
  erase_cell (domain_cell Lambda d) = O.with_role 1 (erase_cell (domain_cell Pi d)).
Proof. destruct d; reflexivity. Qed.
Lemma erase_domain_dual d P :
  erase_cell (cell_apply (domain_axis d) P) =
    O.dual_elim (erase_cell (domain_cell Pi d)) (erase P).
Proof. destruct d; reflexivity. Qed.
Lemma domain_axis_erase d :
  O.pos_axis (erase_cell (domain_cell Pi d)) = axis_num (domain_axis d).
Proof. destruct d; reflexivity. Qed.
Lemma erase_decl_roundtrip d :
  O.cell_to_sdecl (O.stage_cell 2 (erase_decl d)) = erase_decl d.
Proof.
  destruct d as [lim up lows]; unfold erase_decl, O.cell_to_sdecl, O.stage_cell, O.cell_stage;
    simpl.
  change (O.mkStageDecl (bit lim) (O.c_to_stage (O.c_to_stage (stage_atom up)))
        (map O.unstage_tm (map O.tm_stage (map stage_atom lows))) =
      O.mkStageDecl (bit lim) (stage_atom up) (map stage_atom lows)).
  rewrite !stage_atom_identity.
  f_equal. rewrite !map_map. apply map_ext. intro s.
  unfold O.unstage_tm, O.tm_stage; now rewrite !stage_atom_identity.
Qed.
Theorem push_local_erase d C :
  erase_ctx (push_local d C) = O.push_local (erase_cell (domain_cell Pi d)) (erase_ctx C).
Proof.
  destruct d as [d|A].
  - rewrite erase_stage_domain.
    unfold push_local, erase_ctx, O.push_local, depth_stage, depth_term.
    cbn [stages terms append_local map_local local_decls free_decls next_free
         O.stage_cell O.cell_stage O.c_ds Z.eqb Pos.eqb role_num
         O.ctx_Gs O.ctx_is O.ctx_Sg O.ctx_m O.ctx_Gt O.ctx_it O.ctx_Dl O.ctx_n
         map length].
    rewrite erase_decl_roundtrip, length_map, !map_map.
    f_equal. apply map_ext; intro t; apply lift_erase.
  - rewrite erase_term_domain. reflexivity.
Qed.
Theorem push_free_erase d C :
  erase_ctx (push_free d C) = O.push_free (erase_cell (domain_cell Pi d)) (erase_ctx C).
Proof.
  destruct d as [d|A].
  - rewrite erase_stage_domain.
    unfold push_free, erase_ctx, O.push_free, depth_stage, depth_term.
    cbn [stages terms append_free local_decls free_decls next_free
         O.stage_cell O.cell_stage O.c_ds Z.eqb Pos.eqb role_num
         O.ctx_Gs O.ctx_is O.ctx_Sg O.ctx_m O.ctx_Gt O.ctx_it O.ctx_Dl O.ctx_n].
    rewrite erase_decl_roundtrip; reflexivity.
  - rewrite erase_term_domain; reflexivity.
Qed.

Theorem seal_projection_compose m n C :
  project_ctx (Seal m) (project_ctx (Seal n) C) = project_ctx (Seal (meet_seal m n)) C.
Proof. destruct m as [[p q]|],n as [[r s]|]; try destruct p,q; try destruct r,s; reflexivity. Qed.

(** Native-facing introduction/elimination rules carry no numeric masks.
    They are proved using the transported reference typing judgment. *)
Definition DomainCheck C d s :=
  O.WfDom (erase_ctx C) (erase_cell (domain_cell Pi d)) (stage_atom s).
Definition ArgumentCheck C P d :=
  O.WfArg (erase_ctx C) (erase P) (erase_cell (domain_cell Pi d)).

Lemma ctx_empty s t : WfCtx (emp_ctx s t).
Proof. unfold WfCtx; rewrite erase_emp; apply O.ctx_emp. Qed.
Lemma ctx_extend_local C d s : WfCtx C -> DomainCheck C d s -> WfCtx (push_local d C).
Proof. unfold WfCtx, DomainCheck; rewrite push_local_erase; apply O.ctx_local. Qed.
Lemma ctx_extend_free C d s : WfCtx C -> depth_stage C = 0 -> depth_term C = 0 ->
  DomainCheck C d s -> WfCtx (push_free d C).
Proof.
  unfold WfCtx,DomainCheck; rewrite push_free_erase. intros Hw Hs Ht Hd.
  eapply O.ctx_free; eauto.
Qed.
Lemma type_lambda C d M B sd sb :
  DomainCheck C d sd ->
  HasType (push_local d C) B (univ sb) ->
  HasType (push_local d C) M B ->
  HasType C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B).
Proof.
  unfold DomainCheck, HasType. rewrite !push_local_erase, !erase_prepend, erase_univ.
  change (O.WfDom (erase_ctx C) (erase_cell (domain_cell Pi d)) (stage_atom sd) ->
   O.HasType (O.push_local (erase_cell (domain_cell Pi d)) (erase_ctx C)) (erase B) (O.tm_univ (stage_atom sb)) ->
   O.HasType (O.push_local (erase_cell (domain_cell Pi d)) (erase_ctx C)) (erase M) (erase B) ->
   O.HasType (erase_ctx C) (O.prepend_cell (erase_cell (domain_cell Lambda d)) (erase M))
     (O.prepend_cell (erase_cell (domain_cell Pi d)) (erase B))).
  rewrite erase_domain_lambda; apply O.h_lam.
Qed.

Lemma type_apply C d P M B B' :
  HasType C M (domain_cell Pi d |>> B) ->
  ArgumentCheck C P d ->
  sub (domain_axis d) P 0 B = Some B' ->
  HasType C (cell_apply (domain_axis d) P |>> M) B'.
Proof.
  unfold HasType, ArgumentCheck; rewrite !erase_prepend.
  intros HM HP HE; apply sub_erase in HE as [_ E]; rewrite E.
  change (O.HasType (erase_ctx C) (O.prepend_cell (erase_cell (cell_apply (domain_axis d) P)) (erase M))
    (O.sub (axis_num (domain_axis d)) (erase P) 0 (erase B))).
  rewrite erase_domain_dual, <- domain_axis_erase; eapply O.h_elim; eauto.
Qed.
Lemma type_seal C mode M T s :
  WfCtx C -> HasType (project_ctx (Seal mode) C) T (univ s) ->
  HasType (project_ctx (Seal mode) C) M T ->
  HasType C (cell_seal mode |>> M) T.
Proof.
  unfold WfCtx,HasType. rewrite !erase_prepend, erase_univ, (project_ctx_erase (Seal mode) [] C).
  intros Hc HT HM; cbn [cell_seal shape args] in *.
  eapply O.h_seal; eauto; try (apply erased_header_valid; reflexivity); try (apply (header_seal (Seal mode) [] )).
Qed.

Definition StageLe C s t := O.StageLe (erase_ctx C) (stage_atom s) (stage_atom t).
Definition StageLt C s t := O.StageLt (erase_ctx C) (stage_atom s) (stage_atom t).
Definition domain_delta d := match d with StageDomain _ => 1 | TermDomain _ => 0 end.
Lemma type_head C hd T :
  WfCtx C -> O.HeadType (erase_ctx C) (erase_coord hd) (erase T) ->
  HasType C (Node [] hd) T.
Proof. unfold HasType, WfCtx; intros; apply O.h_head; auto using erased_coord_valid. Qed.
Lemma type_universe C s t : WfCtx C -> StageLt C s t -> HasType C (univ s) (univ t).
Proof.
  unfold WfCtx, StageLt, HasType; rewrite !erase_univ.
  intros Hc Hlt. apply h_univ_derived; auto.
  destruct s as [[n|[x|i]] off]; reflexivity.
Qed.
Lemma type_pi C d B sd s :
  DomainCheck C d sd -> StageLe C sd s ->
  HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)) ->
  HasType C (domain_cell Pi d |>> B) (univ s).
Proof.
  unfold DomainCheck, StageLe, HasType.
  rewrite push_local_erase, lift_erase, !erase_univ, erase_prepend.
  intros Hdom Hle HB; eapply O.h_pi; [exact Hdom|exact Hle|].
  change (O.HasType (O.push_local (erase_cell (domain_cell Pi d)) (erase_ctx C))
    (erase B) (O.lift 2 (Z.to_nat (O.c_ds (erase_cell (domain_cell Pi d)))) 0 (O.tm_univ (stage_atom s)))).
  destruct d; exact HB.
Qed.
Lemma type_cumul C M A B s :
  HasType C M A -> Cumul C A B -> HasType C B (univ s) -> HasType C M B.
Proof. unfold HasType, Cumul; rewrite erase_univ; eauto using O.ty_cumul. Qed.
