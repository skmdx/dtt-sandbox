(** * Independent algebraic kernel. This file imports no numerical tape,
    erasure, or reference judgment. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Export AlgebraicScope AlgebraicSyntax.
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

Definition depth_stage (C : Context) := length (local_decls (stages C)).
Definition depth_term (C : Context) := length (local_decls (terms C)).
Definition emp_ctx (s t : D) : Context :=
  mkContext (mkLayer [] s []) (mkLayer [] t []).
Definition pad_layer {A} k (l : Layer A) : Layer A :=
  mkLayer (free_decls l) (d_shift (next_free l) (Z.of_nat k)) (local_decls l).
Definition pad_ctx rs rt C := mkContext (pad_layer rs (stages C)) (pad_layer rt (terms C)).
Definition project_layer {A} (kf kl : bool) (l : Layer A) : Layer A :=
  mkLayer (if kf then free_decls l else [])
          (if kf then next_free l else d0)
          (if kl then local_decls l else []).
Definition project_ctx (sh : Shape) C : Context :=
  match sh with
  | Seal m => mkContext
      (project_layer (seal_mask m (Free Stage)) (seal_mask m (Local Stage)) (stages C))
      (project_layer (seal_mask m (Free Term)) (seal_mask m (Local Term)) (terms C))
  | _ => C
  end.
Definition domain_axis (d : Domain) : Axis :=
  match d with StageDomain _ => Stage | TermDomain _ => Term end.
Definition domain_cell (r : Role) (d : Domain) : Cell tm :=
  match d with
  | StageDomain D => cell_stage r (limiting D) (upper D) (lowers D)
  | TermDomain A => cell_term r A
  end.
Definition append_local {A} (d : A) (l : Layer A) : Layer A :=
  mkLayer (free_decls l) (next_free l) (d :: local_decls l).
Definition append_free {A} (d : A) (l : Layer A) : Layer A :=
  mkLayer ((next_free l,d) :: free_decls l) (d_shift (next_free l) 1%Z) (local_decls l).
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

Theorem seal_projection_compose m n C :
  project_ctx (Seal m) (project_ctx (Seal n) C) = project_ctx (Seal (meet_seal m n)) C.
Proof. destruct m as [[p q]|],n as [[r s]|]; try destruct p,q; try destruct r,s; reflexivity. Qed.

(** A uniform scoped edit: branch terms inherit the input state;
    the continuation receives the cell's scope action or is skipped. *)
Definition bind_opt {A B} (x : option A) (f : A -> option B) : option B :=
  match x with Some v => f v | None => None end.
Fixpoint map_opt {A B} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with
  | [] => Some []
  | x::rest => bind_opt (f x) (fun y => option_map (cons y) (map_opt f rest))
  end.
Fixpoint edit {S : Type} (advance : Shape -> S -> option S)
    (leaf : S -> Coord -> option tm) (st : S) (t : tm) : option tm :=
  let fix go_args (k : S) (xs : list tm) : option (list tm) :=
    match xs with
    | [] => Some []
    | u :: us => bind_opt (edit advance leaf k u)
                   (fun v => option_map (cons v) (go_args k us))
    end in
  let fix go_cells (k : S) (cs : list (Cell tm)) (hd : Coord) : option tm :=
    match cs with
    | [] => leaf k hd
    | c :: rest => bind_opt (go_args k (args c)) (fun xs =>
        let c' := Algebraic.with_args xs c in
        match advance (shape c) k with
        | None => Some (Node (c' :: rest) hd)
        | Some k' => option_map (Algebraic.prepend c') (go_cells k' rest hd)
        end)
    end in
  match t with Node cs hd => go_cells st cs hd end.
Lemma edit_prepend {S} (advance : Shape -> S -> option S) leaf st c m :
  edit advance leaf st (c |>> m) =
  bind_opt (map_opt (edit advance leaf st) (args c)) (fun xs =>
    let c' := Algebraic.with_args xs c in
    match advance (shape c) st with
    | None => Some (c' |>> m)
    | Some st' => option_map (Algebraic.prepend c') (edit advance leaf st' m)
    end).
Proof.
  destruct m; cbn [Algebraic.prepend edit].
  assert (E : (fix go_args (k : S) (xs : list tm) : option (list tm) :=
    match xs with [] => Some [] | u :: us =>
    bind_opt (edit advance leaf k u) (fun v => option_map (cons v) (go_args k us)) end)
     st (args c) = map_opt (edit advance leaf st) (args c)).
  { induction (args c); simpl; [reflexivity|now rewrite IHl]. }
  rewrite E; reflexivity.
Qed.
Definition checked (t : option tm) : option tm :=
  bind_opt t (fun u => if structuralb u then Some u else None).
Definition local_index a h : option nat :=
  match a,h with
  | Stage, StageCoord _ (mkStage (StageVar (BVar i)) _) | Term, TermCoord (BVar i) => Some i
  | _, _ => None
  end.
Definition set_local_index h i : Coord :=
  match h with
  | StageCoord u (mkStage (StageVar (BVar _)) off) =>
      StageCoord u (mkStage (StageVar (BVar i)) off)
  | TermCoord (BVar _) => TermCoord (BVar i)
  | _ => h
  end.
Definition free_coord a h : option D :=
  match a,h with
  | Stage, StageCoord _ (mkStage (StageVar (FVar x)) _) | Term, TermCoord (FVar x) => Some x
  | _, _ => None
  end.
Definition advance_local a sh cutoff : option nat :=
  if keep (shape_action sh) (Local a)
  then Some (cutoff + increment (shape_action sh) (Local a)) else None.
Definition unlift_leaf a cutoff hd : option tm :=
  match local_index a hd with
  | None => Some (Node [] hd)
  | Some i =>
      if Nat.ltb i cutoff then Some (Node [] hd)
      else if Nat.eqb i cutoff then None
      else Some (Node [] (set_local_index hd (i-1)))
  end.
Definition unlift_raw a k t := edit (advance_local a) (unlift_leaf a) k t.
Definition unlift a k t := checked (unlift_raw a k t).

(** Splicing is partial exactly when an old numerical result would have an
    unrepresentable coordinate. Under the usual compatible sorts it is total. *)
Definition splice_coord (target replacement : Coord) : option Coord :=
  match target, replacement with
  | TermCoord _, _ => Some replacement
  | StageCoord Atom s, StageCoord u t =>
      Some (StageCoord u (mkStage (base t) (offset t + offset s)))
  | StageCoord Atom s, TermCoord _ =>
      if Nat.eqb (offset s) 0 then Some replacement else None
  | StageCoord Universe s, StageCoord Atom t =>
      Some (StageCoord Universe (mkStage (base t) (offset t + offset s)))
  | _, _ => None
  end.
Definition splice hd p : option tm :=
  match p with Node cs h => option_map (Node cs) (splice_coord hd h) end.
Definition LocalDepth := (nat * nat)%type.
Definition advance_sub a sh (k : LocalDepth) : option LocalDepth :=
  if keep (shape_action sh) (Local a) then
    let d := run_action (shape_action sh) (depth4 0 (fst k) 0 (snd k)) in
    Some (d (Local Stage), d (Local Term))
  else None.
Definition selected_depth a (k : LocalDepth) :=
  match a with Stage => fst k | Term => snd k end.
Definition lift_image a p (k : LocalDepth) :=
  match a with
  | Stage => lift Stage (fst k) 0 p
  | Term => lift Stage (fst k) 0 (lift Term (snd k) 0 p)
  end.
Definition sub_leaf a p (k : LocalDepth) hd : option tm :=
  match local_index a hd with
  | None => Some (Node [] hd)
  | Some i =>
      if Nat.ltb i (selected_depth a k) then Some (Node [] hd)
      else if Nat.eqb i (selected_depth a k) then splice hd (lift_image a p k)
      else Some (Node [] (set_local_index hd (i-1)))
  end.
Definition sub_at_raw a p d2 d4 t := edit (advance_sub a) (sub_leaf a p) (d2,d4) t.
Definition sub_at a p d2 d4 t := checked (sub_at_raw a p d2 d4 t).
Definition sub a p k t :=
  sub_at a p (if axis_eqb a Stage then k else 0) (if axis_eqb a Term then k else 0) t.
Definition advance_free a sh (_ : unit) : option unit :=
  if keep (shape_action sh) (Free a) then Some tt else None.
Definition free_leaf a rho (_ : unit) hd : option tm :=
  match free_coord a hd with None => Some (Node [] hd) | Some x => splice hd (rho x) end.
Definition subst_free_raw a rho t := edit (advance_free a) (free_leaf a rho) tt t.
Definition subst_free a rho t := checked (subst_free_raw a rho t).
Definition shift_free a k t :=
  subst_free a (fun x => match a with
    | Stage => stage (mkStage (StageVar (FVar (d_shift x k))) 0)
    | Term => var (FVar (d_shift x k))
    end) t.
Definition open_stg x t := sub Stage (stage (mkStage (StageVar (FVar x)) 0)) 0 t.
Definition open_tm x t := sub Term (var (FVar x)) 0 t.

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
Definition side_ok (sh : Shape) (xs : list tm) (m : tm) : Prop :=
  raw_wf m /\
  Forall (fun u => exists i j, scoped (argument_sort sh) (depth4 1 i 1 j) u = true) xs /\
  (is_seal sh = true ->
   exists i, scoped Term (run_action (shape_action sh) (depth4 1 i 1 0)) m = true).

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

Inductive Steps : tm -> tm -> Prop :=
| steps_refl t : Steps t t
| steps_next t u v : Step t u -> Steps u v -> Steps t v.
Definition Conv t u := raw_wf t /\ raw_wf u /\ exists w, raw_wf w /\ Steps t w /\ Steps u w.

Definition seal_eqb (a b : SealMode) : bool :=
  match a,b with
  | None,None => true
  | Some (s,t), Some (s',t') => Bool.eqb s s' && Bool.eqb t t'
  | _,_ => false
  end.

(** Complete parallel development and operational (seal-fusing) step
    share the same traversal. The original redex guard is preserved. *)
Definition contract (operational : bool) (c : Cell tm) (orig next : tm) : option tm :=
  match shape c with
  | Seal _ => Some (if operational then c |>> next else next)
  | Positive _ _ => Some (c |>> next)
  | Negative a =>
      match peel a orig, args c, peel a next with
      | Some _, [p'], Some body =>
          if operational then
            match next,p' with
            | Node (sc::_ ) _, Node (sp::rest) hd =>
                match shape sc, shape sp with
                | Seal s, Seal t =>
                    if seal_eqb s t then
                      option_map (Algebraic.prepend (cell_seal s))
                        (sub_at_raw a (Node rest hd) 0 0 body)
                    else sub_at_raw a p' 0 0 body
                | _,_ => sub_at_raw a p' 0 0 body
                end
            | _,_ => sub_at_raw a p' 0 0 body
            end
          else sub_at_raw a p' 0 0 body
      | _,_,_ => Some (c |>> next)
      end
  end.
Fixpoint parallel_raw (operational : bool) (t : tm) : option tm :=
  let fix go_args (xs : list tm) : option (list tm) :=
    match xs with [] => Some []
    | u :: us => bind_opt (parallel_raw operational u)
                   (fun v => option_map (cons v) (go_args us)) end in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : option tm :=
    match cs with [] => Some (Node [] hd)
    | c :: rest => bind_opt (go_args (args c)) (fun xs =>
        bind_opt (go_cells rest hd)
          (fun m' => contract operational (Algebraic.with_args xs c) (Node rest hd) m'))
    end in
  match t with Node cs hd => go_cells cs hd end.
Definition develop t := checked (parallel_raw false t).
Definition op_step t := checked (parallel_raw true t).

(** Native ordinal stages, their intervals and the same two-sided omega^2
    model. No reference evaluator or numerical coordinate is called. *)
Record ord_w2 := Ord { ord_tier : nat; ord_fin : nat }.
Definition ord_zero := Ord 0 0.
Definition ord_lim t := Ord t 0.
Definition ord_add a m := Ord (ord_tier a) (ord_fin a + m).
Definition ord_le a b := ord_tier a < ord_tier b \/
  (ord_tier a = ord_tier b /\ ord_fin a <= ord_fin b).
Definition ord_lt a b := ord_le (ord_add a 1) b.
Definition is_limit_ord a := 1 <= ord_tier a /\ ord_fin a = 0.
Fixpoint lookup_free {V : Type} (G : list (D * V)) (x : D) : option V :=
  match G with [] => None | (y,v)::G' =>
    if d_eqb x y then Some v else lookup_free G' x end.
Fixpoint lookup_local {V : Type} (lift1 : V -> V) (L : list V) (i : nat) : option V :=
  match L with [] => None | v::L' =>
    option_map lift1 (match i with 0 => Some v | S j => lookup_local lift1 L' j end)
  end.
Definition lift_decl amount cutoff d :=
  mkDecl (limiting d) (lift_stage amount cutoff (upper d))
         (map (lift_stage amount cutoff) (lowers d)).
Definition eval_stage (F : D -> ord_w2) (B : nat -> ord_w2) (s : StageExpr) : ord_w2 :=
  ord_add (match base s with
    | Ordinal n => ord_lim n
    | StageVar (FVar x) => F x
    | StageVar (BVar i) => B i
    end) (offset s).
Definition sat_decl F B val d :=
  (limiting d = true -> is_limit_ord val) /\
  ord_lt val (eval_stage F B (upper d)) /\
  Forall (fun low => ord_lt (eval_stage F B low) val) (lowers d).
Definition ValidStageVal C (F : D -> ord_w2) (B : nat -> ord_w2) : Prop :=
  (forall x d, d_lt x (next_free (stages C)) ->
    lookup_free (free_decls (stages C)) x = Some d ->
    sat_decl F (fun _ => ord_zero) (F x) d) /\
  (forall i d, i < depth_stage C ->
    lookup_local (lift_decl 1 0) (local_decls (stages C)) i = Some d ->
    sat_decl F B (B i) d).
Definition StageWf C s : Prop :=
  stage_scoped (depth4 1 (depth_stage C) 1 0) s = true /\
  match base s with
  | StageVar (FVar x) => exists d, d_lt x (next_free (stages C)) /\
        lookup_free (free_decls (stages C)) x = Some d
  | _ => True
  end.
Definition StageDeclWf C d := StageWf C (upper d) /\ Forall (StageWf C) (lowers d).
Definition Inhabited C d :=
  StageDeclWf C d /\ forall F B, ValidStageVal C F B -> exists val, sat_decl F B val d.
Definition StageIn C s d :=
  StageWf C s /\ StageDeclWf C d /\
  forall F B, ValidStageVal C F B -> sat_decl F B (eval_stage F B s) d.
Definition StageLe C s t :=
  StageWf C s /\ StageWf C t /\
  forall F B, ValidStageVal C F B -> ord_le (eval_stage F B s) (eval_stage F B t).
Definition StageLt C s t :=
  StageWf C s /\ StageWf C t /\
  forall F B, ValidStageVal C F B -> ord_lt (eval_stage F B s) (eval_stage F B t).
Definition Cumul C A B :=
  Conv A B \/ exists s t, Conv A (univ s) /\ StageLe C s t /\ Conv (univ t) B.

Definition HeadType C hd T : Prop :=
  match hd with
  | StageCoord Atom _ => False
  | StageCoord Universe s => exists t, StageLt C s t /\ T = univ t
  | TermCoord (FVar x) => d_lt x (next_free (terms C)) /\
      lookup_free (free_decls (terms C)) x = Some T
  | TermCoord (BVar i) => lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some T
  end.
Definition Query := (StageExpr + tm)%type.
Definition StageCheck C d (q : Query) : Prop :=
  match q with
  | inl s => s = upper d /\ Inhabited C d
  | inr P => exists s, P = stage s /\ StageIn C s d
  end.
Definition query_subject A (q : Query) := match q with inl _ => A | inr P => P end.
Definition query_type A (q : Query) := match q with inl s => univ s | inr _ => A end.
Definition domain_delta d := match d with StageDomain _ => 1 | TermDomain _ => 0 end.

Inductive WfCtx : Context -> Prop :=
| ctx_emp s t : WfCtx (emp_ctx s t)
| ctx_free_pad C d s rs rt :
    WfCtx C -> depth_stage C = 0 -> depth_term C = 0 ->
    Check C d (inl s) -> WfCtx (pad_ctx rs rt (push_free d C))
| ctx_local C d s :
    WfCtx C -> Check C d (inl s) -> WfCtx (push_local d C)
with Check : Context -> Domain -> Query -> Prop :=
| check_stg C d q :
    WfCtx C -> StageCheck C d q -> Check C (StageDomain d) q
| check_tm C A q :
    HasType C (query_subject A q) (query_type A q) -> Check C (TermDomain A) q
with HasType : Context -> tm -> tm -> Prop :=
| h_head C hd T :
    WfCtx C -> HeadType C hd T -> HasType C (Node [] hd) T
| h_lam C d M B s_dom s_cod :
    Check C d (inl s_dom) ->
    HasType (push_local d C) B (univ s_cod) ->
    HasType (push_local d C) M B ->
    HasType C (domain_cell Lambda d |>> M) (domain_cell Pi d |>> B)
| h_pi C d B s_dom s :
    Check C d (inl s_dom) -> StageLe C s_dom s ->
    HasType (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)) ->
    HasType C (domain_cell Pi d |>> B) (univ s)
| h_elim C d P M B B' :
    HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
    sub (domain_axis d) P 0 B = Some B' ->
    HasType C (cell_apply (domain_axis d) P |>> M) B'
| h_seal C mode E T s :
    WfCtx C ->
    HasType (project_ctx (Seal mode) C) T (univ s) ->
    HasType (project_ctx (Seal mode) C) E T ->
    HasType C (cell_seal mode |>> E) T
| ty_cumul C M A B s :
    HasType C M A -> Cumul C A B -> HasType C B (univ s) -> HasType C M B.
Scheme wfctx_ind := Induction for WfCtx Sort Prop
  with check_ind := Induction for Check Sort Prop
  with hastype_ind := Induction for HasType Sort Prop.
Combined Scheme typing_ind from wfctx_ind, check_ind, hastype_ind.
Definition WfDom C d s := Check C d (inl s).
Definition WfArg C P d := Check C d (inr P).

Definition as_stage t : option StageExpr :=
  match t with Node [] (StageCoord Atom s) => Some s | _ => None end.
Definition as_domain (c : Cell tm) : option Domain :=
  match shape c, args c with
  | Positive (Stg l) _, u::ls =>
      bind_opt (as_stage u) (fun s => option_map (fun lows => StageDomain (mkDecl l s lows)) (map_opt as_stage ls))
  | Positive Trm _, [A] => Some (TermDomain A)
  | _,_ => None
  end.
Definition step_ctx (c : Cell tm) C : option Context :=
  match shape c with
  | Seal mode => Some (project_ctx (Seal mode) C)
  | Negative _ => Some C
  | Positive _ _ => option_map (fun d => push_local d C) (as_domain c)
  end.
Definition var0 a :=
  match a with Stage => stage (mkStage (StageVar (BVar 0)) 0)
              | Term => var (BVar 0) end.
Definition eta_expand d M :=
  domain_cell Lambda d |>> cell_apply (domain_axis d) (var0 (domain_axis d)) |>>
  lift (domain_axis d) 1 0 M.
Definition EqFrame := (Cell tm * option tm)%type.
Definition frame_ok (f : EqFrame) : Prop :=
  match snd f with
  | None => True
  | Some _ => argument_sort (shape (fst f)) = Term
  end.
Definition frame_ctx (f : EqFrame) C : option Context :=
  match snd f with None => step_ctx (fst f) C | Some _ => Some C end.
Definition frame_fill (f : EqFrame) (x : tm) : tm :=
  match snd f with
  | None => fst f |>> x
  | Some m => Algebraic.with_args [x] (fst f) |>> m
  end.
Inductive DefEq : Context -> tm -> tm -> tm -> Prop :=
| eq_conv C M N T :
    HasType C M T -> HasType C N T -> Conv M N -> DefEq C M N T
| eq_trans C M N P T : DefEq C M N T -> DefEq C N P T -> DefEq C M P T
| eq_cumul C M N A B s :
    DefEq C M N A -> Cumul C A B -> HasType C B (univ s) -> DefEq C M N B
| eq_eta_dir C d M B (forward : bool) :
    HasType C M (domain_cell Pi d |>> B) ->
    DefEq C (if forward then eta_expand d M else M)
            (if forward then M else eta_expand d M) (domain_cell Pi d |>> B)
| eq_frame C C' f M N T U :
    frame_ok f -> frame_ctx f C = Some C' ->
    HasType C (frame_fill f M) T -> HasType C (frame_fill f N) T ->
    DefEq C' M N U -> DefEq C (frame_fill f M) (frame_fill f N) T.

Lemma defeq_sym C M N T : DefEq C M N T -> DefEq C N M T.
Proof.
  induction 1.
  - apply eq_conv; auto. destruct H1 as [HM [HN [w [Hw [Hmw Hnw]]]]].
    repeat split; auto; exists w; auto.
  - eauto using eq_trans.
  - eauto using eq_cumul.
  - destruct forward; [exact (eq_eta_dir C d M B false H) |
                        exact (eq_eta_dir C d M B true H)].
  - eauto using eq_frame.
Qed.
