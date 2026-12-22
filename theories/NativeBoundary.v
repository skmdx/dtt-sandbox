(** Boundary edits of a scoped cell path.  Only references originating at
    the entrance may be rewritten.  An interior binder is never rewritten. *)
From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition entrance (p : ScopeAction ScopeAxis) (a : Axis) (v : Ref) : option Ref :=
  match v with
  | FVar x => if keep p (Free a) then Some (FVar x) else None
  | BVar i => if keep p (Local a) && Nat.leb (increment p (Local a)) i
              then Some (BVar (i - increment p (Local a))) else None
  end.
Definition at_occurrence (p : ScopeAction ScopeAxis) (a : Axis) (v : Ref) : Ref :=
  match v with FVar x => FVar x
  | BVar i => BVar (i + increment p (Local a)) end.

Lemma entrance_inverts p a v w :
  entrance p a v = Some w -> at_occurrence p a w = v.
Proof.
  destruct v as [x|i]; unfold entrance.
  - destruct (keep p (Free a)); try discriminate. now intros [= <-].
  - destruct (keep p (Local a)) eqn:K; simpl; try discriminate.
    destruct (increment p (Local a) <=? i)%nat eqn:E; try discriminate.
    intros [= <-]; cbn [at_occurrence]; apply Nat.leb_le in E; f_equal; lia.
Qed.

Inductive BoundaryChange :=
| KeepRef
| RenameRef (v : Ref)
| InsertImage (t : tm)
| RejectRef.
Definition Boundary := Axis -> Ref -> BoundaryChange.

Definition coord_ref (h : Coord) : option (Axis * Ref) :=
  match h with
  | StageCoord _ (mkStage (StageVar v) _) => Some (Stage,v)
  | TermCoord v => Some (Term,v)
  | _ => None
  end.
Definition coord_rename (h : Coord) (v : Ref) : Coord :=
  match h with
  | StageCoord u s => StageCoord u (mkStage (StageVar v) (offset s))
  | TermCoord _ => TermCoord v
  end.
Definition path_depth (p : ScopeAction ScopeAxis) : LocalDepth :=
  (increment p (Local Stage), increment p (Local Term)).
Definition boundary_leaf (rho : Boundary) (p : ScopeAction ScopeAxis) (h : Coord)
  : option tm :=
  match coord_ref h with
  | Some (a,v) =>
      match entrance p a v with
      | None => Some (Node [] h)
      | Some x =>
          match rho a x with
          | KeepRef => Some (Node [] h)
          | RenameRef y => Some (Node [] (coord_rename h (at_occurrence p a y)))
          | InsertImage t => splice h (lift_image a t (path_depth p))
          | RejectRef => None
          end
      end
  | None => Some (Node [] h)
  end.

Definition boundary_advance (support : list ScopeAxis) (sh : Shape)
    (p : ScopeAction ScopeAxis) : option (ScopeAction ScopeAxis) :=
  let q := compose_action (shape_action sh) p in
  if existsb (keep q) support then Some q else None.

Definition boundary_raw support rho p M :=
  edit (boundary_advance support) (boundary_leaf rho) p M.
Definition all_axes := [Free Stage; Local Stage; Free Term; Local Term].
Definition boundary_apply rho M := checked (boundary_raw all_axes rho identity_action M).

(** Initial cuts are interior binders already present at the entrance.
    The support is a traversal optimisation; it is not part of a term. *)
Definition initial_cut (ds dt : nat) : ScopeAction ScopeAxis :=
  {| keep := fun _ => true;
     increment := fun i => match i with Local Stage => ds | Local Term => dt | _ => 0 end |}.
Definition one_cut a k :=
  initial_cut (if axis_eqb a Stage then k else 0) (if axis_eqb a Term then k else 0).
Definition local_change (a : Axis) (f : nat -> BoundaryChange) : Boundary :=
  fun b v => match v with BVar i => if axis_eqb a b then f i else KeepRef
                        | _ => KeepRef end.
Definition free_change (a : Axis) (f : D -> BoundaryChange) : Boundary :=
  fun b v => match v with FVar x => if axis_eqb a b then f x else KeepRef
                        | _ => KeepRef end.
Definition boundary_lift_raw a n k M :=
  boundary_raw [Local a] (local_change a (fun i => RenameRef (BVar (i+n)))) (one_cut a k) M.
Definition boundary_unlift_raw a k M :=
  boundary_raw [Local a] (local_change a (fun i => match i with 0 => RejectRef | S j => RenameRef (BVar j) end)) (one_cut a k) M.
Definition boundary_sub_raw a t ds dt M :=
  boundary_raw [Local a] (local_change a (fun i => match i with 0 => InsertImage t | S j => RenameRef (BVar j) end)) (initial_cut ds dt) M.
Definition boundary_shift_raw a z M :=
  boundary_raw [Free a] (free_change a (fun x => RenameRef (FVar (d_shift x z)))) identity_action M.

(** Relational simulation for two presentations of an edit. *)
Definition opt_related {S T} (R : S -> T -> Prop) (s : option S) (t : option T) :=
  match s,t with Some s',Some t' => R s' t' | None,None => True | _,_ => False end.
Lemma map_opt_agree {A B} (f g : A -> option B) xs :
  Forall (fun x => f x = g x) xs -> map_opt f xs = map_opt g xs.
Proof. induction 1; simpl; [reflexivity|now rewrite H, IHForall]. Qed.
Lemma edit_simulation {S T} (R : S -> T -> Prop)
  (adv : Shape -> S -> option S) (adv' : Shape -> T -> option T)
  (leaf : S -> Coord -> option tm) (leaf' : T -> Coord -> option tm)
  (Hadv : forall sh s t, R s t -> opt_related R (adv sh s) (adv' sh t))
  (Hleaf : forall s t h, R s t -> leaf s h = leaf' t h) :
  forall M s t, R s t -> edit adv leaf s M = edit adv' leaf' t M.
Proof.
  induction M as [h|c M IHargs IH] using tape_ind; intros s t H.
  - apply Hleaf,H.
  - rewrite !edit_prepend.
    assert (E : map_opt (edit adv leaf s) (args c) =
                map_opt (edit adv' leaf' t) (args c)).
    { apply map_opt_agree. apply Forall_forall; intros x Hx.
      apply Forall_forall with (x:=x) in IHargs; auto. }
    rewrite E. destruct (map_opt (edit adv' leaf' t) (args c)); simpl; auto.
    specialize (Hadv (shape c) s t H).
    destruct (adv (shape c) s), (adv' (shape c) t); simpl in Hadv; try contradiction; auto.
    now rewrite (IH _ _ Hadv).
Qed.

Definition local_path a (p : ScopeAction ScopeAxis) k :=
  keep p (Local a)=true /\ increment p (Local a)=k.
Lemma local_boundary_advance a sh p k :
  local_path a p k ->
  opt_related (local_path a) (boundary_advance [Local a] sh p) (advance_local a sh k).
Proof.
  intros [H E]. unfold boundary_advance,advance_local; cbn [existsb compose_action keep].
  rewrite H, andb_true_r. destruct (keep (shape_action sh) (Local a)) eqn:K; simpl; auto.
  split; [now cbn [compose_action keep]; rewrite K,H|].
  cbn [compose_action increment]. rewrite K,E. change (increment (shape_action sh) (Local a) + 1*k = k + increment (shape_action sh) (Local a)); lia.
Qed.
Definition sub_path a (p : ScopeAction ScopeAxis) (k : LocalDepth) :=
  keep p (Local a)=true /\ path_depth p=k.
Lemma sub_boundary_advance a sh p k :
  sub_path a p k ->
  opt_related (sub_path a) (boundary_advance [Local a] sh p) (advance_sub a sh k).
Proof.
  intros [H <-]. unfold boundary_advance,advance_sub; cbn [existsb compose_action keep].
  rewrite H,andb_true_r. destruct (keep (shape_action sh) (Local a)) eqn:K; simpl; auto.
  split; [now cbn [compose_action keep]; rewrite K,H|].
  unfold path_depth,run_action. cbn [compose_action increment depth4 fst snd].
  f_equal; lia.
Qed.
Definition unlift_change i := match i with 0 => RejectRef | S j => RenameRef (BVar j) end.
Definition sub_change t i := match i with 0 => InsertImage t | S j => RenameRef (BVar j) end.

(* The arithmetic part is independent of the stage/term sort. *)
Lemma boundary_local_index p a k i :
  local_path a p k ->
  entrance p a (BVar i) = if k <=? i then Some (BVar (i-k)) else None.
Proof. intros [H E]; unfold entrance; now rewrite H,E. Qed.
Lemma local_zero_or_succ i k : k <= i ->
  (i =? k)%nat = true <-> i-k=0.
Proof. intros; rewrite Nat.eqb_eq; lia. Qed.
Lemma local_unlift_index i k : k < i -> (i-k-1)+k = i-1.
Proof. lia. Qed.

Lemma boundary_local_other a b f p h v :
  axis_eqb a b=false -> coord_ref h=Some (b,v) ->
  boundary_leaf (local_change a f) p h=Some (Node [] h).
Proof.
  intros E H. unfold boundary_leaf; rewrite H. destruct (entrance p b v) as [[x|i]|];
    cbn [local_change]; now rewrite ?E.
Qed.
Lemma boundary_local_free a f p h b x :
  coord_ref h=Some (b,FVar x) ->
  boundary_leaf (local_change a f) p h=Some (Node [] h).
Proof.
  intro H; unfold boundary_leaf; rewrite H; cbn [entrance].
  now destruct (keep p (Free b)).
Qed.
Lemma boundary_local_same a f p k h i :
  local_path a p k -> coord_ref h=Some (a,BVar i) ->
  boundary_leaf (local_change a f) p h =
  if k <=? i then
    match f (i-k) with
    | KeepRef => Some (Node [] h)
    | RenameRef v => Some (Node [] (coord_rename h (at_occurrence p a v)))
    | InsertImage t => splice h (lift_image a t (path_depth p))
    | RejectRef => None
    end
  else Some (Node [] h).
Proof.
  intros H E. unfold boundary_leaf; rewrite E,(boundary_local_index _ _ _ _ H).
  destruct (k <=? i)%nat; [|reflexivity].
  cbn [local_change]. destruct a; reflexivity.
Qed.
Lemma boundary_lift_leaf a n p k h :
  local_path a p k ->
  boundary_leaf (local_change a (fun i => RenameRef (BVar (i+n)))) p h =
  Some (Node [] (lift_coord a n k h)).
Proof.
  intros H.
  destruct h as [u [[tier|[x|i]] off]|[x|i]]; destruct a; try reflexivity;
    try solve [erewrite boundary_local_free; reflexivity | erewrite (boundary_local_other _ Stage); reflexivity | erewrite (boundary_local_other _ Term); reflexivity].
  all: erewrite boundary_local_same by (exact H || reflexivity);
    unfold lift_coord,lift_stage,lift_ref; cbn [base offset coord_rename at_occurrence];
    destruct (k <=? i)%nat eqn:E; [|reflexivity];
    apply Nat.leb_le in E; destruct H as [_ H]; rewrite H;
    replace (i-k+n+k) with (i+n) by lia; reflexivity.
Qed.
Lemma boundary_unlift_leaf a p k h :
  local_path a p k ->
  boundary_leaf (local_change a unlift_change) p h = unlift_leaf a k h.
Proof.
  intros H.
  destruct h as [u [[tier|[x|i]] off]|[x|i]]; destruct a; try reflexivity;
    try solve [erewrite boundary_local_free; reflexivity | erewrite (boundary_local_other _ Stage); reflexivity | erewrite (boundary_local_other _ Term); reflexivity].
  all: erewrite boundary_local_same by (exact H || reflexivity);
    unfold unlift_leaf; cbn [local_index];
    destruct (k <=? i)%nat eqn:E;
    [apply Nat.leb_le in E|apply Nat.leb_gt in E];
    destruct (i <? k)%nat eqn:L; try (apply Nat.ltb_lt in L; lia);
    try (apply Nat.ltb_ge in L; lia); try reflexivity;
    destruct (i =? k)%nat eqn:Q; [apply Nat.eqb_eq in Q; subst; now rewrite Nat.sub_diag|];
    apply Nat.eqb_neq in Q; destruct (i-k) eqn:D; [lia|];
    cbn [unlift_change coord_rename at_occurrence set_local_index];
    destruct H as [_ H]; rewrite H; replace (n+k) with (i-1) by lia; reflexivity.
Qed.
Lemma boundary_sub_leaf a t p k h :
  sub_path a p k ->
  boundary_leaf (local_change a (sub_change t)) p h = sub_leaf a t k h.
Proof.
  intros [K <-].
  assert (H : local_path a p (selected_depth a (path_depth p))).
  { split; auto. destruct a; reflexivity. }
  destruct h as [u [[tier|[x|i]] off]|[x|i]]; destruct a; try reflexivity;
    try solve [erewrite boundary_local_free; reflexivity | erewrite (boundary_local_other _ Stage); reflexivity | erewrite (boundary_local_other _ Term); reflexivity].
  all: erewrite boundary_local_same by (exact H || reflexivity);
    unfold sub_leaf; cbn [local_index];
    match type of H with local_path ?b ?p ?k => set (cut:=k) in * end;
    destruct (cut <=? i)%nat eqn:E;
    [apply Nat.leb_le in E|apply Nat.leb_gt in E];
    destruct (i <? cut)%nat eqn:L; try (apply Nat.ltb_lt in L; lia);
    try (apply Nat.ltb_ge in L; lia); try reflexivity;
    destruct (i =? cut)%nat eqn:Q;
    [apply Nat.eqb_eq in Q; subst i; now rewrite Nat.sub_diag|];
    apply Nat.eqb_neq in Q; destruct (i-cut) eqn:D; [lia|];
    cbn [sub_change coord_rename at_occurrence set_local_index];
    destruct H as [_ H]; rewrite H; replace (n+cut) with (i-1) by lia; reflexivity.
Qed.

Lemma one_cut_local a k : local_path a (one_cut a k) k.
Proof. destruct a; split; reflexivity. Qed.
Lemma initial_cut_sub a ds dt : sub_path a (initial_cut ds dt) (ds,dt).
Proof. split; reflexivity. Qed.

Theorem boundary_unlift_exact a k M : boundary_unlift_raw a k M=unlift_raw a k M.
Proof.
  unfold boundary_unlift_raw,unlift_raw,boundary_raw.
  eapply edit_simulation with (R:=local_path a);
    eauto using local_boundary_advance,boundary_unlift_leaf,one_cut_local.
Qed.
Theorem boundary_sub_exact a t ds dt M :
  boundary_sub_raw a t ds dt M=sub_at_raw a t ds dt M.
Proof.
  unfold boundary_sub_raw,sub_at_raw,boundary_raw.
  eapply edit_simulation with (R:=sub_path a);
    eauto using sub_boundary_advance,boundary_sub_leaf,initial_cut_sub.
Qed.
Definition lift_leaf a n k h : option tm := Some (Node [] (lift_coord a n k h)).
Lemma map_opt_map_some {A B} (f : A -> B) (g : A -> option B) xs :
  Forall (fun x => g x=Some (f x)) xs -> map_opt g xs=Some (map f xs).
Proof. induction 1; simpl; [reflexivity|now rewrite H,IHForall]. Qed.
Lemma lift_edit_exact a n M : forall k,
  edit (advance_local a) (lift_leaf a n) k M=Some (lift a n k M).
Proof.
  induction M as [h|c M Hargs IH] using tape_ind; intro k; [reflexivity|].
  rewrite edit_prepend,lift_prepend_native.
  assert (E : map_opt (edit (advance_local a) (lift_leaf a n) k) (args c) =
    Some (map (lift a n k) (args c))).
  { apply map_opt_map_some,Forall_forall. intros x Hx.
    apply Forall_forall with (x:=x) in Hargs; auto. }
  rewrite E. unfold advance_local. cbn [bind_opt].
  destruct (keep (shape_action (shape c)) (Local a)); [now rewrite IH|reflexivity].
Qed.
Theorem boundary_lift_exact a n k M :
  boundary_lift_raw a n k M=Some (lift a n k M).
Proof.
  rewrite <- lift_edit_exact. unfold boundary_lift_raw,boundary_raw.
  eapply edit_simulation with (R:=local_path a);
    eauto using local_boundary_advance,boundary_lift_leaf,one_cut_local.
Qed.

Definition boundary_unlift a k M := checked (boundary_unlift_raw a k M).
Definition boundary_sub_at a t ds dt M := checked (boundary_sub_raw a t ds dt M).
Theorem boundary_unlift_checked_exact a k M : boundary_unlift a k M=unlift a k M.
Proof. unfold boundary_unlift,unlift. now rewrite boundary_unlift_exact. Qed.
Theorem boundary_sub_checked_exact a t ds dt M : boundary_sub_at a t ds dt M=sub_at a t ds dt M.
Proof. unfold boundary_sub_at,sub_at. now rewrite boundary_sub_exact. Qed.

Definition free_path a (p : ScopeAction ScopeAxis) (_ : unit) :=
  keep p (Free a)=true.
Lemma free_boundary_advance a sh p k :
  free_path a p k ->
  opt_related (free_path a) (boundary_advance [Free a] sh p) (advance_free a sh k).
Proof.
  unfold free_path,boundary_advance,advance_free; intro H.
  cbn [existsb compose_action keep]. rewrite H,andb_true_r.
  destruct (keep (shape_action sh) (Free a)) eqn:K; simpl; auto. change (keep (shape_action sh) (Free a) && keep p (Free a)=true); now rewrite K,H.
Qed.
Definition shift_image a z x :=
  match a with Stage => stage (mkStage (StageVar (FVar (d_shift x z))) 0)
             | Term => var (FVar (d_shift x z)) end.
Lemma boundary_shift_leaf a z p k h :
  free_path a p k ->
  boundary_leaf (free_change a (fun x => RenameRef (FVar (d_shift x z)))) p h =
    free_leaf a (shift_image a z) k h.
Proof.
  intros H; unfold free_path in H.
  destruct h as [u [[tier|[x|i]] off]|[x|i]]; destruct a;
    cbn [boundary_leaf coord_ref entrance free_leaf free_coord free_change axis_eqb];
    try rewrite H;
    repeat match goal with
    | |- context [keep p ?a] => destruct (keep p a)
    | |- context [Nat.leb ?n ?i] => destruct (Nat.leb n i)
    end; try reflexivity.
  destruct u; reflexivity.
Qed.
Theorem boundary_shift_exact a z M :
  boundary_shift_raw a z M=subst_free_raw a (shift_image a z) M.
Proof.
  unfold boundary_shift_raw,subst_free_raw,boundary_raw.
  eapply edit_simulation with (R:=free_path a);
    eauto using free_boundary_advance,boundary_shift_leaf.
  reflexivity.
Qed.
Definition boundary_shift a z M := checked (boundary_shift_raw a z M).
Corollary boundary_shift_checked_exact a z M : boundary_shift a z M=shift_free a z M.
Proof. unfold boundary_shift,shift_free,subst_free. now rewrite boundary_shift_exact. Qed.

(** A lift only acts on entrance references outside its cutoff.  This
    proof is native; it does not appeal to the numerical representation. *)
Lemma lift_ref_below a x v n k :
  ref_scoped a x v=true -> x (Local a)<=k -> lift_ref n k v=v.
Proof.
  destruct v as [f|i]; [reflexivity|].
  cbn [ref_scoped lift_ref]. intros E H; apply Nat.ltb_lt in E.
  destruct (k <=? i)%nat eqn:K; [apply Nat.leb_le in K; lia|reflexivity].
Qed.
Lemma lift_coord_below a b x h n k :
  coord_scoped b x h=true -> x (Local a)<=k -> lift_coord a n k h=h.
Proof.
  destruct h as [u [[tier|v] off]|v], a,b; try destruct u;
    cbn [coord_scoped stage_scoped base lift_coord lift_stage offset];
    try reflexivity; try discriminate; intros H E; try reflexivity;
    try unfold lift_stage; cbn [base offset]; now rewrite (lift_ref_below _ _ _ _ _ H E).
Qed.
Theorem boundary_lift_absent M :
  forall a b x n k, scoped b x M=true -> x (Local a)<=k -> lift a n k M=M.
Proof.
  induction M as [h|c M Hargs IH] using tape_ind; intros a b x n k HS HK.
  - change (Node [] (lift_coord a n k h)=Node [] h).
    change (coord_scoped b x h=true) in HS. now rewrite (lift_coord_below _ _ _ _ _ _ HS HK).
  - destruct b; [destruct M; discriminate|].
    rewrite scoped_prepend in HS. apply andb_true_iff in HS as [HS Hm].
    apply andb_true_iff in HS as [_ Hs].
    rewrite lift_prepend_native.
    assert (E : map (lift a n k) (args c)=args c).
    { rewrite <- (map_id (args c)) at 2. apply map_ext_in; intros t Ht.
      apply Forall_forall with (x:=t) in Hargs; [|exact Ht].
      apply Hargs with (b:=argument_sort (shape c)) (x:=x); auto.
      eapply forallb_forall; eauto. }
    rewrite E. destruct c as [sh xs]; cbn [with_args args shape].
    destruct (keep (shape_action sh) (Local a)) eqn:K; [|reflexivity].
    rewrite (IH a Term _ n _ Hm); [reflexivity|].
    change (bit (keep (shape_action sh) (Local a)) * x (Local a) + increment (shape_action sh) (Local a) <= k + increment (shape_action sh) (Local a)); rewrite K; cbn [bit]; lia.
Qed.

Lemma lift_coord_zero a k h : lift_coord a 0 k h=h.
Proof.
  destruct h as [u [[tier|[x|i]] off]|[x|i]],a; try reflexivity;
    cbn [lift_coord]; try unfold lift_stage; cbn [lift_ref base offset];
    destruct (k <=? i)%nat; now rewrite ?Nat.add_0_r.
Qed.
Theorem boundary_lift_zero a k M : lift a 0 k M=M.
Proof.
  revert k; induction M as [h|c M Hargs IH] using tape_ind; intro k.
  - change (Node [] (lift_coord a 0 k h)=Node [] h). now rewrite lift_coord_zero.
  - rewrite lift_prepend_native.
    assert (E : map (lift a 0 k) (args c)=args c).
    { rewrite <- (map_id (args c)) at 2. apply map_ext_in; intros t Ht.
      apply Forall_forall with (x:=t) in Hargs; auto. }
    rewrite E. destruct c as [sh xs]; cbn [with_args args shape].
    destruct (keep (shape_action sh) (Local a)); now rewrite ?IH.
Qed.

Definition locally_closed_image a t :=
  scoped a (depth4 1 0 1 0) t=true.
Lemma lift_image_locally_closed a t k : locally_closed_image a t -> lift_image a t k=t.
Proof.
  unfold locally_closed_image. intro H. destruct a; cbn [lift_image].
  - eapply boundary_lift_absent; [exact H|simpl; lia].
  - rewrite (boundary_lift_absent t Term Term (depth4 1 0 1 0) (snd k) 0 H) by reflexivity.
    eapply boundary_lift_absent; [exact H|simpl; lia].
Qed.

Definition boundary_free_raw a rho M :=
  boundary_raw [Free a] (free_change a (fun x => InsertImage (rho x))) identity_action M.
Lemma boundary_free_leaf a rho p k h :
  (forall x, locally_closed_image a (rho x)) ->
  free_path a p k ->
  boundary_leaf (free_change a (fun x => InsertImage (rho x))) p h = free_leaf a rho k h.
Proof.
  intros H K; unfold free_path in K.
  destruct h as [u [[tier|[x|i]] off]|[x|i]]; destruct a;
    cbn [boundary_leaf coord_ref entrance free_leaf free_coord free_change axis_eqb];
    try rewrite K;
    repeat match goal with
    | |- context [keep p ?a] => destruct (keep p a)
    | |- context [Nat.leb ?n ?i] => destruct (Nat.leb n i)
    end; try reflexivity;
    cbn [free_change axis_eqb]; rewrite lift_image_locally_closed by apply H; reflexivity.
Qed.
Theorem boundary_free_exact a rho M :
  (forall x, locally_closed_image a (rho x)) ->
  boundary_free_raw a rho M=subst_free_raw a rho M.
Proof.
  intro H; unfold boundary_free_raw,boundary_raw,subst_free_raw.
  eapply edit_simulation with (R:=free_path a);
    eauto using free_boundary_advance,boundary_free_leaf.
  reflexivity.
Qed.
Definition boundary_free a rho M := checked (boundary_free_raw a rho M).
Theorem boundary_free_checked_exact a rho M :
  (forall x, locally_closed_image a (rho x)) ->
  boundary_free a rho M=subst_free a rho M.
Proof. intro H; unfold boundary_free,subst_free. now rewrite boundary_free_exact. Qed.

(** Algebraic laws of boundary edits. Raw equality includes malformed tapes;
    checking and scope preservation are separate issues. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition boundary_identity : Boundary := fun _ _ => KeepRef.
Lemma boundary_identity_leaf p h :
  boundary_leaf boundary_identity p h = Some (Node [] h).
Proof.
  unfold boundary_leaf. destruct (coord_ref h) as [[a v]|]; [destruct (entrance p a v)|]; reflexivity.
Qed.

Lemma boundary_raw_identity support p M :
  boundary_raw support boundary_identity p M = Some M.
Proof.
  unfold boundary_raw.
  revert p; induction M as [h|c M Hargs IH] using tape_ind; intro p.
  - apply boundary_identity_leaf.
  - rewrite edit_prepend.
    assert (E : map_opt (edit (boundary_advance support) (boundary_leaf boundary_identity) p) (args c) = Some (args c)).
    { replace (args c) with (map (fun x : tm => x) (args c)) at 2 by apply map_id. apply map_opt_map_some.
      rewrite Forall_forall in *. auto. }
    rewrite E. cbn [bind_opt].
    destruct (boundary_advance support (shape c) p); [rewrite IH|]; destruct c; reflexivity.
Qed.
Theorem boundary_apply_identity M :
  boundary_apply boundary_identity M = if structuralb M then Some M else None.
Proof. unfold boundary_apply. rewrite boundary_raw_identity. reflexivity. Qed.

Definition renaming := Axis -> Ref -> Ref.
Definition same_kind (v w : Ref) : Prop :=
  match v,w with FVar _, FVar _ | BVar _, BVar _ => True | _,_ => False end.
Definition kind_preserving (f : renaming) := forall a v, same_kind v (f a v).
Definition boundary_renaming (f : renaming) : Boundary := fun a v => RenameRef (f a v).
Definition rename_raw support f p := boundary_raw support (boundary_renaming f) p.
Definition compose_renaming (g f : renaming) : renaming := fun a v => g a (f a v).

Lemma entrance_rename p a v x y :
  entrance p a v = Some x -> same_kind x y ->
  entrance p a (at_occurrence p a y) = Some y.
Proof.
  destruct v as [v|i], x as [x|j], y as [y|k]; cbn [same_kind];
    intros H K; try contradiction.
  all: cbn [entrance] in H; cbn [at_occurrence entrance].
  all: try (destruct (keep p (Free a)) eqn:Kf; discriminate).
  - destruct (keep p (Free a)); inversion H; reflexivity.
  - destruct (keep p (Local a) && (increment p (Local a) <=? i))%bool; discriminate.
  - destruct (keep p (Local a)) eqn:Kl; cbn in H; try discriminate.
    destruct (increment p (Local a) <=? i)%nat eqn:E; inversion H.
    assert (L : (increment p (Local a) <=? k + increment p (Local a))%nat = true) by (apply Nat.leb_le; lia).
    cbn. rewrite L. replace (k + increment p (Local a) - increment p (Local a)) with k by lia. reflexivity.
Qed.

Lemma coord_rename_ref h a v w :
  coord_ref h=Some (a,v) -> coord_ref (coord_rename h w)=Some (a,w).
Proof. destruct h as [u [[tier|x] off]|x]; simpl; congruence. Qed.
Lemma coord_rename_twice h a v w z :
  coord_ref h=Some (a,v) -> coord_rename (coord_rename h w) z=coord_rename h z.
Proof. destruct h; reflexivity. Qed.
Lemma coord_rename_self h a v :
  coord_ref h=Some (a,v) -> coord_rename h v=h.
Proof. destruct h as [u [[tier|x] off]|x]; simpl; congruence. Qed.

Lemma rename_leaf_compose support f g p h :
  kind_preserving f ->
  bind_opt (boundary_leaf (boundary_renaming f) p h)
      (edit (boundary_advance support) (boundary_leaf (boundary_renaming g)) p)
  = boundary_leaf (boundary_renaming (compose_renaming g f)) p h.
Proof.
  intro H. unfold boundary_leaf at 1 3.
  destruct (coord_ref h) as [[a v]|] eqn:E; [|cbn [bind_opt edit tape_para]; unfold boundary_leaf; now rewrite E].
  destruct (entrance p a v) as [x|] eqn:Ex; [|cbn [bind_opt edit tape_para]; unfold boundary_leaf; now rewrite E,Ex].
  cbn [boundary_renaming bind_opt edit tape_para].
  unfold boundary_leaf.
  rewrite (coord_rename_ref _ _ _ _ E), (entrance_rename _ _ _ _ _ Ex (H a x)).
  unfold boundary_renaming,compose_renaming. now rewrite (coord_rename_twice _ _ _ _ _ E).
Qed.

Lemma map_opt_composition {A B C} (f : A -> option B) (g : B -> option C) h xs :
  Forall (fun x => bind_opt (f x) g = h x) xs ->
  bind_opt (map_opt f xs) (map_opt g) = map_opt h xs.
Proof.
  induction 1; [reflexivity|]. cbn [map_opt].
  rewrite <- H, <- IHForall.
  destruct (f x) as [b|], (map_opt f l) as [ys|]; cbn [bind_opt option_map map_opt]; try reflexivity.
  all: now destruct (g b).
Qed.

Theorem rename_raw_compose support f g :
  kind_preserving f ->
  forall M p, bind_opt (rename_raw support f p M) (rename_raw support g p) =
              rename_raw support (compose_renaming g f) p M.
Proof.
  intro K. unfold rename_raw,boundary_raw.
  induction M as [h|c M Hargs IH] using tape_ind; intro p.
  - change (bind_opt (boundary_leaf (boundary_renaming f) p h) (edit (boundary_advance support) (boundary_leaf (boundary_renaming g)) p) = boundary_leaf (boundary_renaming (compose_renaming g f)) p h). apply rename_leaf_compose, K.
  - rewrite !edit_prepend.
    set (F:=edit (boundary_advance support) (boundary_leaf (boundary_renaming f)) p) in *.
    set (G:=edit (boundary_advance support) (boundary_leaf (boundary_renaming g)) p) in *.
    set (J:=edit (boundary_advance support) (boundary_leaf (boundary_renaming (compose_renaming g f))) p) in *.
    assert (E : bind_opt (map_opt F (args c)) (map_opt G) = map_opt J (args c)).
    { apply map_opt_composition,Forall_forall. rewrite Forall_forall in Hargs. eauto. }
    rewrite <- E.
    destruct (map_opt F (args c)) as [xs|]; cbn [bind_opt]; [|reflexivity].
    destruct (boundary_advance support (shape c) p) as [q|] eqn:A.
    + destruct (edit (boundary_advance support) (boundary_leaf (boundary_renaming f)) q M) as [N|] eqn:Q.
      * cbn [option_map bind_opt].
        unfold G at 1; rewrite edit_prepend. cbn [with_args shape args].
        rewrite A.
        specialize (IH q); rewrite Q in IH; cbn [bind_opt] in IH.
        rewrite <- IH. fold G. destruct (map_opt G xs); destruct c; reflexivity.
      * specialize (IH q); rewrite Q in IH; cbn [bind_opt] in IH.
        rewrite <- IH. now destruct (map_opt G xs).
    + cbn [option_map bind_opt]. unfold G at 1; rewrite edit_prepend. cbn [with_args shape args].
      rewrite A. fold G. destruct (map_opt G xs); destruct c; reflexivity.
Qed.

Lemma rename_leaf_success f p h :
  exists h', boundary_leaf (boundary_renaming f) p h = Some (Node [] h').
Proof.
  unfold boundary_leaf. destruct (coord_ref h) as [[a v]|]; [destruct (entrance p a v)|]; eexists; reflexivity.
Qed.

Lemma map_opt_structure f xs :
  Forall (fun x => exists y, f x = Some y /\ structuralb y = structuralb x) xs ->
  exists ys, map_opt f xs = Some ys /\
      length ys = length xs /\ forallb structuralb ys = forallb structuralb xs.
Proof.
  induction 1; [exists []; auto|].
  destruct H as [y [Hf Hs]], IHForall as [ys [Hg [Hl Hb]]].
  exists (y::ys). cbn [map_opt length forallb]. rewrite Hf,Hg,Hl,Hs,Hb. auto.
Qed.

Theorem rename_raw_structural support f M :
  forall p, exists N, rename_raw support f p M = Some N /\ structuralb N = structuralb M.
Proof.
  unfold rename_raw,boundary_raw. induction M as [h|c M Hargs IH] using tape_ind; intro p.
  - destruct (rename_leaf_success f p h) as [h' E]. exists (Node [] h'); split; [exact E|reflexivity].
  - rewrite edit_prepend.
    destruct (map_opt_structure (edit (boundary_advance support) (boundary_leaf (boundary_renaming f)) p) (args c))
      as [ys [E [El Eb]]].
    { apply Forall_forall. rewrite Forall_forall in Hargs. auto. }
    rewrite E. cbn [bind_opt].
    destruct (boundary_advance support (shape c) p) as [q|].
    + destruct (IH q) as [N [En Es]]. rewrite En.
      exists (with_args ys c |>> N). split; [reflexivity|].
      rewrite !structuralb_prepend. cbn [with_args shape args]. now rewrite El,Eb,Es.
    + exists (with_args ys c |>> M). split; [reflexivity|].
      rewrite !structuralb_prepend. cbn [with_args shape args]. now rewrite El,Eb.
Qed.

Theorem boundary_checked_rename_compose f g M :
  kind_preserving f ->
  bind_opt (boundary_apply (boundary_renaming f) M)
      (boundary_apply (boundary_renaming g)) =
  boundary_apply (boundary_renaming (compose_renaming g f)) M.
Proof.
  intro K. unfold boundary_apply,checked.
  change (bind_opt (bind_opt (rename_raw all_axes f identity_action M)
                 (fun u => if structuralb u then Some u else None))
            (fun N => bind_opt (rename_raw all_axes g identity_action N)
                 (fun u => if structuralb u then Some u else None)) =
          bind_opt (rename_raw all_axes (compose_renaming g f) identity_action M)
                 (fun u => if structuralb u then Some u else None)).
  destruct (rename_raw_structural all_axes f M identity_action) as [N [En Es]].
  pose proof (rename_raw_compose all_axes f g K M identity_action) as E.
  rewrite En in E. cbn [bind_opt] in E. rewrite <- E,En. cbn [bind_opt].
  destruct (rename_raw_structural all_axes g N identity_action) as [U [Eu EUs]].
  rewrite Eu. cbn [bind_opt]. rewrite EUs,Es. destruct (structuralb M) eqn:B; cbn [bind_opt]; [rewrite Eu; cbn [bind_opt]; now rewrite EUs,Es|reflexivity].
Qed.

(** Executable examples: one traversal, both sorts, lexical capture
    avoidance, and a seal that cuts only part of the entrance. *)
Definition boundary_demo_U := univ (mkStage (Ordinal 0) 0).
Definition demo_both : Boundary :=
  fun a v => match a,v with
  | Stage,BVar 0 => InsertImage (stage (mkStage (Ordinal 1) 3))
  | Term,BVar 0 => InsertImage boundary_demo_U
  | _,_ => KeepRef end.

Example boundary_both_sorts :
  boundary_apply demo_both
    (cell_apply Term (var (BVar 0)) |>> univ (mkStage (StageVar (BVar 0)) 2)) =
  Some (cell_apply Term boundary_demo_U |>> univ (mkStage (Ordinal 1) 5)).
Proof. reflexivity. Qed.

Example boundary_capture_avoidance :
  boundary_apply (free_change Term (fun _ => InsertImage (var (BVar 0))))
    (cell_term Lambda boundary_demo_U |>> var (FVar d0)) =
  Some (cell_term Lambda boundary_demo_U |>> var (BVar 1)).
Proof. reflexivity. Qed.

Example boundary_binder_protected :
  boundary_apply (local_change Term (fun _ => InsertImage (var (BVar 1))))
    (cell_term Lambda boundary_demo_U |>>
       cell_apply Term (var (BVar 1)) |>> var (BVar 0)) =
  Some (cell_term Lambda boundary_demo_U |>>
       cell_apply Term (var (BVar 2)) |>> var (BVar 0)).
Proof. reflexivity. Qed.

Example boundary_seal_partial :
  boundary_apply demo_both
    (cell_seal (Some (true,true)) |>>
       cell_term Lambda (univ (mkStage (StageVar (BVar 0)) 2)) |>> var (BVar 0)) =
  Some (cell_seal (Some (true,true)) |>>
       cell_term Lambda (univ (mkStage (Ordinal 1) 5)) |>> var (BVar 0)).
Proof. reflexivity. Qed.

Example boundary_reject_entrance :
  boundary_unlift Term 0 (var (BVar 0)) = None.
Proof. reflexivity. Qed.

(** * Chronological scope paths, prefix scoping, and context actions.

    The action of a path records exactly its surviving incoming scope and
    its number of locally introduced binders.  All equality laws about
    actions are pointwise; functional extensionality is not assumed. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Section Actions.
Context {A : Type}.
Fixpoint path_action (p : list (ScopeAction A)) : ScopeAction A :=
  match p with [] => identity_action
  | f::rest => compose_action (path_action rest) f end.
Definition run_actions (p : list (ScopeAction A)) (x : A -> nat) : A -> nat :=
  fold_left (fun d f => run_action f d) p x.

Theorem path_action_run p x a :
  run_action (path_action p) x a = run_actions p x a.
Proof.
 revert x; induction p as [|f p IH]; intro x; cbn [path_action run_actions fold_left].
 - apply run_identity.
 - rewrite run_compose; apply IH.
Qed.

Lemma run_actions_ext p x y : (forall a, x a=y a) -> forall a, run_actions p x a=run_actions p y a.
Proof. revert x y; induction p as [|f p IH]; intros x y E a; [apply E|].
 cbn [run_actions fold_left]. apply IH. intro b; unfold run_action; now rewrite E.
Qed.

Theorem path_action_append p q x a :
  run_action (path_action (p++q)) x a =
  run_action (compose_action (path_action q) (path_action p)) x a.
Proof.
 rewrite path_action_run,run_compose,path_action_run.
 unfold run_actions at 1. rewrite fold_left_app.
 apply run_actions_ext; intro b; symmetry; apply path_action_run.
Qed.

Lemma path_keep p a :
 keep (path_action p) a = forallb (fun f=>keep f a) p.
Proof.
 induction p as [|f p IH]; cbn [path_action identity_action compose_action keep forallb].
 - reflexivity.
 - rewrite IH,andb_comm; reflexivity.
Qed.

Lemma path_increment_snoc p f a :
 increment (path_action (p++[f])) a =
 increment f a + bit (keep f a) * increment (path_action p) a.
Proof.
 pose proof (path_action_append p [f] (fun _=>0) a) as E.
 rewrite run_compose in E. unfold run_action in E.
 cbn [path_action identity_action compose_action keep increment] in E.
 simpl in E; rewrite !Nat.mul_0_r,!Nat.add_0_l in E.
 lia.
Qed.

Lemma path_keep_snoc p f a :
 keep (path_action (p++[f])) a = keep (path_action p) a && keep f a.
Proof. rewrite !path_keep,forallb_app; cbn [forallb]; now rewrite andb_true_r. Qed.

Definition ActionPointwise (f g : ScopeAction A) :=
 forall x a, run_action f x a=run_action g x a.
Theorem action_pointwise_fields f g :
 ActionPointwise f g <->
 (forall a, keep f a=keep g a) /\ (forall a, increment f a=increment g a).
Proof.
 split.
 - intro H.
   assert (E : forall a, increment f a=increment g a).
   { intro a; specialize (H (fun _=>0) a). unfold run_action in H; lia. }
   split; [|exact E]. intro a.
   specialize (H (fun _=>1) a). specialize (E a). unfold run_action in H.
   destruct (keep f a),(keep g a); simpl in *; try reflexivity; lia.
 - intros [Hk Hi] x a. unfold run_action. now rewrite Hk,Hi.
Qed.
Corollary path_action_append_fields p q :
 (forall a, keep (path_action (p++q)) a =
            keep (compose_action (path_action q) (path_action p)) a) /\
 (forall a, increment (path_action (p++q)) a =
            increment (compose_action (path_action q) (path_action p)) a).
Proof. apply action_pointwise_fields. exact (path_action_append p q). Qed.
End Actions.

(** A branch edge at a cell does not enter the cell's continuation scope. *)
Inductive ScopeEdge := ContinueEdge (s : Shape) | BranchEdge (s : Shape).
Definition edge_action e : ScopeAction ScopeAxis :=
 match e with ContinueEdge s=>shape_action s | BranchEdge _=>identity_action end.
Definition edge_path_action p := path_action (map edge_action p).
Definition shape_path_action p := path_action (map shape_action p).
Definition prefix_action (p:list (Cell tm)) := shape_path_action (map shape p).
Definition prefix_depth (p:list (Cell tm)) (x:Depth) : Depth :=
 fold_left (fun d c=>run_action (shape_action (shape c)) d) p x.

Lemma prefix_action_run p x a :
 run_action (prefix_action p) x a=prefix_depth p x a.
Proof.
 unfold prefix_action,shape_path_action. rewrite path_action_run,map_map.
 unfold run_actions,prefix_depth.
 revert x; induction p as [|c p IH]; intros x; cbn; auto.
Qed.
Lemma edge_path_append p q x a :
 run_action (edge_path_action (p++q)) x a =
 run_action (edge_path_action q) (run_action (edge_path_action p) x) a.
Proof. unfold edge_path_action; rewrite map_app,path_action_append,run_compose; reflexivity. Qed.

Fixpoint prepend_prefix (p:list (Cell tm)) (M:tm) : tm :=
 match p with []=>M | c::rest=> c |>> prepend_prefix rest M end.
Fixpoint prefix_ok (p:list (Cell tm)) (x:Depth) : bool :=
 match p with []=>true | c::rest=>
  arity_ok (shape c) (length (args c)) &&
  forallb (scoped (argument_sort (shape c)) x) (args c) &&
  prefix_ok rest (run_action (shape_action (shape c)) x)
 end.
Theorem scoped_prefix p x M :
 scoped Term x (prepend_prefix p M) =
 prefix_ok p x && scoped Term (prefix_depth p x) M.
Proof.
 revert x; induction p as [|c p IH]; intros x; cbn [prepend_prefix prefix_ok prefix_depth fold_left].
 - reflexivity.
 - rewrite scoped_prepend,IH. destruct (arity_ok (shape c) (length (args c))),
   (forallb (scoped (argument_sort (shape c)) x) (args c)),
   (prefix_ok p (run_action (shape_action (shape c)) x)); reflexivity.
Qed.
Corollary scoped_prefix_continuation p x M :
 scoped Term x (prepend_prefix p M)=true -> scoped Term (prefix_depth p x) M=true.
Proof. rewrite scoped_prefix; now intros H; apply andb_true_iff in H. Qed.

(** Local references after a path are either new binder slots, incoming
    references shifted by the surviving local additions, or out of scope.
    Introduced j denotes slot j (newest surviving binder first); a separate
    stack below identifies these slots with positions in the path. *)
Inductive LocalOrigin :=
| Introduced (slot:nat)
| Inherited (index:nat)
| OutOfScope.
Definition local_origin (f:ScopeAction ScopeAxis) a depth i : LocalOrigin :=
 let d := increment f (Local a) in
 if i <? d then Introduced i
 else if keep f (Local a) && (i-d <? depth) then Inherited (i-d)
 else OutOfScope.

Theorem local_origin_introduced f a depth i j :
 local_origin f a depth i=Introduced j <->
 i=j /\ i<increment f (Local a).
Proof.
 unfold local_origin. destruct (i <? increment f (Local a)) eqn:E.
 - apply Nat.ltb_lt in E; split; intros H; [inversion H; subst; lia|destruct H as [-> _]; reflexivity].
 - apply Nat.ltb_ge in E. destruct (keep f (Local a) && (i-increment f (Local a) <? depth)); split; intros H; [discriminate|lia|discriminate|lia].
Qed.
Theorem local_origin_inherited f a depth i j :
 local_origin f a depth i=Inherited j <->
 keep f (Local a)=true /\ i=increment f (Local a)+j /\ j<depth.
Proof.
 unfold local_origin. destruct (i <? increment f (Local a)) eqn:E.
 - apply Nat.ltb_lt in E; split; intros H; [discriminate|lia].
 - apply Nat.ltb_ge in E. destruct (keep f (Local a)) eqn:Ef; cbn [andb].
   + destruct (i-increment f (Local a) <? depth) eqn:Et.
     * apply Nat.ltb_lt in Et. split; intros H.
       -- injection H as H; subst j; repeat split; auto; lia.
       -- destruct H as [_ [H1 H2]]. f_equal; lia.
     * apply Nat.ltb_ge in Et. split; intros H; [discriminate|lia].
   + split; intros H; [discriminate|destruct H as [H _]; discriminate].
Qed.
Theorem local_origin_out_of_scope f a depth i :
 local_origin f a depth i=OutOfScope <->
 bit (keep f (Local a))*depth+increment f (Local a)<=i.
Proof.
 unfold local_origin. destruct (i <? increment f (Local a)) eqn:E.
 - apply Nat.ltb_lt in E. split; intros H; [discriminate|lia].
 - apply Nat.ltb_ge in E.
   destruct (keep f (Local a)); cbn [bit andb].
   + destruct (i-increment f (Local a) <? depth) eqn:Et.
     * apply Nat.ltb_lt in Et. split; intros H; [discriminate|lia].
     * apply Nat.ltb_ge in Et. split; intros H; [lia|reflexivity].
   + split; intros H; [lia|reflexivity].
Qed.
Corollary local_origin_scoped f a x i :
 ref_scoped a (run_action f x) (BVar i)=true <->
 local_origin f a (x (Local a)) i<>OutOfScope.
Proof.
 cbn [ref_scoped]. rewrite Nat.ltb_lt. unfold not. rewrite local_origin_out_of_scope. unfold run_action; lia.
Qed.

(** Surviving introduced binder positions along a scope edge path. Branch
    edges are identity transitions, and a later seal clears the blocked axis. *)
Definition binder_stack_step a (edge:ScopeEdge) (pos:nat) (xs:list nat) :=
 let f:=edge_action edge in
 let kept:=if keep f (Local a) then xs else [] in
 if increment f (Local a)=?1 then pos::kept else kept.
Fixpoint binder_stack a (p:list ScopeEdge) (pos:nat) (xs:list nat) : list nat :=
 match p with []=>xs | e::rest=>binder_stack a rest (S pos) (binder_stack_step a e pos xs) end.
Definition surviving_binder_positions a p := binder_stack a p 0 [].

Lemma edge_increment_small e a : increment (edge_action e) (Local a)<=1.
Proof.
 destruct e as [s|s]; [destruct s as [mode|b r|ax]|]; try destruct b; destruct a; simpl; lia.
Qed.
Lemma binder_stack_step_length a e pos xs :
 length (binder_stack_step a e pos xs)=
 bit (keep (edge_action e) (Local a))*length xs+increment (edge_action e) (Local a).
Proof.
 unfold binder_stack_step. pose proof (edge_increment_small e a) as H.
 destruct (keep (edge_action e) (Local a)),(increment (edge_action e) (Local a)=?1) eqn:E;
 cbn [bit length] in *; apply Nat.eqb_eq in E || apply Nat.eqb_neq in E; lia.
Qed.
Theorem binder_stack_length a p pos xs :
 length (binder_stack a p pos xs)=
 run_action (edge_path_action p) (fun _=>length xs) (Local a).
Proof.
 revert pos xs; induction p as [|e p IH]; intros pos xs.
 - cbn [binder_stack edge_path_action map path_action]; rewrite run_identity; reflexivity.
 - cbn [binder_stack edge_path_action map path_action].
   rewrite IH,run_compose,binder_stack_step_length. unfold run_action.
   reflexivity.
Qed.
Corollary surviving_binder_count a p :
 length (surviving_binder_positions a p)=increment (edge_path_action p) (Local a).
Proof. unfold surviving_binder_positions; rewrite binder_stack_length; unfold run_action; simpl; lia. Qed.
Theorem introduced_slot_has_position a p depth i j :
 local_origin (edge_path_action p) a depth i=Introduced j ->
 exists pos, nth_error (surviving_binder_positions a p) j=Some pos.
Proof.
 intro H; apply local_origin_introduced in H as [<- Hi].
 rewrite <- surviving_binder_count in Hi.
 destruct (nth_error (surviving_binder_positions a p) i) eqn:E; [eauto|].
 apply nth_error_None in E; lia.
Qed.

(** Context-only projection and extension laws.  They do not assert that
    the corresponding term cells commute or can be erased without checking. *)
Lemma project_local_stage_keep m D C :
 seal_mask m (Local Stage)=true ->
 project_ctx (Seal m) (push_local (StageDomain D) C) =
 push_local (StageDomain D) (project_ctx (Seal m) C).
Proof. destruct m as [[s t]|]; [destruct s,t|]; try discriminate; reflexivity. Qed.
Lemma project_local_stage_drop m D C :
 seal_mask m (Local Stage)=false ->
 project_ctx (Seal m) (push_local (StageDomain D) C) =
 project_ctx (Seal m) C.
Proof. destruct m as [[s t]|]; [destruct s,t|]; try discriminate; reflexivity. Qed.
Lemma project_local_term_drop m A C :
 project_ctx (Seal m) (push_local (TermDomain A) C) = project_ctx (Seal m) C.
Proof. destruct m as [[s t]|]; [destruct s,t|]; reflexivity. Qed.
Theorem project_local_domain m d C :
 project_ctx (Seal m) (push_local d C) =
 if seal_mask m (Local (domain_axis d))
 then push_local d (project_ctx (Seal m) C)
 else project_ctx (Seal m) C.
Proof.
 destruct d as [D|A]; cbn [domain_axis].
 - destruct (seal_mask m (Local Stage)) eqn:E; [apply project_local_stage_keep|apply project_local_stage_drop]; exact E.
 - rewrite seal_mask_proper; apply project_local_term_drop.
Qed.

Lemma project_free_domain m d C :
 project_ctx (Seal m) (push_free d C) =
 if seal_mask m (Free (domain_axis d))
 then push_free d (project_ctx (Seal m) C)
 else project_ctx (Seal m) C.
Proof. destruct m as [[s t]|],d; try destruct s,t; reflexivity. Qed.
Lemma project_padding m rs rt C :
 project_ctx (Seal m) (pad_ctx rs rt C) =
 pad_ctx (if seal_mask m (Free Stage) then rs else 0)
         (if seal_mask m (Free Term) then rt else 0)
         (project_ctx (Seal m) C).
Proof. destruct m as [[s t]|]; try destruct s,t; reflexivity. Qed.

Inductive ContextEdge :=
| ExtendEdge (d : Domain)
| ProjectEdge (m : SealMode)
| UnchangedEdge.
Definition context_edge_action e : ScopeAction ScopeAxis :=
 match e with ExtendEdge d=>shape_action (shape (domain_cell Pi d))
 | ProjectEdge m=>shape_action (Seal m) | UnchangedEdge=>identity_action end.
Definition run_context_edge e C :=
 match e with ExtendEdge d=>push_local d C | ProjectEdge m=>project_ctx (Seal m) C
 | UnchangedEdge=>C end.
Definition context_path p C := fold_left (fun C e=>run_context_edge e C) p C.
Definition context_path_action p := path_action (map context_edge_action p).
Lemma context_edge_depth e C a :
 cdepth (run_context_edge e C) a = run_action (context_edge_action e) (cdepth C) a.
Proof.
 destruct e; simpl; [symmetry; apply depth_push_local|symmetry; apply depth_seal|symmetry; apply run_identity].
Qed.
Theorem context_path_depth p C a :
 cdepth (context_path p C) a = run_action (context_path_action p) (cdepth C) a.
Proof.
 revert C a; induction p as [|e p IH]; intros C a.
 - cbn [context_path fold_left context_path_action map path_action]; rewrite run_identity; reflexivity.
 - cbn [context_path fold_left context_path_action map path_action].
   rewrite IH,run_compose. unfold run_action. now rewrite context_edge_depth.
Qed.

Lemma binder_stack_step_member a e pos xs j :
 In j (binder_stack_step a e pos xs) <->
 (j=pos /\ increment (edge_action e) (Local a)=1) \/
 (In j xs /\ keep (edge_action e) (Local a)=true).
Proof.
 unfold binder_stack_step. destruct (keep (edge_action e) (Local a)) eqn:K,
    (increment (edge_action e) (Local a)=?1) eqn:I.
 all: simpl.
 - apply Nat.eqb_eq in I; intuition congruence.
 - apply Nat.eqb_neq in I; intuition congruence.
 - apply Nat.eqb_eq in I; intuition congruence.
 - apply Nat.eqb_neq in I; intuition congruence.
Qed.
Lemma edge_path_keep_cons e p a :
 keep (edge_path_action (e::p)) a =
 keep (edge_path_action p) a && keep (edge_action e) a.
Proof. reflexivity. Qed.

(** A surviving binder tag really is an introducing edge at that position,
    and all edges after it retain the corresponding local axis. Conversely
    every such position survives. *)
Theorem binder_stack_origin a p pos xs j :
 In j (binder_stack a p pos xs) <->
 (In j xs /\ keep (edge_path_action p) (Local a)=true) \/
 (exists pre e post, p=pre++e::post /\ j=pos+length pre /\
  increment (edge_action e) (Local a)=1 /\
  keep (edge_path_action post) (Local a)=true).
Proof.
 revert pos xs; induction p as [|e p IH]; intros pos xs.
 - cbn [binder_stack edge_path_action map path_action identity_action keep].
   split; [auto|intros [[H _]|[pre [e [post [H _]]]]]; [exact H|destruct pre; discriminate]].
 - cbn [binder_stack]. rewrite IH.
   rewrite binder_stack_step_member,edge_path_keep_cons,andb_true_iff.
   split.
   + intros [[Hstep Hrest]|[pre [ed [post [Hp [Hj [Hincr Hrest]]]]]]]; [destruct Hstep as [[Hj Hincr]|[Hj Hkeep]]|].
     * right. exists [],e,p; simpl; repeat split; auto; lia.
     * left; tauto.
     * right. exists (e::pre),ed,post. simpl. repeat split; auto; [now rewrite Hp|lia].
   + intros [[Hj [Hrest Hkeep]]|[pre [ed [post [Hp [Hj [Hincr Hrest]]]]]]].
     * left; tauto.
     * destruct pre as [|h pre].
       -- cbn in Hp,Hj; inversion Hp; subst; left; split; [left; split; [lia|exact Hincr]|exact Hrest].
       -- cbn in Hp,Hj. inversion Hp; subst.
          right. exists pre,ed,post; repeat split; auto; lia.
Qed.
Corollary introduced_slot_position_origin a p depth i j :
 local_origin (edge_path_action p) a depth i=Introduced j ->
 exists pos pre e post,
 nth_error (surviving_binder_positions a p) j=Some pos /\
 p=pre++e::post /\ pos=length pre /\
 increment (edge_action e) (Local a)=1 /\
 keep (edge_path_action post) (Local a)=true.
Proof.
 intro H. destruct (introduced_slot_has_position _ _ _ _ _ H) as [pos Hpos].
 pose proof (nth_error_In _ _ Hpos) as Hin.
 unfold surviving_binder_positions in Hin. apply binder_stack_origin in Hin.
 destruct Hin as [[Hin _]|[pre [e [post [Hp [Hpos' [Hi Hk]]]]]]].
 - contradiction.
 - exists pos,pre,e,post; repeat split; auto.
Qed.


(** The executable boundary editor and the bounded origin judgement agree
    whenever the recovered index lies in the incoming context. *)
Theorem boundary_origin_exact f a depth i j :
  local_origin f a depth i=Inherited j <->
  entrance f a (BVar i)=Some (BVar j) /\ j<depth.
Proof.
  rewrite local_origin_inherited. unfold entrance.
  destruct (keep f (Local a)) eqn:K; cbn [andb].
  - destruct (increment f (Local a) <=? i)%nat eqn:E;
    [apply Nat.leb_le in E|apply Nat.leb_gt in E].
    + split.
      * intros [_ [Hi Hj]]. split; [f_equal; f_equal; lia|exact Hj].
      * intros [H Hj]; injection H as H; repeat split; auto; lia.
    + split; [lia|intros [H _]; discriminate].
  - split; intros H; destruct H as [H _]; discriminate.
Qed.
