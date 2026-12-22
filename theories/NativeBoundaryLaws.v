(** Algebraic laws of boundary edits. Raw equality includes malformed tapes;
    checking and scope preservation are separate issues. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary.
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
