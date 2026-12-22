From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceStrongNormalization.
Module S := Surface.

Definition up_ren (r : nat -> nat) (i : nat) := match i with 0 => 0 | Datatypes.S j => Datatypes.S (r j) end.
Fixpoint rename (r : nat -> nat) (t : S.Expr) : S.Expr :=
  match t with
  | S.Var i => S.Var (r i)
  | S.TypeAt i => S.TypeAt i
  | S.Lam A M => S.Lam (rename r A) (rename (up_ren r) M)
  | S.Pi A B => S.Pi (rename r A) (rename (up_ren r) B)
  | S.App F P => S.App (rename r F) (rename r P)
  end.
Definition up_sub (rho : nat -> S.Expr) (i : nat) :=
  match i with 0 => S.Var 0 | Datatypes.S j => rename Datatypes.S (rho j) end.
Fixpoint subst_all (rho : nat -> S.Expr) (t : S.Expr) : S.Expr :=
  match t with
  | S.Var i => rho i
  | S.TypeAt i => S.TypeAt i
  | S.Lam A M => S.Lam (subst_all rho A) (subst_all (up_sub rho) M)
  | S.Pi A B => S.Pi (subst_all rho A) (subst_all (up_sub rho) B)
  | S.App F P => S.App (subst_all rho F) (subst_all rho P)
  end.
Definition cons_sub (p : S.Expr) (rho : nat -> S.Expr) i := match i with 0 => p | Datatypes.S j => rho j end.

Lemma rename_ext t r s : (forall i, r i = s i) -> rename r t = rename s t.
Proof.
  revert r s; induction t; intros r s H; simpl; try solve [f_equal; auto].
  all: f_equal; eauto; apply IHt2; intros [|i]; simpl; congruence.
Qed.
Lemma subst_ext t rho tau : (forall i, rho i = tau i) -> subst_all rho t = subst_all tau t.
Proof.
  revert rho tau; induction t; intros rho tau H; simpl; try solve [f_equal; auto].
  all: try solve [apply H]; f_equal; eauto; apply IHt2; intros [|i]; simpl; congruence.
Qed.
Lemma rename_id t : rename (fun i => i) t = t.
Proof.
  induction t; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite <- IHt2 at 2; apply rename_ext; intros [|i]; reflexivity.
Qed.
Lemma subst_id t : subst_all S.Var t = t.
Proof.
  induction t; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite <- IHt2 at 2; apply subst_ext; intros [|i]; reflexivity.
Qed.
Lemma rename_comp t r s : rename r (rename s t) = rename (fun i => r (s i)) t.
Proof.
  revert r s; induction t; intros r s; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite IHt2; apply rename_ext; intros [|i]; reflexivity.
Qed.
Lemma rename_lift t : forall a k,
  rename (fun i => if k <=? i then i+a else i) t = S.lift a k t.
Proof.
  induction t; intros a k; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite <- IHt2; apply rename_ext; intros [|i]; simpl; [reflexivity|destruct (k <=? i); reflexivity].
Qed.
Lemma rename_shift t : rename Datatypes.S t = S.lift 1 0 t.
Proof. rewrite <- rename_lift; apply rename_ext; intros i; simpl; lia. Qed.

Lemma subst_rename t rho r :
  subst_all rho (rename r t) = subst_all (fun i => rho (r i)) t.
Proof.
  revert rho r; induction t; intros rho r; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite IHt2; apply subst_ext; intros [|i]; reflexivity.
Qed.
Lemma rename_subst t r rho :
  rename r (subst_all rho t) = subst_all (fun i => rename r (rho i)) t.
Proof.
  revert r rho; induction t; intros r rho; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite IHt2; apply subst_ext; intros [|i]; simpl; [reflexivity|rewrite !rename_comp; reflexivity].
Qed.
Lemma subst_comp t rho tau :
  subst_all tau (subst_all rho t) = subst_all (fun i => subst_all tau (rho i)) t.
Proof.
  revert rho tau; induction t; intros rho tau; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite IHt2; apply subst_ext; intros [|i]; simpl; [reflexivity|rewrite subst_rename,rename_subst; apply subst_ext; intro j; reflexivity].
Qed.

Definition single_sub p c i :=
  if i <? c then S.Var i
  else if i =? c then S.lift c 0 p
  else S.Var (i-1).
Lemma single_sub_up p c i : up_sub (single_sub p c) i = single_sub p (Datatypes.S c) i.
Proof.
  destruct i as [|i]; [reflexivity|].
  cbn [up_sub]; unfold single_sub.
  destruct (i <? c) eqn:E.
  - assert (E' : (Datatypes.S i <? Datatypes.S c) = true) by (apply Nat.ltb_lt; apply Nat.ltb_lt in E; lia).
    rewrite E'; reflexivity.
  - assert (E' : (Datatypes.S i <? Datatypes.S c) = false) by (apply Nat.ltb_ge; apply Nat.ltb_ge in E; lia).
    rewrite E'; change (Datatypes.S i =? Datatypes.S c) with (i =? c).
    destruct (i =? c) eqn:F.
    + rewrite rename_shift. rewrite S.lift_same_cutoff. f_equal; lia.
    + apply Nat.ltb_ge in E; apply Nat.eqb_neq in F; simpl; f_equal; lia.
Qed.
Theorem subst_single p t : forall c, subst_all (single_sub p c) t = S.sub p c t.
Proof.
  induction t; intros c; simpl; try solve [f_equal; auto].
  all: f_equal; auto; rewrite <- IHt2; apply subst_ext; apply single_sub_up.
Qed.
Lemma local_lift_zero t k : S.lift 0 k t = t.
Proof. revert k; induction t; intro k; simpl; try solve [f_equal; auto]. destruct (k <=? i); [now rewrite Nat.add_0_r|reflexivity]. Qed.
Lemma single_sub_zero p i :
  single_sub p 0 i = cons_sub p S.Var i.
Proof. destruct i; unfold single_sub,cons_sub; simpl; rewrite ?local_lift_zero,?Nat.sub_0_r; reflexivity. Qed.

Theorem subst_beta_comm rho p t :
 subst_all rho (S.sub p 0 t) =
 S.sub (subst_all rho p) 0 (subst_all (up_sub rho) t).
Proof.
  rewrite <- !subst_single, !subst_comp; apply subst_ext; intros [|i]; rewrite !single_sub_zero; cbn [cons_sub up_sub subst_all].
  - now rewrite single_sub_zero.
  - rewrite subst_rename; symmetry; transitivity (subst_all S.Var (rho i)); [apply subst_ext; intro j; now rewrite single_sub_zero|apply subst_id].
Qed.
Theorem subst_cons_open rho p t :
  subst_all (cons_sub p rho) t = S.sub p 0 (subst_all (up_sub rho) t).
Proof.
  rewrite <- subst_single, subst_comp; apply subst_ext; intros [|i]; cbn [cons_sub up_sub subst_all].
  - now rewrite single_sub_zero.
  - rewrite subst_rename; symmetry; transitivity (subst_all S.Var (rho i)); [apply subst_ext; intro j; now rewrite single_sub_zero|apply subst_id].
Qed.
Lemma subst_lift_skip_open rho p t :
  subst_all (cons_sub p rho) (S.lift 1 0 t) = subst_all rho t.
Proof. rewrite <- rename_shift,subst_rename; reflexivity. Qed.
Theorem subst_preserves_beta1 M N :
  Beta1 M N -> forall rho, Beta1 (subst_all rho M) (subst_all rho N).
Proof.
  induction 1; intro rho.
  - simpl; rewrite subst_beta_comm; apply beta_root.
  - destruct f as [[] A|[] B|P|F]; simpl.
    + exact (beta_frame (S.BindBody S.LambdaRole (subst_all rho A)) _ _ (IHBeta1 (up_sub rho))).
    + exact (beta_frame (S.BindBody S.PiRole (subst_all rho A)) _ _ (IHBeta1 (up_sub rho))).
    + exact (beta_frame (S.BindDomain S.LambdaRole (subst_all (up_sub rho) B)) _ _ (IHBeta1 rho)).
    + exact (beta_frame (S.BindDomain S.PiRole (subst_all (up_sub rho) B)) _ _ (IHBeta1 rho)).
    + exact (beta_frame (S.AppFun (subst_all rho P)) _ _ (IHBeta1 rho)).
    + exact (beta_frame (S.AppArg (subst_all rho F)) _ _ (IHBeta1 rho)).
Qed.
Theorem sn_substitution_reflect rho t : SN (subst_all rho t) -> SN t.
Proof. intro H; eapply (sn_preimage (subst_all rho)); [intros; now apply subst_preserves_beta1|exact H|reflexivity]. Qed.
Theorem sn_single_sub_reflect p t c : SN (S.sub p c t) -> SN t.
Proof. rewrite <- subst_single; apply sn_substitution_reflect. Qed.

