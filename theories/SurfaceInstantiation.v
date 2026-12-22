(** * Simultaneous instantiation by closed terms for logical relations.
    Local binders are protected by [cutoff]. Images are not lifted because
    the intended environments consist of closed terms. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT.
Import ListNotations.
Module S := Surface.

Fixpoint instantiate (rho : list S.Expr) (cutoff : nat) (t : S.Expr) : S.Expr :=
  match t with
  | S.Var i =>
      if i <? cutoff then S.Var i
      else match nth_error rho (i-cutoff) with
           | Some p => p
           | None => S.Var (i-length rho)
           end
  | S.TypeAt i => S.TypeAt i
  | S.Lam A M => S.Lam (instantiate rho cutoff A) (instantiate rho (Datatypes.S cutoff) M)
  | S.Pi A B => S.Pi (instantiate rho cutoff A) (instantiate rho (Datatypes.S cutoff) B)
  | S.App F P => S.App (instantiate rho cutoff F) (instantiate rho cutoff P)
  end.
Definition ClosedEnv (rho : list S.Expr) := Forall (S.Scoped 0) rho.

Lemma source_scope_mono t : forall n m, n <= m -> S.Scoped n t -> S.Scoped m t.
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2]; intros n m Hle H; unfold S.Scoped in *; simpl in *.
  - apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
  - reflexivity.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [exact (IHt1 n m Hle HA)|apply (IHt2 (Datatypes.S n) (Datatypes.S m)); [lia|exact HM]].
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [exact (IHt1 n m Hle HA)|apply (IHt2 (Datatypes.S n) (Datatypes.S m)); [lia|exact HM]].
  - apply andb_true_iff in H as [HF HP]; apply andb_true_iff; split; [exact (IHt1 n m Hle HF)|exact (IHt2 n m Hle HP)].
Qed.

Lemma source_lift_outside_scope t :
  forall n k amount, S.Scoped n t -> n <= k -> S.lift amount k t = t.
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2]; intros n k amount H Hle; unfold S.Scoped in H; simpl in *;
    try reflexivity.
  - apply Nat.ltb_lt in H. assert (E : (k <=? i) = false) by (apply Nat.leb_gt; lia).
    now rewrite E.
  - apply andb_true_iff in H as [HA HM]; f_equal; [eapply IHt1; [exact HA|exact Hle]|eapply IHt2; [exact HM|lia]].
  - apply andb_true_iff in H as [HA HM]; f_equal; [eapply IHt1; [exact HA|exact Hle]|eapply IHt2; [exact HM|lia]].
  - apply andb_true_iff in H as [HF HP]; f_equal; eauto.
Qed.

Lemma source_sub_outside_scope t :
  forall n k p, S.Scoped n t -> n <= k -> S.sub p k t = t.
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2]; intros n k p H Hle; unfold S.Scoped in H; simpl in *;
    try reflexivity.
  - apply Nat.ltb_lt in H. assert (E : (i <? k) = true) by (apply Nat.ltb_lt; lia).
    now rewrite E.
  - apply andb_true_iff in H as [HA HM]; f_equal; [eapply IHt1; [exact HA|exact Hle]|eapply IHt2; [exact HM|lia]].
  - apply andb_true_iff in H as [HA HM]; f_equal; [eapply IHt1; [exact HA|exact Hle]|eapply IHt2; [exact HM|lia]].
  - apply andb_true_iff in H as [HF HP]; f_equal; eauto.
Qed.

Lemma env_nth_closed rho i p : ClosedEnv rho -> nth_error rho i = Some p -> S.Scoped 0 p.
Proof.
  intros H E. eapply Forall_forall; [exact H|eapply nth_error_In; exact E].
Qed.

Theorem instantiate_scoped rho t : forall k,
  ClosedEnv rho -> S.Scoped (k+length rho) t -> S.Scoped k (instantiate rho k t).
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2]; intros k Hr Hs; unfold S.Scoped in *; simpl in *.
  - destruct (i <? k) eqn:E; [exact E|].
    destruct (nth_error rho (i-k)) eqn:Hp.
    + eapply (source_scope_mono e 0 k); [lia|eapply env_nth_closed; eauto].
    + apply Nat.ltb_lt in Hs; apply Nat.ltb_ge in E; apply nth_error_None in Hp; lia.
  - reflexivity.
  - apply andb_true_iff in Hs as [HA HM]; apply andb_true_iff; split; eauto.
  - apply andb_true_iff in Hs as [HA HM]; apply andb_true_iff; split; eauto.
  - apply andb_true_iff in Hs as [HF HP]; apply andb_true_iff; split; eauto.
Qed.

Theorem instantiate_cons rho p t : forall k,
  ClosedEnv rho -> S.Scoped 0 p ->
  instantiate (p::rho) k t = S.sub p k (instantiate rho (Datatypes.S k) t).
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2]; intros k Hr Hp; simpl; try solve [f_equal; eauto].
  destruct (i <? k) eqn:E.
  - apply Nat.ltb_lt in E. assert (E' : (i <? Datatypes.S k) = true) by (apply Nat.ltb_lt; lia).
    rewrite E'; cbn [S.sub]; rewrite (proj2 (Nat.ltb_lt i k) E); reflexivity.
  - apply Nat.ltb_ge in E. destruct (Nat.eq_dec i k) as [->|Hneq].
    + replace (k-k) with 0 by lia. simpl.
      assert (EE : (k <? Datatypes.S k) = true) by (apply Nat.ltb_lt; lia). rewrite EE; cbn [S.sub].
      rewrite Nat.ltb_irrefl, Nat.eqb_refl. symmetry.
      eapply source_lift_outside_scope; eauto; lia.
    + assert (Hs : (i <? Datatypes.S k) = false) by (apply Nat.ltb_ge; lia).
      rewrite Hs. assert (Esub : i-k = Datatypes.S (i-Datatypes.S k)) by lia.
      rewrite Esub; simpl.
      destruct (nth_error rho (i-Datatypes.S k)) eqn:Eq.
      * symmetry. eapply source_sub_outside_scope; [eapply env_nth_closed; eauto|lia].
      * apply nth_error_None in Eq. simpl.
        assert (E1 : (i - length rho <? k) = false) by (apply Nat.ltb_ge; lia).
        assert (E2 : (i - length rho =? k) = false) by (apply Nat.eqb_neq; lia).
        rewrite E1,E2. f_equal; lia.
Qed.

Lemma nth_error_skipn_native {A : Type} (rho : list A) a i :
  nth_error (skipn a rho) i = nth_error rho (a+i).
Proof.
  revert rho i; induction a; intros rho i; simpl; [reflexivity|].
  destruct rho; simpl; [destruct i; reflexivity|apply IHa].
Qed.

Theorem instantiate_lift_skip rho t : forall k a,
  a <= length rho ->
  instantiate rho k (S.lift a k t) = instantiate (skipn a rho) k t.
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2]; intros k a Ha; simpl; try solve [f_equal; eauto].
  destruct (k <=? i) eqn:E.
  - apply Nat.leb_le in E.
    assert (E1 : (i+a <? k) = false) by (apply Nat.ltb_ge; lia).
    assert (E2 : (i <? k) = false) by (apply Nat.ltb_ge; lia).
    simpl; rewrite E1,E2,nth_error_skipn_native.
    replace (i+a-k) with (a+(i-k)) by lia.
    destruct (nth_error rho (a+(i-k))); auto. f_equal. rewrite length_skipn; lia.
  - apply Nat.leb_gt in E. simpl.
    assert (E' : (i <? k) = true) by (apply Nat.ltb_lt; lia). now rewrite E'.
Qed.

Theorem instantiate_lookup rho G i A :
  length rho = length G -> S.lookup G i = Some A ->
  exists D, nth_error G i = Some D /\
    instantiate rho 0 A = instantiate (skipn (Datatypes.S i) rho) 0 D.
Proof.
  intros E H; rewrite S.lookup_nth in H.
  destruct (nth_error G i) as [D|] eqn:HD; [|discriminate].
  inversion H; subst A.
  exists D; split; [reflexivity|].
  apply instantiate_lift_skip. 
  assert (Hi : i < length G).
  { apply nth_error_Some; rewrite HD; discriminate. }
  lia.
Qed.

Lemma instantiate_lift_comm rho t : forall k a,
  ClosedEnv rho ->
  instantiate rho (a+k) (S.lift a k t) =
    S.lift a k (instantiate rho k t).
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2];
    intros k a Hr; simpl; try reflexivity.
  - destruct (k <=? i) eqn:E.
    + apply Nat.leb_le in E.
      assert (E1 : (i+a <? a+k) = false) by (apply Nat.ltb_ge; lia).
      assert (E2 : (i <? k) = false) by (apply Nat.ltb_ge; lia).
      simpl; rewrite E1,E2. replace (i+a-(a+k)) with (i-k) by lia.
      destruct (nth_error rho (i-k)) as [p|] eqn:Hp.
      * symmetry. eapply source_lift_outside_scope; [eapply env_nth_closed; eauto|lia].
      * apply nth_error_None in Hp. simpl.
        assert (EL : (k <=? i-length rho) = true) by (apply Nat.leb_le; lia).
        rewrite EL; f_equal; lia.
    + apply Nat.leb_gt in E. simpl.
      assert (E1 : (i <? a+k) = true) by (apply Nat.ltb_lt; lia).
      assert (E2 : (i <? k) = true) by (apply Nat.ltb_lt; lia).
      rewrite E1,E2; simpl.
      assert (EL : (k <=? i) = false) by (apply Nat.leb_gt; lia).
      now rewrite EL.
  - f_equal; [now apply IHt1|rewrite <- Nat.add_succ_r; now apply IHt2].
  - f_equal; [now apply IHt1|rewrite <- Nat.add_succ_r; now apply IHt2].
  - f_equal; auto.
Qed.

Lemma instantiate_lift_closed rho p k :
  ClosedEnv rho -> S.Scoped (length rho) p ->
  instantiate rho k (S.lift k 0 p) = instantiate rho 0 p.
Proof.
  intros Hr Hp.
  replace k with (k+0) at 1 by lia. rewrite instantiate_lift_comm by exact Hr.
  apply (source_lift_outside_scope (instantiate rho 0 p) 0 0 k); [|lia].
  apply instantiate_scoped; exact Hr || exact Hp.
Qed.

Theorem instantiate_sub_closed rho p t : forall k,
  ClosedEnv rho -> S.Scoped (length rho) p ->
  instantiate rho k (S.sub p k t) =
  instantiate (instantiate rho 0 p :: rho) k t.
Proof.
  induction t as [i|j|A IHt1 M IHt2|A IHt1 B IHt2|F IHt1 P IHt2];
    intros k Hr Hp; simpl; try solve [f_equal; eauto].
  destruct (i <? k) eqn:E.
  - simpl; now rewrite E.
  - apply Nat.ltb_ge in E.
    destruct (i =? k) eqn:F.
    + apply Nat.eqb_eq in F; subst i. rewrite instantiate_lift_closed by assumption.
      replace (k-k) with 0 by lia. reflexivity.
    + apply Nat.eqb_neq in F.
      assert (E1 : (i-1 <? k) = false) by (apply Nat.ltb_ge; lia).
      simpl; rewrite E1.
      assert (Esub : i-k = Datatypes.S (i-1-k)) by lia.
      rewrite Esub; simpl.
      destruct (nth_error rho (i-1-k)); auto. f_equal; lia.
Qed.
