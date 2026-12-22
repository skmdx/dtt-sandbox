From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT.
Import ListNotations.
Module S := Surface.

Lemma lift_scoped k t : forall n cut,
  S.Scoped n t -> S.Scoped (n+k) (S.lift k cut t).
Proof.
  induction t; intros n0 cut H; unfold S.Scoped in *; simpl in *.
  - apply Nat.ltb_lt in H. destruct (cut <=? i); apply Nat.ltb_lt; lia.
  - reflexivity.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n0+k)) with (Datatypes.S n0+k) by lia; auto.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n0+k)) with (Datatypes.S n0+k) by lia; auto.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; auto.
Qed.

Lemma sub_scoped p n t : S.Scoped n p -> forall cut,
  S.Scoped (n + Datatypes.S cut) t -> S.Scoped (n+cut) (S.sub p cut t).
Proof.
  intro Hp; induction t; intros cut H; unfold S.Scoped in *; simpl in *.
  - apply Nat.ltb_lt in H. destruct (i <? cut) eqn:E.
    + apply Nat.ltb_lt in E; apply Nat.ltb_lt; lia.
    + apply Nat.ltb_ge in E; destruct (i =? cut) eqn:E'.
      * apply Nat.eqb_eq in E'; subst i; exact (lift_scoped cut p n 0 Hp).
      * apply Nat.eqb_neq in E'; apply Nat.ltb_lt; lia.
  - reflexivity.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n+cut)) with (n + Datatypes.S cut) by lia.
    apply IHt2. replace (n + Datatypes.S (Datatypes.S cut)) with (Datatypes.S (n+Datatypes.S cut)) by lia; exact HM.
  - apply andb_true_iff in H as [HA HM]; apply andb_true_iff; split; [auto|].
    replace (Datatypes.S (n+cut)) with (n + Datatypes.S cut) by lia.
    apply IHt2. replace (n + Datatypes.S (Datatypes.S cut)) with (Datatypes.S (n+Datatypes.S cut)) by lia; exact HM.
  - apply andb_true_iff in H as [HF HP]; apply andb_true_iff; auto.
Qed.

Lemma parallel_target_scope n M N : S.Parallel n M N -> S.Scoped n N.
Proof.
  induction 1; unfold S.Scoped in *; simpl.
  - now apply Nat.ltb_lt.
  - reflexivity.
  - apply andb_true_iff; auto.
  - apply andb_true_iff; auto.
  - apply andb_true_iff; auto.
  - change (S.Scoped n (S.sub P' 0 M')).
    replace n with (n+0) at 1 by lia; eapply sub_scoped; [eassumption|replace (n+1) with (Datatypes.S n) by lia; assumption].
Qed.

Lemma steps_target_scope n M N :
  S.Steps n M N -> S.Scoped n M -> S.Scoped n N.
Proof. induction 1; eauto using parallel_target_scope. Qed.

Lemma steps_conv n M N :
  S.Steps n M N -> S.Scoped n M -> S.Conv n M N.
Proof.
  intros H HM; pose proof (steps_target_scope _ _ _ H HM) as HN.
  repeat split; auto; exists N; repeat split; auto using S.steps_refl.
Qed.

Lemma source_steps_trans n x y z : S.Steps n x y -> S.Steps n y z -> S.Steps n x z.
Proof. induction 1; auto; eauto using S.steps_step. Qed.
Lemma source_steps_app_fun n f f' p :
  S.Scoped n p -> S.Steps n f f' -> S.Steps n (S.App f p) (S.App f' p).
Proof.
  intros Hp H; induction H.
  - constructor.
  - eapply S.steps_step; [apply S.pr_app; eauto using S.parallel_refl|exact IHSteps].
Qed.

Lemma source_universe_steps n i u : S.Steps n (S.TypeAt i) u -> u = S.TypeAt i.
Proof.
  intro H; remember (S.TypeAt i) as T eqn:E in H; induction H; subst t.
  - reflexivity.
  - inversion H; subst; now apply IHSteps.
Qed.
Lemma source_lift_zero t : forall n, S.lift 0 n t = t.
Proof.
  induction t; intro cut; simpl; try solve [f_equal; auto].
  destruct (cut <=? i); [now rewrite Nat.add_0_r|reflexivity].
Qed.
Definition SourceConfluence := forall n t u v,
  S.Scoped n t -> S.Steps n t u -> S.Steps n t v ->
  exists w, S.Steps n u w /\ S.Steps n v w.
Definition ClosedSubstitutionSteps := forall p B B',
  S.Scoped 0 p -> S.Steps 1 B B' ->
  S.Steps 0 (S.sub p 0 B) (S.sub p 0 B').

Lemma source_conv_sym n x y : S.Conv n x y -> S.Conv n y x.
Proof. intros [Hx [Hy [w [Hw [Hxw Hyw]]]]]; repeat split; auto; exists w; auto. Qed.
Lemma source_conv_trans (conf : SourceConfluence) n x y z :
  S.Conv n x y -> S.Conv n y z -> S.Conv n x z.
Proof.
  intros [Hx [Hy [u [Hu [Hxu Hyu]]]]] [_ [Hz [v [Hv [Hyv Hzv]]]]].
  destruct (conf n y u v Hy Hyu Hyv) as [w [Huw Hvw]].
  repeat split; auto; exists w; repeat split; eauto using steps_target_scope, source_steps_trans.
Qed.

Lemma source_pi_steps n A B t :
  S.Steps n (S.Pi A B) t ->
  exists C D, t = S.Pi C D /\ S.Steps n A C /\ S.Steps (Datatypes.S n) B D.
Proof.
  intro H; remember (S.Pi A B) as e eqn:E in H; revert A B E.
  induction H; intros A B E; subst t.
  - exists A,B; repeat split; constructor.
  - inversion H; subst.
    destruct (IHSteps _ _ eq_refl) as [C [D [-> [HAC HBD]]]].
    exists C,D; repeat split; eauto using S.steps_step.
Qed.

Lemma conv_univ_inv i j : S.Conv 0 (S.TypeAt i) (S.TypeAt j) -> i=j.
Proof. intros [_ [_ [w [_ [Hi Hj]]]]]; apply source_universe_steps in Hi,Hj; congruence. Qed.
Lemma conv_univ_pi i A B : ~ S.Conv 0 (S.TypeAt i) (S.Pi A B).
Proof.
  intros [_ [_ [w [_ [Hi Hp]]]]]; apply source_universe_steps in Hi.
  apply source_pi_steps in Hp as [C [D [He _]]]; congruence.
Qed.

Lemma conv_pi_inv (sconv : ClosedSubstitutionSteps) A B C D :
  S.Conv 0 (S.Pi A B) (S.Pi C D) ->
  S.Conv 0 A C /\ forall p, S.Scoped 0 p -> S.Conv 0 (S.sub p 0 B) (S.sub p 0 D).
Proof.
  intros [Hs1 [Hs2 [w [Hsw [H1 H2]]]]].
  apply source_pi_steps in H1 as [A' [B' [He [HA' HB']]]].
  apply source_pi_steps in H2 as [C' [D' [He' [HC' HD']]]].
  assert (E : S.Pi A' B' = S.Pi C' D') by congruence; inversion E; subst C' D' w.
  unfold S.Scoped in Hs1,Hs2; simpl in Hs1,Hs2.
  apply andb_true_iff in Hs1 as [HA HB]; apply andb_true_iff in Hs2 as [HC HD].
  split.
  - repeat split; auto; exists A'; repeat split; eauto using steps_target_scope.
  - intros p Hp.
    assert (HSB : S.Scoped 0 (S.sub p 0 B)) by (change (S.Scoped (0+0) (S.sub p 0 B)); eapply sub_scoped; eauto).
    assert (HSD : S.Scoped 0 (S.sub p 0 D)) by (change (S.Scoped (0+0) (S.sub p 0 D)); eapply sub_scoped; eauto).
    pose proof (sconv _ _ _ Hp HB') as HBP.
    pose proof (sconv _ _ _ Hp HD') as HDP.
    repeat split; auto; exists (S.sub p 0 B'); repeat split; eauto using steps_target_scope.
Qed.

(** * Simultaneous instantiation by closed terms for logical relations.
    Local binders are protected by [cutoff]. Images are not lifted because
    the intended environments consist of closed terms. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT.
Import ListNotations.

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

From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT.
Import ListNotations.
Lemma instantiate_lift_shift rho t : forall c k d,
  d <= k -> ClosedEnv rho ->
  instantiate rho (c+k) (S.lift c d t) = S.lift c d (instantiate rho k t).
Proof.
  induction t as [i|j|A IHA M IHM|A IHA B IHB|F IHF P IHP]; intros c k d Hdk Hr; simpl; try reflexivity.
  - destruct (d <=? i) eqn:E.
    + apply Nat.leb_le in E. destruct (i <? k) eqn:F.
      * apply Nat.ltb_lt in F. assert (H : (i+c <? c+k)=true) by (apply Nat.ltb_lt; lia).
        simpl; rewrite H; simpl; now rewrite (proj2 (Nat.leb_le d i) E).
      * apply Nat.ltb_ge in F. assert (H : (i+c <? c+k)=false) by (apply Nat.ltb_ge; lia).
        simpl; rewrite H; replace (i+c-(c+k)) with (i-k) by lia.
        destruct (nth_error rho (i-k)) as [p|] eqn:Hp.
        -- symmetry; eapply source_lift_outside_scope; [eapply env_nth_closed; eauto|lia].
        -- apply nth_error_None in Hp; simpl.
           assert (G : (d <=? i-length rho)=true) by (apply Nat.leb_le; lia).
           rewrite G; f_equal; lia.
    + apply Nat.leb_gt in E.
      assert (H1 : (i <? c+k)=true) by (apply Nat.ltb_lt; lia).
      assert (H2 : (i <? k)=true) by (apply Nat.ltb_lt; lia).
      simpl; rewrite H1,H2; simpl; now rewrite (proj2 (Nat.leb_gt d i) E).
  - f_equal; [eauto|rewrite <- Nat.add_succ_r; eapply IHM; [lia|exact Hr]].
  - f_equal; [eauto|rewrite <- Nat.add_succ_r; eapply IHB; [lia|exact Hr]].
  - f_equal; eauto.
Qed.
Lemma instantiate_sub_comm rho p t : forall c k,
  ClosedEnv rho ->
  instantiate rho (c+k) (S.sub p c t) =
  S.sub (instantiate rho k p) c (instantiate rho (Datatypes.S (c+k)) t).
Proof.
  induction t as [i|j|A IHA M IHM|A IHA B IHB|F IHF P IHP]; intros c k Hr; simpl; try reflexivity.
  - destruct (i <? c) eqn:E.
    + apply Nat.ltb_lt in E.
      assert (H1 : (i <? c+k)=true) by (apply Nat.ltb_lt; lia).
      assert (H2 : (i <? Datatypes.S (c+k))=true) by (apply Nat.ltb_lt; lia).
      simpl; rewrite H1,H2; simpl; now rewrite (proj2 (Nat.ltb_lt i c) E).
    + apply Nat.ltb_ge in E; destruct (i =? c) eqn:Eq.
      * apply Nat.eqb_eq in Eq; subst i.
        assert (H2 : (c <? Datatypes.S (c+k))=true) by (apply Nat.ltb_lt; lia).
        rewrite H2; simpl; rewrite Nat.ltb_irrefl,Nat.eqb_refl.
        apply instantiate_lift_shift; [lia|exact Hr].
      * apply Nat.eqb_neq in Eq.
        destruct (i <? Datatypes.S (c+k)) eqn:H2.
        -- apply Nat.ltb_lt in H2.
           assert (H1 : (i-1 <? c+k)=true) by (apply Nat.ltb_lt; lia).
           simpl; rewrite H1; simpl.
           rewrite (proj2 (Nat.ltb_ge i c) E),(proj2 (Nat.eqb_neq i c) Eq); reflexivity.
        -- apply Nat.ltb_ge in H2.
           assert (H1 : (i-1 <? c+k)=false) by (apply Nat.ltb_ge; lia).
           simpl; rewrite H1; replace (i-1-(c+k)) with (i-Datatypes.S (c+k)) by lia.
           destruct (nth_error rho (i-Datatypes.S (c+k))) as [a|] eqn:Ha.
           ++ symmetry; eapply source_sub_outside_scope; [eapply env_nth_closed; eauto|lia].
           ++ apply nth_error_None in Ha; simpl.
              assert (H3 : (i-length rho <? c)=false) by (apply Nat.ltb_ge; lia).
              assert (H4 : (i-length rho =? c)=false) by (apply Nat.eqb_neq; lia).
              rewrite H3,H4; f_equal; lia.
  - f_equal; [now apply IHA|change (instantiate rho (Datatypes.S c+k) (S.sub p (Datatypes.S c) M) = S.sub (instantiate rho k p) (Datatypes.S c) (instantiate rho (Datatypes.S (Datatypes.S c+k)) M)); now apply IHM].
  - f_equal; [now apply IHA|change (instantiate rho (Datatypes.S c+k) (S.sub p (Datatypes.S c) B) = S.sub (instantiate rho k p) (Datatypes.S c) (instantiate rho (Datatypes.S (Datatypes.S c+k)) B)); now apply IHB].
  - f_equal; auto.
Qed.
Theorem instantiate_parallel rho n M N :
  S.Parallel n M N -> forall k, n = k+length rho -> ClosedEnv rho ->
  S.Parallel k (instantiate rho k M) (instantiate rho k N).
Proof.
  induction 1; intros k E Hr.
  - apply S.parallel_refl. apply instantiate_scoped; [exact Hr|subst n; simpl; now apply Nat.ltb_lt].
  - constructor.
  - simpl; constructor; [eauto|apply IHParallel2; lia || exact Hr].
  - simpl; constructor; [eauto|apply IHParallel2; lia || exact Hr].
  - simpl; apply S.pr_app; eauto.
  - simpl instantiate at 1.
    pose proof (instantiate_sub_comm rho P' M' 0 k Hr) as ES; simpl in ES; rewrite ES.
    eapply S.pr_beta; [eapply IHParallel1|eapply IHParallel2|eapply IHParallel3]; eauto; lia.
Qed.
Theorem instantiate_steps rho n M N :
  S.Steps n M N -> forall k, n = k+length rho -> ClosedEnv rho ->
  S.Steps k (instantiate rho k M) (instantiate rho k N).
Proof. induction 1; intros; eauto using S.steps_refl,S.steps_step,instantiate_parallel. Qed.
Theorem instantiate_conv rho n M N :
  S.Conv n M N -> forall k, n = k+length rho -> ClosedEnv rho ->
  S.Conv k (instantiate rho k M) (instantiate rho k N).
Proof.
  intros [HM [HN [w [Hw [HMw HNw]]]]] k E Hr; subst n.
  split; [now apply instantiate_scoped|split; [now apply instantiate_scoped|]].
  exists (instantiate rho k w); split; [now apply instantiate_scoped|split; eauto using instantiate_steps].
Qed.
