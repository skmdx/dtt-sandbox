From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceInstantiation SurfaceCoherence.
Import ListNotations.
Module S := Surface.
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

