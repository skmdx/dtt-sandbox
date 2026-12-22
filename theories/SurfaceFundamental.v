(** * Fundamental lemma of the surface reducibility interpretation.
    Conversion transport assumptions are explicit until discharged by
    the source reduction algebra. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT SurfaceCanonicity SurfaceReducibility SurfaceCoherence SurfaceInstantiation.
Import ListNotations.
Module S := Surface.

Definition inst rho t := instantiate rho 0 t.
Inductive SemanticEnv : S.Context -> list S.Expr -> Prop :=
| sem_nil : SemanticEnv [] []
| sem_cons G rho A p n R :
    SemanticEnv G rho -> RedTyAt n (inst rho A) R -> R p ->
    SemanticEnv (A::G) (p::rho).

Lemma semantic_env_closed G rho : SemanticEnv G rho -> ClosedEnv rho.
Proof.
  induction 1; constructor; auto.
  exact (proj1 (proj1 (redty_at_good _ _ _ H0) p H1)).
Qed.
Lemma semantic_env_length G rho : SemanticEnv G rho -> length rho = length G.
Proof. induction 1; simpl; congruence. Qed.

Lemma semantic_lookup_nth G rho :
  SemanticEnv G rho -> forall i D, nth_error G i = Some D ->
  exists p n R, nth_error rho i = Some p /\
      RedTyAt n (inst (skipn (Datatypes.S i) rho) D) R /\ R p.
Proof.
  induction 1; intros [|i] D E; simpl in E; try discriminate.
  - inversion E; subst. exists p,n,R; auto.
  - simpl. eapply IHSemanticEnv; exact E.
Qed.

Definition SemanticTyping G M T :=
  forall rho, SemanticEnv G rho ->
    exists n R, RedTyAt n (inst rho T) R /\ R (inst rho M).

Definition InstConversion := forall rho n A B,
  ClosedEnv rho -> length rho = n -> S.Conv n A B ->
  S.Conv 0 (inst rho A) (inst rho B).

Lemma semantic_type G A i rho :
  SemanticTyping G A (S.TypeAt i) -> SemanticEnv G rho ->
  exists RA, RedTyAt i (inst rho A) RA.
Proof.
  intros HA Henv.
  destruct (HA rho Henv) as [n [R [HR HA']]].
  apply redty_universe_inv in HR as [_ HR]; now apply HR in HA'.
Qed.

Lemma semantic_inst_scope G rho M T :
  SemanticEnv G rho -> S.HasType G M T -> S.Scoped 0 (inst rho M).
Proof.
  intros HR HT. unfold inst. apply instantiate_scoped.
  - exact (semantic_env_closed G rho HR).
  - simpl. rewrite (semantic_env_length _ _ HR). eapply typed_scoped; exact HT.
Qed.

Definition all_candidates j T : Pred := fun t => forall R, RedTyAt j T R -> R t.
Lemma all_candidates_interpretation
  (conf : SourceConfluence) (ss : ClosedSubstitutionSteps) j T :
  (exists R, RedTyAt j T R) -> RedTyAt j T (all_candidates j T).
Proof.
  intros [R HR]. eapply red_ext; [exact HR|].
  intro t; split.
  - intros H Q HQ. apply (redty_coherence conf ss _ _ _ _ _ _ HR HQ).
    + apply steps_conv; [constructor|].
      (* closed scope follows from interpretation *)
      exact (proj1 (redty_type_head _ _ _ _ HR)).
    + exact H.
  - intro H; apply H; exact HR.
Qed.

Section Fundamental.
Variable conf : SourceConfluence.
Variable ss : ClosedSubstitutionSteps.
Variable ic : InstConversion.

Lemma semantic_product_data G rho A B i j :
  SemanticEnv G rho ->
  SemanticTyping G A (S.TypeAt i) ->
  SemanticTyping (A::G) B (S.TypeAt j) ->
  exists RA, RedTyAt i (inst rho A) RA /\
    forall p, RA p ->
      RedTyAt j (S.sub p 0 (instantiate rho 1 B))
        (all_candidates j (S.sub p 0 (instantiate rho 1 B))).
Proof.
  intros HE HA HB.
  destruct (semantic_type _ _ _ _ HA HE) as [RA HRA].
  exists RA; split; [exact HRA|]. intros p Hp.
  assert (Henv : SemanticEnv (A::G) (p::rho)) by (eapply sem_cons; eauto).
  destruct (semantic_type _ _ _ _ HB Henv) as [RB HRB].
  apply all_candidates_interpretation; [exact conf|exact ss|].
  exists RB.
  assert (Hclosed : S.Scoped 0 p) by exact (proj1 (proj1 (redty_at_good _ _ _ HRA) _ Hp)).
  unfold inst in HRB. rewrite instantiate_cons in HRB; eauto using semantic_env_closed.
Qed.

Definition cod_candidate rho B j p := all_candidates j (S.sub p 0 (instantiate rho 1 B)).

Lemma semantic_product G rho A B i j RA :
  SemanticEnv G rho -> S.HasType G (S.Pi A B) (S.TypeAt (Nat.max i j)) ->
  RedTyAt i (inst rho A) RA ->
  (forall p, RA p -> RedTyAt j (S.sub p 0 (instantiate rho 1 B)) (cod_candidate rho B j p)) ->
  RedTyAt (Nat.max i j) (inst rho (S.Pi A B)) (product_candidate RA (cod_candidate rho B j)).
Proof.
  intros HE HT HA HB.
  change (RedTyAt (Nat.max i j) (S.Pi (inst rho A) (instantiate rho 1 B)) (product_candidate RA (cod_candidate rho B j))).
  apply red_pi.
  - exact (semantic_inst_scope _ _ _ _ HE HT).
  - eapply redty_at_mono; [|exact HA]; lia.
  - intros p Hp; eapply redty_at_mono; [|exact (HB p Hp)]; lia.
Qed.

Theorem surface_fundamental G M T :
  S.HasType G M T -> SemanticTyping G M T.
Proof.
  induction 1 as [G i A HW Hlookup|G i j HW Hij|G A M B i j HA IHA HB IHB HM IHM|
    G A B i j HA IHA HB IHB|G F P A B HF IHF HP IHP|G M A B i HM IHM HC HB IHB];
    intros rho HE.
  - pose proof (semantic_env_length _ _ HE) as Hlen.
    destruct (instantiate_lookup rho G i A Hlen Hlookup) as [D [HD E]].
    destruct (semantic_lookup_nth _ _ HE i D HD) as [p [n [R [Hp [HR HM]]]]].
    unfold inst in *. rewrite E. exists n,R; split; [exact HR|].
    simpl. rewrite Nat.sub_0_r, Hp. exact HM.
  - exists (Datatypes.S j), (fun t => exists P, RedTyAt j t P).
    split; [apply redty_universe_intro; lia|].
    exists (fun t => exists P, RedTyAt i t P); now apply redty_universe_intro.
  - destruct (semantic_product_data G rho A B i j HE IHA IHB) as [RA [HRA HRB]].
    assert (Hprod : RedTyAt (Nat.max i j) (inst rho (S.Pi A B)) (product_candidate RA (cod_candidate rho B j))).
    { eapply semantic_product; [exact HE|eapply S.ty_pi; eauto|exact HRA|exact HRB]. }
    exists (Nat.max i j), (product_candidate RA (cod_candidate rho B j)); split; [exact Hprod|].
    change (product_candidate RA (cod_candidate rho B j) (S.Lam (inst rho A) (instantiate rho 1 M))).
    eapply semantic_lambda_intro with (n := Nat.max i j) (B := instantiate rho 1 B).
    + eapply redty_at_mono; [|exact HRA]; lia.
    + intros p Hp; eapply redty_at_mono; [|exact (HRB p Hp)]; lia.
    + exact (semantic_inst_scope _ _ _ _ HE (S.ty_lam G A M B i j HA HB HM)).
    + intros p Hp.
      assert (Henv : SemanticEnv (A::G) (p::rho)) by (eapply sem_cons; eauto).
      destruct (IHM (p::rho) Henv) as [n [R [HR HM']]].
      assert (Hclosed : S.Scoped 0 p) by exact (proj1 (proj1 (redty_at_good _ _ _ HRA) _ Hp)).
      unfold inst in HR,HM'. rewrite instantiate_cons in HR,HM' by eauto using semantic_env_closed.
      unfold cod_candidate,all_candidates. intros Q HQ.
      apply (redty_coherence conf ss _ _ _ _ _ _ HR HQ).
      * apply steps_conv; [constructor|exact (proj1 (redty_type_head _ _ _ _ HR))].
      * exact HM'.
  - destruct (semantic_product_data G rho A B i j HE IHA IHB) as [RA [HRA HRB]].
    exists (Datatypes.S (Nat.max i j)), (fun t => exists P, RedTyAt (Nat.max i j) t P).
    split; [apply redty_universe_intro; lia|].
    exists (product_candidate RA (cod_candidate rho B j)).
    eapply semantic_product; [exact HE|eapply S.ty_pi; eauto|exact HRA|exact HRB].
  - destruct (IHF rho HE) as [n [R [HR HF']]].
    destruct (IHP rho HE) as [m [RA [HRA HP']]].
    cbn [inst instantiate] in HR.
    destruct (redty_view _ _ _ _ HR) as [[i [Hi [Hsteps _]]]|[D [E [QA [QB [Hsteps [HD [HE' Hpred]]]]]]]].
    + destruct (source_pi_steps _ _ _ _ Hsteps) as [C [D [Hbad _]]]; discriminate.
    + destruct (source_pi_steps _ _ _ _ Hsteps) as [D' [E' [EE [Hdom Hcod]]]].
      inversion EE; subst D' E'.
      assert (HC : S.Conv 0 (inst rho A) D).
      { apply steps_conv; [exact Hdom|exact (proj1 (redty_type_head _ _ _ _ HRA))]. }
      assert (Harg : QA (inst rho P)) by (apply (redty_coherence conf ss _ _ _ _ _ _ HRA HD HC); exact HP').
      pose proof (proj1 (Hpred _) HF') as Hfun.
      pose proof (semantic_apply _ _ _ _ Hfun Harg) as Hres.
      pose proof (HE' _ Harg) as Htype.
      assert (Hcp : S.Scoped 0 (inst rho P)) by exact (proj1 (proj1 (redty_at_good _ _ _ HRA) _ HP')).
      exists n,(QB (inst rho P)); split; [|exact Hres].
      eapply red_expand with (B := S.sub (inst rho P) 0 E).
      * pose proof (redty_type_head _ _ _ _ HR) as [Hsc _].
        unfold S.Scoped in Hsc; simpl in Hsc; apply andb_true_iff in Hsc as [_ HBsc].
        unfold inst. rewrite instantiate_sub_closed by (eauto using semantic_env_closed;
          rewrite (semantic_env_length _ _ HE); eapply typed_scoped; exact HP).
        rewrite instantiate_cons by eauto using semantic_env_closed.
        change (S.Scoped (0+0) (S.sub (inst rho P) 0 (instantiate rho 1 B))).
        eapply sub_scoped; eauto.
      * unfold inst. rewrite instantiate_sub_closed by (eauto using semantic_env_closed;
          rewrite (semantic_env_length _ _ HE); eapply typed_scoped; exact HP).
        rewrite instantiate_cons by eauto using semantic_env_closed.
        apply ss; auto.
      * exact Htype.
  - destruct (IHM rho HE) as [n [R [HR HM']]].
    destruct (semantic_type _ _ _ _ IHB HE) as [Q HQ].
    exists i,Q; split; [exact HQ|].
    assert (HL := semantic_env_length _ _ HE).
    assert (HS := semantic_env_closed _ _ HE).
    destruct HC as [HC|[u [v [HC [Hv HD]]]]].
    + apply (redty_coherence conf ss _ _ _ _ _ _ HR HQ (ic _ _ _ _ HS HL HC)); exact HM'.
    + pose proof (redty_universe_intro (Datatypes.S u) u (Nat.lt_succ_diag_r u)) as HU.
      pose proof (redty_universe_intro (Datatypes.S v) v (Nat.lt_succ_diag_r v)) as HV.
      assert (Hiu : S.Conv 0 (inst rho A) (S.TypeAt u)) by exact (ic _ _ _ _ HS HL HC).
      assert (Hvb : S.Conv 0 (S.TypeAt v) (inst rho B)) by exact (ic _ _ _ _ HS HL HD).
      pose proof (proj1 (redty_coherence conf ss _ _ _ _ _ _ HR HU Hiu (inst rho M)) HM') as Hlower.
      apply (redty_coherence conf ss _ _ _ _ _ _ HV HQ Hvb).
      eapply redty_universe_cumul; eauto.
Qed.

Theorem surface_closed_fundamental : ClosedFundamental.
Proof.
  intros M T HT. destruct (surface_fundamental _ _ _ HT [] sem_nil) as [n [R [HR HM]]].
  (* instantiation by the empty environment is the identity *)
  assert (Hid : forall t k, instantiate [] k t = t).
  { induction t; intros k; simpl; try solve [f_equal; auto].
    destruct (i <? k); [reflexivity|]. destruct (i-k); now rewrite Nat.sub_0_r. }
  unfold inst in *. rewrite !Hid in HR,HM. exists n,R; auto.
Qed.
End Fundamental.
