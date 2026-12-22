(** * Genuine contextual beta reduction and strong-normalization foundations.
    Reflexive parallel reduction is not used as the accessibility relation:
    even a contraction whose source and target coincide counts as a step. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import SurfaceDTT.
Import ListNotations.
Module S := Surface.

Inductive Beta1 : S.Expr -> S.Expr -> Prop :=
| beta_root A M P : Beta1 (S.App (S.Lam A M) P) (S.sub P 0 M)
| beta_frame f M N : Beta1 M N -> Beta1 (S.fill f M) (S.fill f N).

Inductive BetaSteps : S.Expr -> S.Expr -> Prop :=
| beta_steps_refl t : BetaSteps t t
| beta_steps_next t u v : Beta1 t u -> BetaSteps u v -> BetaSteps t v.

Definition SN t := Acc (fun u t => Beta1 t u) t.
Definition Neutral t : Prop :=
  match t with S.Var _ | S.App _ _ => True | _ => False end.

Lemma beta_steps_trans t u v : BetaSteps t u -> BetaSteps u v -> BetaSteps t v.
Proof. induction 1; eauto using beta_steps_next. Qed.
Lemma beta_steps_once t u : Beta1 t u -> BetaSteps t u.
Proof. intro H; eapply beta_steps_next; [exact H|constructor]. Qed.
Lemma beta_steps_frame f M N : BetaSteps M N -> BetaSteps (S.fill f M) (S.fill f N).
Proof. induction 1; eauto using beta_steps_refl,beta_steps_next,beta_frame. Qed.

Lemma beta1_parallel n M N : Beta1 M N -> S.Scoped n M -> S.Parallel n M N.
Proof.
  intro H; revert n; induction H as [A M P|f M N H IH]; intros n Hs; unfold S.Scoped in Hs.
  - simpl in Hs. apply andb_true_iff in Hs as [H HP]; apply andb_true_iff in H as [HA HM].
    eapply S.pr_beta; eauto using S.parallel_refl.
  - destruct f as [[] A|[] B|P|F]; simpl in *;
      apply andb_true_iff in Hs as [HA HB]; constructor; eauto using S.parallel_refl.
Qed.

Lemma parallel_beta_steps n M N : S.Parallel n M N -> BetaSteps M N.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - eapply beta_steps_trans; [exact (beta_steps_frame (S.BindDomain S.LambdaRole M) _ _ IHParallel1)|].
    exact (beta_steps_frame (S.BindBody S.LambdaRole A') _ _ IHParallel2).
  - eapply beta_steps_trans; [exact (beta_steps_frame (S.BindDomain S.PiRole B) _ _ IHParallel1)|].
    exact (beta_steps_frame (S.BindBody S.PiRole A') _ _ IHParallel2).
  - eapply beta_steps_trans; [exact (beta_steps_frame (S.AppFun P) _ _ IHParallel1)|].
    exact (beta_steps_frame (S.AppArg F') _ _ IHParallel2).
  - eapply beta_steps_trans.
    + exact (beta_steps_frame (S.AppFun P) _ _ (beta_steps_frame (S.BindBody S.LambdaRole A) _ _ IHParallel2)).
    + eapply beta_steps_trans.
      * exact (beta_steps_frame (S.AppArg (S.Lam A M')) _ _ IHParallel3).
      * apply beta_steps_once,beta_root.
Qed.
Theorem parallel_steps_beta n M N : S.Steps n M N -> BetaSteps M N.
Proof. induction 1; eauto using beta_steps_refl,beta_steps_trans,parallel_beta_steps. Qed.

Lemma beta_app_inv F P t :
  Beta1 (S.App F P) t ->
  (exists A M, F = S.Lam A M /\ t = S.sub P 0 M) \/
  (exists F', Beta1 F F' /\ t = S.App F' P) \/
  (exists P', Beta1 P P' /\ t = S.App F P').
Proof.
  intro H; remember (S.App F P) as s eqn:E in H; destruct H as [A M Q|f M N H].
  - inversion E; subst; left; eauto.
  - destruct f as [[] A|[] B|Q|G]; simpl in E; try discriminate; inversion E; subst; simpl; eauto.
Qed.

Lemma beta_bind_inv r A M t :
  Beta1 (S.bind_expr r A M) t ->
  (exists A', Beta1 A A' /\ t = S.bind_expr r A' M) \/
  (exists M', Beta1 M M' /\ t = S.bind_expr r A M').
Proof.
  intro H; remember (S.bind_expr r A M) as s eqn:E in H; destruct H as [D B P|f X Y H].
  - destruct r; discriminate.
  - destruct r,f as [[] P|[] P|P|P]; simpl in E; try discriminate; inversion E; subst; simpl; eauto.
Qed.
Lemma beta_var_absurd i t : ~ Beta1 (S.Var i) t.
Proof. intro H; inversion H; subst; destruct f as [[] P|[] P|P|P]; discriminate. Qed.
Lemma beta_type_absurd i t : ~ Beta1 (S.TypeAt i) t.
Proof. intro H; inversion H; subst; destruct f as [[] P|[] P|P|P]; discriminate. Qed.

Lemma sn_var i : SN (S.Var i).
Proof. constructor; intros t H; exfalso; exact (beta_var_absurd i t H). Qed.
Lemma sn_type i : SN (S.TypeAt i).
Proof. constructor; intros t H; exfalso; exact (beta_type_absurd i t H). Qed.
Lemma sn_step t u : SN t -> Beta1 t u -> SN u.
Proof. intros H Hstep; unfold SN in *; eapply Acc_inv; eauto. Qed.
Lemma sn_steps t u : SN t -> BetaSteps t u -> SN u.
Proof. intros H HS; induction HS; eauto using sn_step. Qed.

Lemma sn_preimage (f : S.Expr -> S.Expr)
  (Hf : forall x y, Beta1 x y -> Beta1 (f x) (f y)) :
  forall y, SN y -> forall x, y = f x -> SN x.
Proof.
  intros y H; induction H as [y IH0 IH]; intros x E; subst y; constructor.
  intros z Hz; exact (IH (f z) (Hf x z Hz) z eq_refl).
Qed.
Lemma sn_frame_inv f t : SN (S.fill f t) -> SN t.
Proof. intro H; eapply (sn_preimage (S.fill f)); [intros; now apply beta_frame|exact H|reflexivity]. Qed.
Lemma sn_app_fun F P : SN (S.App F P) -> SN F.
Proof. exact (sn_frame_inv (S.AppFun P) F). Qed.
Lemma sn_app_arg F P : SN (S.App F P) -> SN P.
Proof. exact (sn_frame_inv (S.AppArg F) P). Qed.
Lemma sn_bind_domain r A M : SN (S.bind_expr r A M) -> SN A.
Proof. exact (sn_frame_inv (S.BindDomain r M) A). Qed.
Lemma sn_bind_body r A M : SN (S.bind_expr r A M) -> SN M.
Proof. exact (sn_frame_inv (S.BindBody r A) M). Qed.

Lemma sn_bind_intro r A M : SN A -> SN M -> SN (S.bind_expr r A M).
Proof.
  intros HA; revert M. induction HA as [A HA IHA]; intros M HM.
  induction HM as [M HM IHM].
  constructor; intros t H; apply beta_bind_inv in H as [[A' [Hstep ->]]|[M' [Hstep ->]]].
  - apply IHA; [exact Hstep|constructor; exact HM].
  - apply IHM; exact Hstep.
Qed.
Theorem sn_bind_iff r A M : SN (S.bind_expr r A M) <-> SN A /\ SN M.
Proof. split; [intro H; split; eauto using sn_bind_domain,sn_bind_body|intros [HA HM]; now apply sn_bind_intro]. Qed.

Record Candidate (R : S.Expr -> Prop) : Prop := {
  cand_sn : forall t, R t -> SN t;
  cand_step : forall t u, R t -> Beta1 t u -> R u;
  cand_neutral : forall t, Neutral t -> (forall u, Beta1 t u -> R u) -> R t
}.
Lemma sn_candidate : Candidate SN.
Proof.
  constructor.
  - auto.
  - exact sn_step.
  - intros t _ H; constructor; exact H.
Qed.
Lemma candidate_var R (HR : Candidate R) i : R (S.Var i).
Proof. eapply cand_neutral; [exact HR|exact I|intros; exfalso; eapply beta_var_absurd; eauto]. Qed.
Lemma candidate_steps R (HR : Candidate R) t u : R t -> BetaSteps t u -> R u.
Proof. intros H HS; induction HS as [t|t u v Hstep HS IH]; [exact H|apply IH; exact (cand_step R HR t u H Hstep)]. Qed.

Definition DepProduct (RA : S.Expr -> Prop) (RB : S.Expr -> S.Expr -> Prop) :=
  fun f => forall p, RA p -> RB p (S.App f p).

Theorem dependent_product_candidate RA RB :
  Candidate RA ->
  (forall p, RA p -> Candidate (RB p)) ->
  (forall p q, RA p -> Beta1 p q -> forall z, RB p z <-> RB q z) ->
  Candidate (DepProduct RA RB).
Proof.
  intros HA HB Hfiber; constructor.
  - intros f Hf.
    pose proof (candidate_var _ HA 0) as Hp.
    apply (sn_app_fun f (S.Var 0)); eapply cand_sn; [exact (HB _ Hp)|exact (Hf _ Hp)].
  - intros f g Hf Hstep p Hp.
    eapply cand_step; [exact (HB p Hp)|exact (Hf p Hp)|].
    exact (beta_frame (S.AppFun p) _ _ Hstep).
  - intros f Hneutral Hred p Hp.
    pose proof (cand_sn _ HA _ Hp) as Hsn; revert Hp.
    induction Hsn as [p Hsn IH]; intro Hp.
    eapply cand_neutral; [exact (HB p Hp)|exact I|].
    intros u H; apply beta_app_inv in H as [[A [M [E ->]]]|[[f' [Hf ->]]|[p' [Hp' ->]]]].
    + rewrite E in Hneutral; contradiction.
    + exact (Hred _ Hf p Hp).
    + assert (HpRA : RA p') by exact (cand_step RA HA p p' Hp Hp').
      apply (proj2 (Hfiber _ _ Hp Hp' _)); exact (IH p' Hp' HpRA).
Qed.

From VTape Require Import SurfaceInstantiation SurfaceCoherence SurfaceElaboration SurfaceReductionReflection
  Internal.ReductionTransport Internal.OperationTransport Internal.TapeEncoding.
From VTape Require Internal.ReductionBridge Internal.TapeConfluence Internal.TapeScope.
Module E := Encoding.
Module K := AlgebraicKernel.
Module Bridge := ReductionBridge.

Lemma every_source_scoped t : exists n, S.Scoped n t.
Proof.
  induction t as [i|i|A [n HA] M [m HM]|A [n HA] B [m HB]|F [n HF] P [m HP]].
  - exists (Datatypes.S i); unfold S.Scoped; simpl; apply Nat.ltb_lt; lia.
  - exists 0; reflexivity.
  - exists (n+m); unfold S.Scoped; simpl; apply andb_true_iff; split;
      [eapply source_scope_mono; [|exact HA]; lia|eapply source_scope_mono; [|eassumption]; lia].
  - exists (n+m); unfold S.Scoped; simpl; apply andb_true_iff; split;
      [eapply source_scope_mono; [|exact HA]; lia|eapply source_scope_mono; [|eassumption]; lia].
  - exists (n+m); unfold S.Scoped; simpl; apply andb_true_iff; split;
      [eapply source_scope_mono; [|exact HF]; lia|eapply source_scope_mono; [|exact HP]; lia].
Qed.
Lemma beta_steps_parallel n M N :
  S.Scoped n M -> BetaSteps M N -> S.Steps n M N.
Proof.
  intros HM HS; induction HS as [t|t u v H1 HS IH].
  - constructor.
  - pose proof (beta1_parallel n _ _ H1 HM) as HP.
    eapply S.steps_step; [exact HP|apply IH; eauto using parallel_target_scope].
Qed.
Lemma erase_elaborate_sub_cut p t k :
  E.erase (elaborate (S.sub p k t)) = E.O.sub_at 4 (E.erase (elaborate p)) 0 k (E.erase (elaborate t)).
Proof.
  pose proof (elaborate_sub p t k) as H.
  rewrite OperationTransport.sub_reference in H.
  apply Bridge.sub_erase in H as [_ H].
  change (E.erase (elaborate (S.sub p k t)) = E.O.sub 4 (E.erase (elaborate p)) k (E.erase (elaborate t))) in H.
  now rewrite TapeScope.sub_4_eq in H.
Qed.
Theorem parallel_sub_beta n m p q M N k :
  S.Parallel n p q -> S.Parallel m M N ->
  BetaSteps (S.sub p k M) (S.sub q k N).
Proof.
  intros HP HM.
  assert (Hw : E.O.wf_raw (E.erase (elaborate p))).
  { apply Bridge.raw_wf_equiv; apply (elab_raw_wf n); exact (S.parallel_source _ _ _ HP). }
  pose proof (proj1 (ReductionTransport.native_step_equiv _ _) (elaborate_parallel _ _ _ HP)) as HP'.
  pose proof (proj1 (ReductionTransport.native_step_equiv _ _) (elaborate_parallel _ _ _ HM)) as HM'.
  pose proof (TapeConfluence.pstep_sub_at_4 _ _ Hw HP' _ _ HM' 0 k) as H.
  rewrite <- !erase_elaborate_sub_cut in H. apply ReductionTransport.native_step_equiv in H.
  destruct (every_source_scoped (S.sub p k M)) as [n' Hs].
  destruct (elaborate_step_reflect _ _ _ Hs H) as [U [HU E0]].
  apply elaborate_injective in E0; subst U; eauto using parallel_beta_steps.
Qed.
Theorem beta_sub_body p M N k :
  Beta1 M N -> BetaSteps (S.sub p k M) (S.sub p k N).
Proof.
  intros H; destruct (every_source_scoped p) as [n Hn], (every_source_scoped M) as [m Hm].
  eapply parallel_sub_beta; [exact (S.parallel_refl _ _ Hn)|exact (beta1_parallel _ _ _ H Hm)].
Qed.
Theorem beta_sub_arg p q M k :
  Beta1 p q -> BetaSteps (S.sub p k M) (S.sub q k M).
Proof.
  intros H; destruct (every_source_scoped p) as [n Hn], (every_source_scoped M) as [m Hm].
  eapply parallel_sub_beta; [exact (beta1_parallel _ _ _ H Hn)|exact (S.parallel_refl _ _ Hm)].
Qed.

Theorem candidate_beta_expansion R A M P :
  Candidate R -> SN A -> SN M -> SN P -> R (S.sub P 0 M) ->
  R (S.App (S.Lam A M) P).
Proof.
  intros HR HA; revert M P; induction HA as [A HA IHA].
  intros M P HM; revert P; induction HM as [M HM IHM].
  intros P HP; induction HP as [P HP IHP]; intro Hsub.
  eapply cand_neutral; [exact HR|exact I|].
  intros t Hstep; apply beta_app_inv in Hstep as [[A' [M' [E ->]]]|[[F [HF ->]]|[P' [HP' ->]]]].
  - inversion E; subst; exact Hsub.
  - change (Beta1 (S.bind_expr S.LambdaRole A M) F) in HF.
    apply beta_bind_inv in HF as [[A' [HA' ->]]|[M' [HM' ->]]].
    + simpl; apply IHA; [exact HA'|constructor; exact HM|constructor; exact HP|exact Hsub].
    + simpl; apply IHM; [exact HM'|constructor; exact HP|].
      eapply candidate_steps; [exact HR|exact Hsub|now apply beta_sub_body].
  - apply IHP; [exact HP'|].
    eapply candidate_steps; [exact HR|exact Hsub|now apply beta_sub_arg].
Qed.
Theorem sn_beta_intro A M P :
  SN A -> SN M -> SN P -> SN (S.sub P 0 M) -> SN (S.App (S.Lam A M) P).
Proof. exact (candidate_beta_expansion SN A M P sn_candidate). Qed.
Theorem sn_beta_iff A M P :
  SN (S.App (S.Lam A M) P) <-> SN A /\ SN M /\ SN P /\ SN (S.sub P 0 M).
Proof.
  split.
  - intro H; pose proof (sn_app_fun _ _ H) as HL.
    split; [exact (sn_bind_domain S.LambdaRole _ _ HL)|split; [exact (sn_bind_body S.LambdaRole _ _ HL)|split; [exact (sn_app_arg _ _ H)|]]].
    exact (sn_step _ _ H (beta_root A M P)).
  - intros [HA [HM [HP Hsub]]]; now apply sn_beta_intro.
Qed.

Lemma beta_self_not_sn t : Beta1 t t -> ~ SN t.
Proof. intros Hloop H; induction H; eauto. Qed.
Definition omega_lambda := S.Lam (S.TypeAt 0) (S.App (S.Var 0) (S.Var 0)).
Definition omega := S.App omega_lambda omega_lambda.
Lemma omega_beta_self : Beta1 omega omega.
Proof. unfold omega,omega_lambda; apply beta_root. Qed.
Theorem omega_not_sn : ~ SN omega.
Proof. apply beta_self_not_sn, omega_beta_self. Qed.

