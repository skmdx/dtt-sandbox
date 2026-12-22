(** The stage part of every pointwise typed assignment is a semantic
    membership action. This proof uses only actual declared stage images,
    not arbitrary substitution preservation for dependent typing. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeBoundary NativeComprehension
 NativeMembership NativeTypedAssignment NativeStageValuation NativeStageMembershipAction.
Import ListNotations Algebraic.

Definition assignment_stage_map (rho:Assignment) (s:StageExpr) : StageExpr :=
  match base s with
  | Ordinal _ => s
  | StageVar v =>
    let t := rho Stage v in mkStage (base t) (offset t + offset s)
  end.

Lemma assignment_identity_entrance a v :
  entrance identity_action a v=Some v.
Proof.
  destruct v; cbn [entrance identity_action keep increment].
  - reflexivity.
  - now rewrite Nat.sub_0_r.
Qed.

Lemma assignment_stage_apply_exact rho s :
  assignment_apply rho (stage s)=Some (stage (assignment_stage_map rho s)).
Proof.
  change (checked (boundary_leaf (assignment_boundary rho) identity_action (StageCoord Atom s)) =
    Some (stage (assignment_stage_map rho s))).
  destruct s as [[n|v] off]; [reflexivity|].
  cbn [boundary_leaf coord_ref base].
  rewrite assignment_identity_entrance.
  cbn [assignment_boundary image_as_tm lift_image path_depth identity_action increment fst].
  unfold assignment_stage_map; cbn [base offset].
  destruct (rho Stage v) as [[j|[x|i]] k]; try reflexivity.
  change (checked (Some (stage (mkStage (StageVar (BVar (i+0))) (k+off)))) =
    Some (stage (mkStage (StageVar (BVar i)) (k+off)))).
  now rewrite Nat.add_0_r.
Qed.

Theorem assignment_stage_map_exact rho s :
  assignment_stage rho s=Some (assignment_stage_map rho s).
Proof. unfold assignment_stage; now rewrite assignment_stage_apply_exact. Qed.

Theorem assignment_stage_decl_map_exact rho d :
  assignment_stage_decl rho d=Some (map_stage_decl (assignment_stage_map rho) d).
Proof.
  unfold assignment_stage_decl,map_stage_decl.
  rewrite assignment_stage_map_exact.
  assert (E:forall ls, map_opt (assignment_stage rho) ls=Some (map (assignment_stage_map rho) ls)).
  { induction ls; [reflexivity|].
    cbn [map_opt map]; now rewrite assignment_stage_map_exact,IHls. }
  cbn [bind_opt]; now rewrite E.
Qed.

Definition assignment_pull_free (rho:Assignment) F B x :=
  eval_stage F B (rho Stage (FVar x)).
Definition assignment_pull_local (rho:Assignment) F B i :=
  eval_stage F B (rho Stage (BVar i)).

Lemma assignment_stage_eval rho F B s :
  eval_stage F B (assignment_stage_map rho s)=
  eval_stage (assignment_pull_free rho F B) (assignment_pull_local rho F B) s.
Proof.
  destruct s as [[n|[x|i]] off]; [reflexivity| |];
    unfold assignment_stage_map,assignment_pull_free,assignment_pull_local,eval_stage,ord_add;
    cbn [base offset];
    [destruct (rho Stage (FVar x)) as [[n|[y|j]] k]|
     destruct (rho Stage (BVar i)) as [[n|[y|j]] k]];
    cbn [base offset ord_tier ord_fin]; f_equal; lia.
Qed.

Lemma assignment_lookup_local_total {A} (f:A->A) L i :
  i < length L -> exists d, lookup_local f L i=Some d.
Proof.
  revert i; induction L as [|x xs IH]; intros [|i] Hi; simpl in *; try lia.
  - now exists (f x).
  - destruct (IH i) as [d E]; [lia|]. rewrite E. now exists (f d).
Qed.

Lemma assignment_stage_member_image C D rho v d :
  TypedAssignment C D rho -> declared_lookup C Stage v=Some d ->
  Member D Stage (map_stage_decl (assignment_stage_map rho) d) (rho Stage v).
Proof.
  intros [_ [_ H]] HL.
  destruct (H Stage v d HL) as [e [E HM]].
  change (assignment_stage_decl rho d=Some e) in E.
  rewrite assignment_stage_decl_map_exact in E; inversion E; subst; exact HM.
Qed.

Lemma assignment_stage_wf rho C D s :
  TypedAssignment C D rho -> StageWf C s -> StageWf D (assignment_stage_map rho s).
Proof.
  intros H [Hs Hfree].
  destruct s as [[n|[x|i]] off].
  - split; [reflexivity|exact I].
  - destruct Hfree as [d [_ HD]].
    pose proof (assignment_stage_member_image _ _ _ (FVar x) d H HD) as [_ [HM _]].
    unfold assignment_stage_map; cbn [base offset]; destruct (rho Stage (FVar x)) as [b k]; exact HM.
  - change ((i <? depth_stage C)=true) in Hs. apply Nat.ltb_lt in Hs.
    destruct (assignment_lookup_local_total (lift_decl 1 0) (local_decls (stages C)) i Hs) as [d HD].
    pose proof (assignment_stage_member_image _ _ _ (BVar i) d H HD) as [_ [HM _]].
    unfold assignment_stage_map; cbn [base offset]; destruct (rho Stage (BVar i)) as [b k]; exact HM.
Qed.

Lemma assignment_stage_valid_pullback C D rho F B :
  TypedAssignment C D rho -> ValidStageVal D F B ->
  ValidStageVal C (assignment_pull_free rho F B) (assignment_pull_local rho F B).
Proof.
  intros HT HV.
  set (G:=assignment_pull_free rho F B).
  set (H:=assignment_pull_local rho F B).
  assert (E:forall s, eval_stage F B (assignment_stage_map rho s)=eval_stage G H s)
    by (intro s; apply assignment_stage_eval).
  split.
  - intros x d Hlt HL.
    pose proof (assignment_stage_member_image _ _ _ (FVar x) d HT HL) as [_ [_ [_ HS]]].
    specialize (HS F B HV).
    apply (proj1 (sat_decl_closed_local G H (fun _=>ord_zero) x d (G x)
      (proj2 (stage_lookup_key _ _ _ (proj1 HT) HL)))).
    apply (proj1 (sat_decl_stage_action _ _ _ _ _ _ _ E)); exact HS.
  - intros i d Hi HL.
    pose proof (assignment_stage_member_image _ _ _ (BVar i) d HT HL) as [_ [_ [_ HS]]].
    apply (proj1 (sat_decl_stage_action _ _ _ _ _ _ _ E)); now apply HS.
Qed.

Theorem typed_assignment_stage_action C D rho :
  TypedAssignment C D rho -> StageMembershipAction C D (assignment_stage_map rho).
Proof.
  intro HT; constructor.
  - intros s H; eapply assignment_stage_wf; eauto.
  - intros F B HV. exists (assignment_pull_free rho F B),(assignment_pull_local rho F B).
    split; [eapply assignment_stage_valid_pullback; eauto|apply assignment_stage_eval].
Qed.

Corollary typed_assignment_stage_formation C D rho d r :
  TypedAssignment C D rho -> Formation C Stage d r ->
  Formation D Stage (map_stage_decl (assignment_stage_map rho) d) (assignment_stage_map rho r).
Proof.
  intros HA [_ [-> HI]]. split; [exact (proj1 (proj2 HA))|].
  split; [reflexivity|]. eapply stage_action_formation; [apply typed_assignment_stage_action; exact HA|exact HI].
Qed.

Corollary typed_assignment_stage_member C D rho d p :
  TypedAssignment C D rho -> Member C Stage d p ->
  Member D Stage (map_stage_decl (assignment_stage_map rho) d) (assignment_stage_map rho p).
Proof.
  intros HA [_ HM]; split; [exact (proj1 (proj2 HA))|].
  eapply stage_action_member; [apply typed_assignment_stage_action; exact HA|exact HM].
Qed.

