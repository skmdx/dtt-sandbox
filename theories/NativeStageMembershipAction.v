(** Common semantic transport of stage formation, membership, and order.
    A single valuation pullback transports every expression of a domain. *)
From Stdlib Require Import List.
From VTape Require Import AlgebraicKernel.
Import ListNotations Algebraic.

(** A semantic action on stage membership: one target valuation pulls
    back to a single source valuation, agreeing on every stage image.
    In particular the same pullback works for all bounds of a domain. *)
Record StageMembershipAction (C D : Context) (f : StageExpr -> StageExpr) : Prop := {
  stage_action_wf : forall s, StageWf C s -> StageWf D (f s);
  stage_action_pullback : forall F B, ValidStageVal D F B ->
    exists G H, ValidStageVal C G H /\
      forall s, eval_stage F B (f s)=eval_stage G H s
}.

Definition map_stage_decl (f : StageExpr -> StageExpr) (d : StageDecl) : StageDecl :=
  mkDecl (limiting d) (f (upper d)) (map f (lowers d)).
Lemma map_stage_decl_id d : map_stage_decl (fun s=>s) d=d.
Proof. destruct d; unfold map_stage_decl; simpl; now rewrite map_id. Qed.
Lemma stage_action_decl_wf C D f d :
  StageMembershipAction C D f -> StageDeclWf C d -> StageDeclWf D (map_stage_decl f d).
Proof.
  intros H [Hu Hl]; split; cbn [map_stage_decl upper lowers].
  - now apply (stage_action_wf _ _ _ H).
  - rewrite Forall_map. eapply Forall_impl; [|exact Hl].
    intros s Hs; now apply (stage_action_wf _ _ _ H).
Qed.
Lemma sat_decl_stage_action F B G H f v d :
  (forall s, eval_stage F B (f s)=eval_stage G H s) ->
  sat_decl F B v (map_stage_decl f d) <-> sat_decl G H v d.
Proof.
  intro E. unfold sat_decl,map_stage_decl; cbn [limiting upper lowers].
  rewrite E,Forall_map,!Forall_forall.
  setoid_rewrite E; reflexivity.
Qed.
Theorem stage_action_member C D f s d :
  StageMembershipAction C D f -> StageIn C s d ->
  StageIn D (f s) (map_stage_decl f d).
Proof.
  intros A [Hs [Hd Hval]]. split; [now apply (stage_action_wf _ _ _ A)|].
  split; [eapply stage_action_decl_wf; eauto|].
  intros F B HV. destruct (stage_action_pullback _ _ _ A F B HV) as [G [H [HG E]]].
  rewrite E. apply (proj2 (sat_decl_stage_action _ _ _ _ _ _ _ E)); auto.
Qed.
Theorem stage_action_formation C D f d :
  StageMembershipAction C D f -> Inhabited C d -> Inhabited D (map_stage_decl f d).
Proof.
  intros A [Hd HI]; split; [eapply stage_action_decl_wf; eauto|].
  intros F B HV. destruct (stage_action_pullback _ _ _ A F B HV) as [G [H [HG E]]].
  destruct (HI G H HG) as [v Hv]. exists v.
  exact (proj2 (sat_decl_stage_action _ _ _ _ _ _ _ E) Hv).
Qed.
Theorem stage_action_le C D f s t :
  StageMembershipAction C D f -> StageLe C s t -> StageLe D (f s) (f t).
Proof.
  intros A [Hs [Ht HV]]. split; [now apply (stage_action_wf _ _ _ A)|].
  split; [now apply (stage_action_wf _ _ _ A)|].
  intros F B HD. destruct (stage_action_pullback _ _ _ A F B HD) as [G [H [HG E]]].
  rewrite !E; auto.
Qed.
Theorem stage_action_lt C D f s t :
  StageMembershipAction C D f -> StageLt C s t -> StageLt D (f s) (f t).
Proof.
  intros A [Hs [Ht HV]]. split; [now apply (stage_action_wf _ _ _ A)|].
  split; [now apply (stage_action_wf _ _ _ A)|].
  intros F B HD. destruct (stage_action_pullback _ _ _ A F B HD) as [G [H [HG E]]].
  rewrite !E; auto.
Qed.
Theorem stage_action_compose C D E f g :
  StageMembershipAction C D f -> StageMembershipAction D E g ->
  StageMembershipAction C E (fun s => g (f s)).
Proof.
  intros A B; constructor.
  - intros s H; now apply (stage_action_wf _ _ _ B), (stage_action_wf _ _ _ A).
  - intros F V HV. destruct (stage_action_pullback _ _ _ B F V HV) as [G [W [HG Eg]]].
    destruct (stage_action_pullback _ _ _ A G W HG) as [R [S [HR Ef]]].
    exists R,S; split; [exact HR|]. intro s; now rewrite Eg,Ef.
Qed.

Lemma map_stage_decl_compose f g d :
  map_stage_decl g (map_stage_decl f d)=map_stage_decl (fun s=>g (f s)) d.
Proof. destruct d; unfold map_stage_decl; simpl; rewrite map_map; reflexivity. Qed.
