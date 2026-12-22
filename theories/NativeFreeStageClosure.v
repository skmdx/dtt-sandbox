(** Free stage instantiation by literal ordinal values. A foundation for
    extending the locally open SN theorem to contexts with free declarations. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeCanonicityScope NativeCanonicityShapes
  NativeReducibility NativeClosureCongruence.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition clear_free_stage (x : Depth) : Depth :=
  fun a => match a with Free Stage => 0 | _ => x a end.
Definition stage_free_images (F : D -> ord_w2) x := stage (literal_stage (F x)).
Definition close_free_stage F M := subst_free Stage (stage_free_images F) M.

Lemma clear_free_stage_action sh x a :
  clear_free_stage (run_action (shape_action sh) x) a =
  run_action (shape_action sh) (clear_free_stage x) a.
Proof.
  destruct sh as [mode|b r|axis], a as [[]|[]]; try reflexivity;
  destruct mode as [[s t]|]; reflexivity.
Qed.
Lemma free_stage_action_drop sh x :
  keep (shape_action sh) (Free Stage)=false ->
  depth_le (run_action (shape_action sh) x) (run_action (shape_action sh) (clear_free_stage x)).
Proof.
  intros H [[]|[]]; try reflexivity.
  unfold run_action. rewrite H. reflexivity.
Qed.

Lemma free_stage_leaf_scoped F a x hd :
  coord_scoped a x hd = true ->
  exists U, free_leaf Stage (stage_free_images F) tt hd = Some U /\
    scoped a (clear_free_stage x) U = true.
Proof.
  destruct a,hd as [[] [[k|[y|i]] off]|[y|i]]; simpl; intros H; try discriminate;
  try solve [eexists; split; [reflexivity|exact H]].
  all: unfold stage_free_images,literal_stage; destruct (F y); eexists; split; reflexivity.
Qed.

Lemma free_stage_raw_scoped F M : forall a x,
  scoped a x M=true ->
  exists U, subst_free_raw Stage (stage_free_images F) M=Some U /\ scoped a (clear_free_stage x) U=true.
Proof.
  induction M as [hd|c M Hall IH] using tape_ind; intros a x H.
  - apply (free_stage_leaf_scoped F a x hd H).
  - destruct a; [destruct M; discriminate|].
    rewrite scoped_prepend in H. apply andb_true_iff in H as [Hc HM].
    apply andb_true_iff in Hc as [Ha Hargs].
    assert (E : exists ys,
       map_opt (subst_free_raw Stage (stage_free_images F)) (args c)=Some ys /\
       length ys=length (args c) /\
       forallb (scoped (argument_sort (shape c)) (clear_free_stage x)) ys=true).
    { clear Ha HM IH; revert Hargs; induction Hall as [|t ts Ht Hts IHts]; intros Hargs.
      - exists []; repeat split; reflexivity.
      - simpl in Hargs; apply andb_true_iff in Hargs as [Ht' Hts'].
        destruct (Ht _ _ Ht') as [u [Eu Hu]].
        destruct (IHts Hts') as [us [Eus [Hl Hus]]].
        exists (u::us); simpl. rewrite Eu,Eus; simpl; rewrite Hl,Hu,Hus; auto. }
    destruct E as [ys [Eys [Hlen Hys]]].
    unfold subst_free_raw. rewrite edit_prepend.
    change (map_opt (edit (advance_free Stage) (free_leaf Stage (stage_free_images F)) tt) (args c)=Some ys) in Eys.
    rewrite Eys; cbn [bind_opt].
    unfold advance_free. destruct (keep (shape_action (shape c)) (Free Stage)) eqn:Hkeep.
    + destruct (IH _ _ HM) as [N [EN HN]].
      unfold subst_free_raw,advance_free in EN. rewrite EN. exists (with_args ys c |>> N); split; [reflexivity|].
      rewrite scoped_prepend; cbn [shape args with_args]; rewrite Hlen,Ha,Hys; simpl.
      eapply scoped_mono_native; [|exact HN]. intro b; rewrite clear_free_stage_action; lia.
    + exists (with_args ys c |>> M); split; [reflexivity|].
      rewrite scoped_prepend; cbn [shape args with_args]; rewrite Hlen,Ha,Hys; simpl.
      eapply scoped_mono_native; [|exact HM]. apply free_stage_action_drop; exact Hkeep.
Qed.

Theorem close_free_stage_scoped F M a x :
  scoped a x M=true ->
  exists U, close_free_stage F M=Some U /\ scoped a (clear_free_stage x) U=true.
Proof.
  intro H. destruct (free_stage_raw_scoped F M a x H) as [U [E HU]].
  exists U; split; [|exact HU].
  unfold close_free_stage,subst_free,checked; rewrite E; cbn [bind_opt].
  rewrite (scoped_structural _ _ _ HU); reflexivity.
Qed.
