(** * Genuine single contractions, without reflexive parallel scheduling.
    Beta contracts an actual peeled lambda; seal erases an actual seal.
    Congruence contracts exactly one continuation or side branch. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes NativeCanonicity AlgebraicRegression.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Inductive Contract1 : tm -> tm -> Prop :=
| contract1_seal mode M : Contract1 (cell_seal mode |>> M) M
| contract1_beta a p M B R :
    peel a M = Some B -> sub a p 0 B = Some R ->
    Contract1 (cell_apply a p |>> M) R
| contract1_tail c M N :
    Contract1 M N -> Contract1 (c |>> M) (c |>> N)
| contract1_arg sh pre post p q M :
    Contract1 p q ->
    Contract1 (mkCell sh (pre ++ p :: post) |>> M) (mkCell sh (pre ++ q :: post) |>> M).

Inductive ContractSteps : tm -> tm -> Prop :=
| cs_refl M : ContractSteps M M
| cs_next M N P : Contract1 M N -> ContractSteps N P -> ContractSteps M P.

Lemma contract_steps_trans M N P :
 ContractSteps M N -> ContractSteps N P -> ContractSteps M P.
Proof. induction 1; eauto using cs_next. Qed.
Lemma contract_step_one M N : Contract1 M N -> ContractSteps M N.
Proof. intros; eapply cs_next; [eassumption|constructor]. Qed.
Lemma contract_steps_tail c M N :
 ContractSteps M N -> ContractSteps (c |>> M) (c |>> N).
Proof. induction 1; eauto using cs_next,cs_refl,contract1_tail. Qed.
Lemma contract_steps_arg sh pre post p q M :
 ContractSteps p q -> ContractSteps (mkCell sh (pre ++ p :: post) |>> M) (mkCell sh (pre ++ q :: post) |>> M).
Proof. induction 1; eauto using cs_next,cs_refl,contract1_arg. Qed.

Lemma scoped_arguments_refl a x xs :
 free_small x -> forallb (scoped a x) xs = true -> Forall2 Step xs xs.
Proof.
 intros Hsmall H. apply forall2_self, Forall_forall. intros p Hp.
 eapply scoped_reflexive_native; [exact Hsmall|eapply forallb_forall; eauto].
Qed.

Lemma contract1_sound M N :
 Contract1 M N -> forall a x, free_small x -> scoped a x M = true -> Step M N.
Proof.
 induction 1 as [mode M|a p M B R Hpeel Hsub|c M N Hstep IH|sh pre post p q M HS IH];
 intros a' x Hsmall Hscope; destruct a'; try solve [destruct M; discriminate].
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hscope) as [Ha Hs].
   rewrite scoped_prepend in Hscope. apply andb_true_iff in Hscope as [_ HM].
   eapply (step_cell (Seal mode) [] [] M M M); [exact Ha|exact Hs|constructor| |].
   + eapply scoped_reflexive_native; [apply free_small_action; exact Hsmall|exact HM].
   + right; left; split; reflexivity.
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hscope) as [Ha Hs].
   apply scoped_application_native in Hscope as [Hp HM].
   eapply (step_cell (Negative a) [p] [p] M M R); [exact Ha|exact Hs| | |].
   + constructor; [eapply scoped_reflexive_native; eauto|constructor].
   + eapply scoped_reflexive_native; eauto.
   + right; right; exists a,p,p,B; repeat split; auto. rewrite Hpeel; discriminate.
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hscope) as [Ha Hs].
   rewrite scoped_prepend in Hscope. apply andb_true_iff in Hscope as [H Hm].
   apply andb_true_iff in H as [_ Hxs].
   destruct c as [sh xs]. cbn in *.
   eapply (step_cell sh xs xs M N (mkCell sh xs |>> N)); [exact Ha|exact Hs| | |left; reflexivity].
   + eapply scoped_arguments_refl; eauto.
   + eapply IH; [apply free_small_action; exact Hsmall|exact Hm].
 - pose proof (scoped_cell_side_native _ _ _ Hsmall Hscope) as [Ha Hs].
   rewrite scoped_prepend in Hscope. apply andb_true_iff in Hscope as [H Hm].
   apply andb_true_iff in H as [_ Hxs].
   cbn [shape args] in Hxs,Hm,Ha,Hs.
   rewrite forallb_app in Hxs. apply andb_true_iff in Hxs as [Hpre Hrest].
   cbn [forallb] in Hrest. apply andb_true_iff in Hrest as [Hp Hpost].
   eapply (step_cell sh (pre ++ p :: post) (pre ++ q :: post) M M (mkCell sh (pre ++ q :: post) |>> M));
     [exact Ha|exact Hs| | |left; reflexivity].
   + apply Forall2_app; [apply scoped_arguments_refl with (a:=argument_sort sh) (x:=x); assumption|].
     constructor; [eapply IH; eauto|apply scoped_arguments_refl with (a:=argument_sort sh) (x:=x); assumption].
   + eapply scoped_reflexive_native; [apply free_small_action; exact Hsmall|exact Hm].
Qed.

Corollary contract1_raw_sound M N : raw_wf M -> Contract1 M N -> Step M N.
Proof.
 intros [s [t H]] HS. apply (contract1_sound _ _ HS Term (depth4 1 s 1 t)); [intros []; apply Nat.le_refl|exact H].
Qed.

Lemma contract_steps_args sh xs ys :
 Forall2 ContractSteps xs ys -> forall pre M,
 ContractSteps (mkCell sh (pre ++ xs) |>> M) (mkCell sh (pre ++ ys) |>> M).
Proof.
 intros H; induction H as [|p q xs ys Hpq Hrest IH]; intros pre M; [constructor|].
 eapply contract_steps_trans.
 - exact (contract_steps_arg sh pre xs p q M Hpq).
 - specialize (IH (pre ++ [q]) M).
   rewrite <- !app_assoc in IH; exact IH.
Qed.
Lemma contract_steps_all_args sh xs ys M :
 Forall2 ContractSteps xs ys ->
 ContractSteps (mkCell sh xs |>> M) (mkCell sh ys |>> M).
Proof. intro H; apply (contract_steps_args _ _ _ H []). Qed.

Lemma contract_forall2_length {A B} (R : A -> B -> Prop) xs ys :
 Forall2 R xs ys -> length xs = length ys.
Proof. induction 1; simpl; congruence. Qed.

Theorem parallel_sequentializes M N : Step M N -> ContractSteps M N.
Proof.
 induction 1 as [hd|sh xs ys M N out Ha Hs Hargs IHargs Hmn IHmn Hout] using Step_ind_full.
 - constructor.
 - eapply contract_steps_trans; [eapply contract_steps_all_args; exact IHargs|].
   eapply contract_steps_trans; [eapply contract_steps_tail; exact IHmn|].
   destruct Hout as [->|[[Hseal ->]|[a [p [p' [B [Esh [Exs [Eys [Horig [Hpeel Hsub]]]]]]]]]]].
   + constructor.
   + destruct sh as [mode|b r|a]; try discriminate.
     cbn [arity_ok] in Ha. apply Nat.eqb_eq in Ha.
     pose proof (contract_forall2_length _ _ _ Hargs) as Hlen.
     destruct ys; [|simpl in Hlen; lia].
     apply contract_step_one, contract1_seal.
   + subst sh xs ys. apply contract_step_one. eapply contract1_beta; eauto.
Qed.

Lemma parallel_steps_sequentialize M N : Steps M N -> ContractSteps M N.
Proof. induction 1 as [t|t u v H1 H2 IH]. - constructor. - eapply (contract_steps_trans t u v); [apply parallel_sequentializes; exact H1|exact IH]. Qed.

Definition ContractSN (M : tm) := Acc (fun N M => Contract1 M N) M.

Lemma contract1_loop_not_sn M : Contract1 M M -> ~ ContractSN M.
Proof.
 intros H Hacc. induction Hacc as [M Hacc IH]. apply (IH M); exact H.
Qed.

Definition omega_fun := cell_term Lambda (U 0) |>> cell_apply Term (var (BVar 0)) |>> var (BVar 0).
Definition omega_self := cell_apply Term omega_fun |>> omega_fun.
Example omega_self_contracts : Contract1 omega_self omega_self.
Proof. unfold omega_self; eapply contract1_beta; reflexivity. Qed.
Example omega_self_not_sn : ~ ContractSN omega_self.
Proof. apply contract1_loop_not_sn, omega_self_contracts. Qed.
Example omega_self_scoped : scoped Term (depth4 0 0 0 0) omega_self = true.
Proof. reflexivity. Qed.

Lemma universe_contract_normal s : forall M, ~ Contract1 (univ s) M.
Proof. intros M H; inversion H; destruct M0; discriminate. Qed.

Example strict_under_binder_seal :
 Contract1 (cell_term Lambda (U 0) |>> cell_seal None |>> U 0)
           (cell_term Lambda (U 0) |>> U 0).
Proof. apply contract1_tail, contract1_seal. Qed.

Example strict_in_annotation :
 Contract1 (cell_term Lambda (cell_seal None |>> U 0) |>> U 0)
           (cell_term Lambda (U 0) |>> U 0).
Proof. exact (contract1_arg (Positive Trm Lambda) [] [] _ _ _ (contract1_seal None (U 0))). Qed.

Definition strict_stage_fun :=
 cell_stage Lambda false (level 1) [] |>> univ (mkStage (StageVar (BVar 0)) 0).
Example strict_stage_beta :
 Contract1 (cell_apply Stage (stage (level 0)) |>> strict_stage_fun) (U 0).
Proof. eapply contract1_beta; reflexivity. Qed.

(** * Constructive finite branching for genuine native contraction. *)
From Stdlib Require Import List Arith Bool.
From VTape Require Import AlgebraicKernel NativeCanonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60, right associativity).

Definition root_contracts (c : Cell tm) (M : tm) : list tm :=
  match shape c, args c with
  | Seal _, [] => [M]
  | Negative a, [p] =>
      match peel a M with
      | Some B => match sub a p 0 B with Some U => [U] | None => [] end
      | None => []
      end
  | _,_ => []
  end.

Fixpoint replace_each (f : tm -> list tm) (xs : list tm) : list (list tm) :=
  match xs with
  | [] => []
  | p::ps => map (fun q => q::ps) (f p) ++ map (cons p) (replace_each f ps)
  end.

(** Enumerate one modified child using its already computed successors. *)
Fixpoint replace_each_results (xs : list tm) (rs : list (list tm)) : list (list tm) :=
  match xs,rs with
  | p::ps, qs::rest =>
      map (fun q => q::ps) qs ++ map (cons p) (replace_each_results ps rest)
  | _,_ => []
  end.
Lemma replace_each_results_map f xs :
  replace_each_results xs (map f xs)=replace_each f xs.
Proof. induction xs; simpl; [reflexivity|now rewrite IHxs]. Qed.

Definition contract_successors (t : tm) : list tm :=
  tape_para (fun _ => [])
    (fun c rs m r =>
      root_contracts c m ++ map (prepend c) r ++
      map (fun ys => with_args ys c |>> m) (replace_each_results (args c) rs)) t.

Lemma contract_successors_prepend c M :
  contract_successors (c |>> M) =
    root_contracts c M ++ map (prepend c) (contract_successors M) ++
    map (fun ys => with_args ys c |>> M) (replace_each contract_successors (args c)).
Proof. unfold contract_successors at 1. rewrite tape_para_prepend. cbn beta.
  now rewrite replace_each_results_map. Qed.

Lemma replace_each_spec f xs ys :
  In ys (replace_each f xs) <->
  exists pre p post q, xs = pre ++ p::post /\ ys = pre ++ q::post /\ In q (f p).
Proof.
  revert ys; induction xs as [|x xs IH]; intro ys; simpl.
  - split; [contradiction|intros [pre [p [post [q [E _]]]]]; destruct pre; discriminate].
  - rewrite in_app_iff, !in_map_iff. split.
    + intros [[q [<- HQ]]|[zs [<- HZ]]].
      * exists [],x,xs,q; simpl; auto.
      * apply IH in HZ as [pre [p [post [q [E [F G]]]]]].
        exists (x::pre),p,post,q; simpl; subst; auto.
    + intros [[|h pre] [p [post [q [E [F G]]]]]]; simpl in E,F.
      * inversion E; subst; left; exists q; auto.
      * inversion E; subst; right. exists (pre ++ q::post).
        split; [reflexivity|apply IH; eauto 8].
Qed.

Lemma root_contracts_sound c M U : In U (root_contracts c M) -> Contract1 (c |>> M) U.
Proof.
  destruct c as [sh xs], sh as [mode|b r|a]; simpl; try solve [intros []].
  - destruct xs; simpl; try solve [intros []]. intros [<-|[]]; constructor.
  - destruct xs as [|p [|q xs]]; simpl; try solve [intros []].
    cbn [root_contracts shape args].
    destruct (peel a M) as [B|] eqn:E; [|intros []].
    destruct (sub a p 0 B) as [R|] eqn:F; [|intros []].
    intros [<-|[]]; eapply contract1_beta; eauto.
Qed.

Theorem contract_successors_sound t :
  forall u, In u (contract_successors t) -> Contract1 t u.
Proof.
  induction t as [hd|c M IHargs IHM] using tape_ind; intros u H.
  - contradiction.
  - rewrite contract_successors_prepend, !in_app_iff in H.
    destruct H as [H|[H|H]].
    + eapply root_contracts_sound; eauto.
    + apply in_map_iff in H as [N [<- HN]]; apply contract1_tail; auto.
    + apply in_map_iff in H as [ys [<- Hys]].
      apply replace_each_spec in Hys as [pre [p [post [q [E [F G]]]]]].
      assert (HP : In p (args c)).
      { rewrite E; apply in_or_app; right; left; reflexivity. }
      apply Forall_forall with (x:=p) in IHargs; [|exact HP].
      destruct c as [sh xs]; simpl in E,F. rewrite E,F; apply contract1_arg; eauto.
Qed.

Theorem contract_successors_complete t u :
  Contract1 t u -> In u (contract_successors t).
Proof.
  induction 1 as [mode M|a p M B R Hpeel Hsub|c M N Hc IH|sh pre post p q M Hc IH];
    rewrite contract_successors_prepend, !in_app_iff.
  - left; simpl; auto.
  - left; cbn [root_contracts cell_apply args shape]. rewrite Hpeel,Hsub; simpl; auto.
  - right; left; apply in_map; exact IH.
  - right; right; apply in_map_iff.
    exists (pre++q::post); split; [reflexivity|].
    apply replace_each_spec; exists pre,p,post,q; simpl; auto.
Qed.

Theorem contract_successors_exact t u :
  In u (contract_successors t) <-> Contract1 t u.
Proof. split; [apply contract_successors_sound|apply contract_successors_complete]. Qed.

Definition ContractNormal t := forall u, ~ Contract1 t u.
Theorem contraction_or_normal t : ContractNormal t \/ exists u, Contract1 t u.
Proof.
  destruct (contract_successors t) as [|u us] eqn:E.
  - left; intros u H; apply contract_successors_complete in H; rewrite E in H; contradiction.
  - right; exists u; apply contract_successors_sound; rewrite E; left; reflexivity.
Qed.

Theorem contract_normal_dec t : {ContractNormal t} + {exists u, Contract1 t u}.
Proof.
  destruct (contract_successors t) as [|u us] eqn:E.
  - left; intros u H; apply contract_successors_complete in H; rewrite E in H; contradiction.
  - right; exists u; apply contract_successors_sound; rewrite E; left; reflexivity.
Qed.
