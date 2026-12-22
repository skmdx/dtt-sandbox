(** * Constructive finite branching for genuine native contraction. *)
From Stdlib Require Import List Arith Bool.
From VTape Require Import AlgebraicKernel NativeStrictReduction NativeCanonicity.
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

Fixpoint contract_successors (t : tm) : list tm :=
  let fix go_args (xs : list tm) : list (list tm) :=
    match xs with
    | [] => []
    | p::ps => map (fun q => q::ps) (contract_successors p) ++ map (cons p) (go_args ps)
    end in
  let fix go_cells (cs : list (Cell tm)) (hd : Coord) : list tm :=
    match cs with
    | [] => []
    | c::rest =>
        let M := Node rest hd in
        root_contracts c M ++ map (prepend c) (go_cells rest hd) ++
          map (fun ys => with_args ys c |>> M) (go_args (args c))
    end in
  match t with Node cs hd => go_cells cs hd end.

Lemma contract_successors_prepend c M :
  contract_successors (c |>> M) =
    root_contracts c M ++ map (prepend c) (contract_successors M) ++
    map (fun ys => with_args ys c |>> M) (replace_each contract_successors (args c)).
Proof.
  destruct M; cbn [contract_successors prepend].
  assert (E : forall xs, (fix go_args (xs : list tm) : list (list tm) :=
    match xs with
    | [] => []
    | p::ps => map (fun q => q::ps) (contract_successors p) ++ map (cons p) (go_args ps)
    end) xs = replace_each contract_successors xs).
  { induction xs; simpl; [reflexivity|now rewrite IHxs]. }
  now rewrite E.
Qed.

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
