(** Quantifier elimination for finite difference logic over natural numbers.
    Atoms compare a variable plus a signed constant with another such expression.
    A quantified natural can be replaced by the last nonnegative breakpoint
    at or below it, because every atom has constant truth between breakpoints. *)
From Stdlib Require Import List ZArith Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Section DifferenceLogic.
Context {I : Type}.
Variable id_eqb : I -> I -> bool.

Record Affine := aff { variable : option I; displacement : Z }.
Definition azero := aff None 0.
Definition aval (env : I -> Z) (e : Affine) :=
  match variable e with Some i => env i | None => 0 end + displacement e.
Definition ashift (e : Affine) (z : Z) := aff (variable e) (displacement e + z).
Definition mentions (i : I) (e : Affine) :=
  match variable e with Some j => id_eqb i j | None => false end.
Definition setval (env : I -> Z) (i : I) (z : Z) j := if id_eqb i j then z else env j.
Definition replace_aff i e a :=
  if mentions i a then ashift e (displacement a) else a.

Inductive DiffFormula :=
| DTrue | DFalse
| DLe (a b : Affine)
| DAnd (p q : DiffFormula)
| DOr (p q : DiffFormula)
| DNot (p : DiffFormula).
Fixpoint holds env f : bool :=
  match f with
  | DTrue => true | DFalse => false
  | DLe a b => Z.leb (aval env a) (aval env b)
  | DAnd p q => holds env p && holds env q
  | DOr p q => holds env p || holds env q
  | DNot p => negb (holds env p)
  end.
Fixpoint replace_formula i e f :=
  match f with
  | DTrue => DTrue | DFalse => DFalse
  | DLe a b => DLe (replace_aff i e a) (replace_aff i e b)
  | DAnd p q => DAnd (replace_formula i e p) (replace_formula i e q)
  | DOr p q => DOr (replace_formula i e p) (replace_formula i e q)
  | DNot p => DNot (replace_formula i e p)
  end.
Lemma aval_ashift env e z : aval env (ashift e z) = aval env e + z.
Proof. destruct e as [[j|] c]; unfold aval,ashift; cbn; lia. Qed.
Lemma aval_mention env i z e :
  mentions i e = true -> aval (setval env i z) e = z + displacement e.
Proof. destruct e as [[j|] c]; unfold mentions,aval,setval; cbn; try discriminate. intros ->; reflexivity. Qed.
Lemma aval_absent env i z e :
  mentions i e = false -> aval (setval env i z) e = aval env e.
Proof. destruct e as [[j|] c]; unfold mentions,aval,setval; cbn; auto. intros ->; reflexivity. Qed.
Lemma replace_aff_eval env i e a :
  aval env (replace_aff i e a) = aval (setval env i (aval env e)) a.
Proof.
 unfold replace_aff. destruct (mentions i a) eqn:E.
 - rewrite aval_ashift,aval_mention by exact E; reflexivity.
 - rewrite aval_absent by exact E; reflexivity.
Qed.
Lemma replace_formula_eval env i e f :
  holds env (replace_formula i e f) = holds (setval env i (aval env e)) f.
Proof. induction f; cbn; now rewrite ?replace_aff_eval, ?IHf, ?IHf1, ?IHf2. Qed.

Definition atom_breaks i a b :=
  match mentions i a, mentions i b with
  | true,false => [ashift b (1 - displacement a)]
  | false,true => [ashift a (-displacement b)]
  | _,_ => []
  end.
Fixpoint breaks i f :=
  match f with
  | DLe a b => atom_breaks i a b
  | DAnd p q | DOr p q => breaks i p ++ breaks i q
  | DNot p => breaks i p
  | _ => []
  end.
Lemma atom_break_stable env i x y a b :
  (forall e, In e (atom_breaks i a b) -> (aval env e <= x <-> aval env e <= y)) ->
  holds (setval env i x) (DLe a b) = holds (setval env i y) (DLe a b).
Proof.
 intros H; cbn [holds]. unfold atom_breaks in H.
 destruct (mentions i a) eqn:Ha, (mentions i b) eqn:Hb;
 rewrite ?(aval_mention _ _ _ _ Ha), ?(aval_mention _ _ _ _ Hb),
         ?(aval_absent _ _ _ _ Ha), ?(aval_absent _ _ _ _ Hb);
 match goal with |- ?l = ?r => destruct l eqn:E; destruct r eqn:F; try reflexivity end;
 apply Z.leb_le in E || apply Z.leb_gt in E;
 apply Z.leb_le in F || apply Z.leb_gt in F; try lia.
 all: specialize (H _ (or_introl eq_refl)); rewrite aval_ashift in H; lia.
Qed.
Lemma breaks_stable env i x y f :
 (forall e, In e (breaks i f) -> (aval env e <= x <-> aval env e <= y)) ->
 holds (setval env i x) f = holds (setval env i y) f.
Proof.
 induction f; intros H; cbn in *; try reflexivity.
 - apply atom_break_stable; exact H.
 - rewrite IHf1,IHf2; auto; intros; apply H; apply in_or_app; auto.
 - rewrite IHf1,IHf2; auto; intros; apply H; apply in_or_app; auto.
 - now rewrite IHf.
Qed.

Fixpoint last_break env x es : Affine :=
  match es with
  | [] => azero
  | e :: rest =>
      let r := last_break env x rest in
      if (aval env e <=? x) && (aval env r <=? aval env e) then e else r
  end.
Lemma last_break_in env x es : In (last_break env x es) (azero::es).
Proof.
 induction es as [|e es IH]; cbn [last_break].
 - now left.
 - destruct (_ && _); simpl; auto. simpl in IH; tauto.
Qed.
Lemma last_break_range env x es :
  0<=x -> 0<=aval env (last_break env x es)<=x.
Proof.
 intro Hx; induction es as [|e es IH]; cbn [last_break]; [cbn; lia|].
 destruct (_ && _) eqn:E; [apply andb_true_iff in E as [E F]; apply Z.leb_le in E; apply Z.leb_le in F; lia|exact IH].
Qed.
Lemma last_break_max env x es :
  forall e, In e es -> aval env e <= x -> aval env e <= aval env (last_break env x es).
Proof.
 induction es as [|a es IH]; intros e He Hx; [contradiction|].
 cbn [last_break]; destruct (_ && _) eqn:E.
 - apply andb_true_iff in E as [_ E]; apply Z.leb_le in E.
   destruct He as [<-|He]; [lia|specialize (IH e He Hx); lia].
 - destruct He as [<-|He]; [|now apply IH].
   apply andb_false_iff in E as [E|E]; [apply Z.leb_gt in E; lia|apply Z.leb_gt in E; lia].
Qed.
Fixpoint any_formula fs :=
  match fs with [] => DFalse | f::rest => DOr f (any_formula rest) end.
Lemma any_formula_spec env fs :
  holds env (any_formula fs) = true <-> exists f, In f fs /\ holds env f = true.
Proof.
 induction fs; [cbn; split; [discriminate|intros [f [H _]]; contradiction]|].
 cbn. rewrite orb_true_iff, IHfs. firstorder congruence.
Qed.
Definition exists_nat i f :=
  any_formula (map (fun e => DAnd (DLe azero e) (replace_formula i e f)) (azero :: breaks i f)).
Theorem exists_nat_correct env i f :
  holds env (exists_nat i f) = true <->
  exists x, 0<=x /\ holds (setval env i x) f = true.
Proof.
 unfold exists_nat; rewrite any_formula_spec; split.
 - intros [g [Hg H]]. apply in_map_iff in Hg as [e [<- _]].
   cbn [holds] in H. rewrite andb_true_iff, Z.leb_le, replace_formula_eval in H.
   exists (aval env e); exact H.
 - intros [x [Hx H]]. set (e := last_break env x (breaks i f)).
   exists (DAnd (DLe azero e) (replace_formula i e f)); split.
   + apply in_map_iff; exists e; split; [reflexivity|unfold e; apply last_break_in].
   + cbn [holds]. rewrite andb_true_iff,Z.leb_le,replace_formula_eval.
     pose proof (last_break_range env x (breaks i f) Hx) as Hr.
     fold e in Hr. change (0 <= aval env e /\ holds (setval env i (aval env e)) f = true); split; [lia|].
     rewrite <- H. symmetry. apply breaks_stable.
     intros a Ha; split; intro Hle.
     * unfold e; apply last_break_max; assumption.
     * lia.
Qed.
Definition forall_nat i f := DNot (exists_nat i (DNot f)).
Theorem forall_nat_correct env i f :
  holds env (forall_nat i f) = true <->
  forall x, 0<=x -> holds (setval env i x) f = true.
Proof.
 unfold forall_nat. cbn [holds]. rewrite negb_true_iff.
 split.
 - intros H x Hx. destruct (holds (setval env i x) f) eqn:E; auto.
   assert (K : holds env (exists_nat i (DNot f)) = true).
   { apply exists_nat_correct. exists x; split; auto. cbn; now rewrite E. }
   congruence.
 - intros H. destruct (holds env (exists_nat i (DNot f))) eqn:E; auto.
   apply exists_nat_correct in E as [x [Hx E]]. cbn in E. rewrite (H x Hx) in E; discriminate.
Qed.

Fixpoint forall_nats ids f :=
  match ids with [] => f | i::rest => forall_nat i (forall_nats rest f) end.
Hypothesis id_eqb_spec : forall i j, id_eqb i j = true <-> i=j.
Lemma setval_same env i x : setval env i x i = x.
Proof. unfold setval; rewrite (proj2 (id_eqb_spec i i) eq_refl); reflexivity. Qed.
Lemma setval_other env i j x : i<>j -> setval env i x j = env j.
Proof. intro H; unfold setval. destruct (id_eqb i j) eqn:E; auto. apply id_eqb_spec in E; contradiction. Qed.
Definition id_dec (i j:I) : {i=j}+{i<>j}.
Proof. destruct (id_eqb i j) eqn:E.
 - left; now apply id_eqb_spec.
 - right; intro K; subst; rewrite (proj2 (id_eqb_spec _ _) eq_refl) in E; discriminate.
Defined.
Lemma holds_ext env target f :
  (forall j, target j = env j) -> holds target f = holds env f.
Proof.
 intro H; induction f; cbn; try congruence.
 destruct a as [[j|] u],b as [[k|] v]; unfold aval; cbn; now rewrite ?H.
Qed.
Theorem forall_nats_correct env ids f :
  holds env (forall_nats ids f) = true <->
  forall target, (forall i, In i ids -> 0<=target i) ->
    (forall i, ~In i ids -> target i = env i) -> holds target f = true.
Proof.
 revert env; induction ids as [|i ids IH]; intro env; cbn [forall_nats].
 - split.
   + intros H target _ E. rewrite (holds_ext env target f); auto.
   + intros H. apply (H env); intros; [contradiction|reflexivity].
 - rewrite forall_nat_correct. split.
   + intros H target Hnon Hsame. apply (proj1 (IH (setval env i (target i))) (H (target i) (Hnon i (or_introl eq_refl))) target).
     * intros; apply Hnon; now right.
     * intros j Hj. destruct (id_dec i j) as [->|Hne].
       -- now rewrite setval_same.
       -- rewrite setval_other by assumption. apply Hsame. intros [K|K]; contradiction.
   + intros H x Hx. apply IH. intros target Hnon Hsame.
     apply H.
     * intros j [<-|Hj]; [|now apply Hnon].
       destruct (in_dec id_dec i ids) as [Hin|Hout].
       -- now apply Hnon.
       -- rewrite Hsame by exact Hout. now rewrite setval_same.
     * intros j Hj. rewrite Hsame; [apply setval_other; intro K; apply Hj; now left|intro K; apply Hj; now right].
Qed.
Definition aff_vars e := match variable e with Some i => [i] | None => [] end.
Fixpoint formula_vars f :=
  match f with
  | DLe a b => aff_vars a ++ aff_vars b
  | DAnd p q | DOr p q => formula_vars p ++ formula_vars q
  | DNot p => formula_vars p | _ => []
  end.
Lemma aval_support env target e :
  (forall i, In i (aff_vars e) -> target i = env i) -> aval target e = aval env e.
Proof. destruct e as [[i|] c]; cbn; auto. unfold aval; cbn; intros H; now rewrite H by (left; reflexivity). Qed.
Lemma holds_support env target f :
 (forall i, In i (formula_vars f) -> target i = env i) -> holds target f = holds env f.
Proof.
 induction f; intro H; cbn in *; try reflexivity.
 - rewrite (aval_support env target a),(aval_support env target b); auto; intros; apply H; apply in_or_app; auto.
 - rewrite IHf1,IHf2; auto; intros; apply H; apply in_or_app; auto.
 - rewrite IHf1,IHf2; auto; intros; apply H; apply in_or_app; auto.
 - now rewrite IHf.
Qed.
Definition valid_formula f := holds (fun _=>0) (forall_nats (nodup id_dec (formula_vars f)) f).
Theorem valid_formula_correct f :
 valid_formula f = true <-> forall env, (forall i, 0<=env i) -> holds env f = true.
Proof.
 unfold valid_formula; rewrite forall_nats_correct. split.
 - intros H env Hnon.
   set (target := fun i => if in_dec id_dec i (formula_vars f) then env i else 0).
   rewrite <- (holds_support env target f).
   + apply H.
     * intros i Hin. unfold target; destruct (in_dec id_dec i (formula_vars f)); auto; lia.
     * intros i Hout. unfold target; destruct (in_dec id_dec i (formula_vars f)) as [Hin|]; auto.
       exfalso; apply Hout; now apply nodup_In.
   + intros i Hin. unfold target; destruct (in_dec id_dec i (formula_vars f)); tauto.
 - intros H target Hnon _.
   set (env := fun i => Z.max 0 (target i)).
   rewrite <- (holds_support target env f).
   + apply H. intro i; unfold env; lia.
   + intros i Hin. unfold env. specialize (Hnon i (proj2 (nodup_In id_dec _ _) Hin)); lia.
Qed.
End DifferenceLogic.
