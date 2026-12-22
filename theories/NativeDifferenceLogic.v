(** Quantifier elimination for finite difference logic over natural numbers.
    Atoms compare a variable plus a signed constant with another such expression.
    A quantified natural can be replaced by the last nonnegative breakpoint
    at or below it, because every atom has constant truth between breakpoints. *)
From Stdlib Require Import List ZArith Bool Lia.
Import ListNotations.
Open Scope Z_scope.

(** The syntax and elimination algorithm are independent of the offset
    representation. Literal integers and parameter expressions instantiate
    the same program. *)
Record OffsetOps (O : Type) := offset_ops {
  oconst : Z -> O;
  oadd : O -> O -> O;
  oneg : O -> O
}.
Arguments oconst {O} _ _.
Arguments oadd {O} _ _ _.
Arguments oneg {O} _ _.

Record AffineOf {I : Type} (O : Type) := aff {
  variable : option I;
  displacement : O
}.
Arguments aff {I O} _ _.
Arguments variable {I O} _.
Arguments displacement {I O} _.
Inductive FormulaOf {I : Type} (O : Type) :=
| DTrue | DFalse
| DLe (a b : @AffineOf I O)
| DAnd (p q : FormulaOf O)
| DOr (p q : FormulaOf O)
| DNot (p : FormulaOf O).
Arguments DTrue {I O}.
Arguments DFalse {I O}.
Arguments DLe {I O} _ _.
Arguments DAnd {I O} _ _.
Arguments DOr {I O} _ _.
Arguments DNot {I O} _.

Section Generic.
Context {I O : Type}.
Variable ops : OffsetOps O.
Variable id_eqb : I -> I -> bool.
Notation A := (@AffineOf I O).
Notation F := (@FormulaOf I O).
Definition gzero : A := aff None (oconst ops 0).
Definition gshift (e:A) z := aff (variable e) (oadd ops (displacement e) z).
Definition gmentions (i:I) (e:A) :=
  match variable e with Some j=>id_eqb i j | None=>false end.
Definition greplace i e a :=
  if gmentions i a then gshift e (displacement a) else a.
Fixpoint greplace_formula i e (f:F) : F :=
  match f with
  | DTrue=>DTrue | DFalse=>DFalse
  | DLe a b=>DLe (greplace i e a) (greplace i e b)
  | DAnd p q=>DAnd (greplace_formula i e p) (greplace_formula i e q)
  | DOr p q=>DOr (greplace_formula i e p) (greplace_formula i e q)
  | DNot p=>DNot (greplace_formula i e p) end.
Definition gatom_breaks i a b :=
  match gmentions i a,gmentions i b with
  | true,false=>[gshift b (oadd ops (oconst ops 1) (oneg ops (displacement a)))]
  | false,true=>[gshift a (oneg ops (displacement b))]
  | _,_=>[] end.
Fixpoint gbreaks i (f:F) :=
  match f with DLe a b=>gatom_breaks i a b
  | DAnd p q | DOr p q=>gbreaks i p ++ gbreaks i q
  | DNot p=>gbreaks i p | _=>[] end.
Fixpoint any_formula (fs:list F) : F :=
  match fs with []=>DFalse | f::rest=>DOr f (any_formula rest) end.
Definition gexists i f :=
  any_formula (map (fun e=>DAnd (DLe gzero e) (greplace_formula i e f)) (gzero::gbreaks i f)).
Definition gforall i f := DNot (gexists i (DNot f)).
Fixpoint gforalls ids f :=
  match ids with []=>f | i::rest=>gforall i (gforalls rest f) end.
Definition aff_vars (e:A) := match variable e with Some i=>[i]|None=>[] end.
Fixpoint formula_vars (f:F) : list I :=
  match f with DLe a b=>aff_vars a++aff_vars b
  | DAnd p q | DOr p q=>formula_vars p++formula_vars q
  | DNot p=>formula_vars p|_=>[] end.
Definition g_lt (a b:A) : F := DLe (gshift a (oconst ops 1)) b.
Definition g_eq (a b:A) : F := DAnd (DLe a b) (DLe b a).
Definition g_imply (p q:F) : F := DOr (DNot p) q.
Definition g_pair_le (a b:A*A) : F :=
  DOr (g_lt (fst a) (fst b))
      (DAnd (g_eq (fst a) (fst b)) (DLe (snd a) (snd b))).
Definition g_pair_lt (a b:A*A) : F :=
  g_pair_le (fst a,gshift (snd a) (oconst ops 1)) b.
End Generic.

(** Changing only the offsets is an action on the single syntax. *)
Section MapOffsets.
Context {I O P : Type}.
Variable h : O -> P.
Definition map_affine (a:@AffineOf I O) : @AffineOf I P :=
  aff (variable a) (h (displacement a)).
Fixpoint map_formula (f:@FormulaOf I O) : @FormulaOf I P :=
  match f with DTrue=>DTrue | DFalse=>DFalse
  | DLe a b=>DLe (map_affine a) (map_affine b)
  | DAnd p q=>DAnd (map_formula p) (map_formula q)
  | DOr p q=>DOr (map_formula p) (map_formula q)
  | DNot p=>DNot (map_formula p) end.
End MapOffsets.

Lemma map_affine_roundtrip {I O P} (h:O->P) (k:P->O) (a:@AffineOf I O) :
  (forall x,k (h x)=x) -> map_affine k (map_affine h a)=a.
Proof. destruct a; unfold map_affine; cbn; intros H; now rewrite H. Qed.
Lemma map_formula_roundtrip {I O P} (h:O->P) (k:P->O) (f:@FormulaOf I O) :
  (forall x,k (h x)=x) -> map_formula k (map_formula h f)=f.
Proof.
  intro H; induction f; cbn; congruence || (rewrite !map_affine_roundtrip by exact H; reflexivity).
Qed.


Definition z_ops := offset_ops Z (fun z=>z) Z.add Z.opp.
Definition Affine {I:Type} := @AffineOf I Z.
Definition DiffFormula {I:Type} := @FormulaOf I Z.

Section DifferenceLogic.
Context {I : Type}.
Variable id_eqb : I -> I -> bool.

Definition azero : @Affine I := gzero z_ops.
Definition aval (env : I -> Z) (e : Affine) :=
  match variable e with Some i => env i | None => 0 end + displacement e.
Definition mentions := @gmentions I Z id_eqb.
Definition ashift := @gshift I Z z_ops.
Definition setval (env : I -> Z) (i : I) (z : Z) j := if id_eqb i j then z else env j.
Definition replace_aff := @greplace I Z z_ops id_eqb.
Definition replace_formula := @greplace_formula I Z z_ops id_eqb.
Fixpoint holds env (f:DiffFormula) : bool :=
  match f with
  | DTrue => true | DFalse => false
  | DLe a b => Z.leb (aval env a) (aval env b)
  | DAnd p q => holds env p && holds env q
  | DOr p q => holds env p || holds env q
  | DNot p => negb (holds env p)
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
 unfold replace_aff,greplace; fold mentions ashift. destruct (mentions i a) eqn:E.
 - rewrite aval_ashift,aval_mention by exact E; reflexivity.
 - rewrite aval_absent by exact E; reflexivity.
Qed.
Lemma replace_formula_eval env i e f :
  holds env (replace_formula i e f) = holds (setval env i (aval env e)) f.
Proof. induction f; cbn; now rewrite ?replace_aff_eval, ?IHf, ?IHf1, ?IHf2. Qed.

Definition atom_breaks := @gatom_breaks I Z z_ops id_eqb.
Definition breaks := @gbreaks I Z z_ops id_eqb.
Lemma atom_break_stable env i x y a b :
  (forall e, In e (atom_breaks i a b) -> (aval env e <= x <-> aval env e <= y)) ->
  holds (setval env i x) (DLe a b) = holds (setval env i y) (DLe a b).
Proof.
 intros H; cbn [holds]. unfold atom_breaks,gatom_breaks in H; fold mentions ashift in H.
 destruct (mentions i a) eqn:Ha, (mentions i b) eqn:Hb;
 rewrite ?(aval_mention _ _ _ _ Ha), ?(aval_mention _ _ _ _ Hb),
         ?(aval_absent _ _ _ _ Ha), ?(aval_absent _ _ _ _ Hb);
 match goal with |- ?l = ?r => destruct l eqn:E; destruct r eqn:F; try reflexivity end;
 apply Z.leb_le in E || apply Z.leb_gt in E;
 apply Z.leb_le in F || apply Z.leb_gt in F; try lia.
 all: specialize (H _ (or_introl eq_refl)); rewrite aval_ashift in H; cbn [z_ops oconst oadd oneg] in H; lia.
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
Lemma any_formula_spec env fs :
  holds env (any_formula fs) = true <-> exists f, In f fs /\ holds env f = true.
Proof.
 induction fs; [cbn; split; [discriminate|intros [f [H _]]; contradiction]|].
 cbn. rewrite orb_true_iff, IHfs. firstorder congruence.
Qed.
Definition exists_nat := @gexists I Z z_ops id_eqb.
Theorem exists_nat_correct env i f :
  holds env (exists_nat i f) = true <->
  exists x, 0<=x /\ holds (setval env i x) f = true.
Proof.
 unfold exists_nat,gexists; fold azero breaks replace_formula; rewrite any_formula_spec; split.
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
Definition forall_nat := @gforall I Z z_ops id_eqb.
Theorem forall_nat_correct env i f :
  holds env (forall_nat i f) = true <->
  forall x, 0<=x -> holds (setval env i x) f = true.
Proof.
 unfold forall_nat,gforall; fold exists_nat. cbn [holds]. rewrite negb_true_iff.
 split.
 - intros H x Hx. destruct (holds (setval env i x) f) eqn:E; auto.
   assert (K : holds env (exists_nat i (DNot f)) = true).
   { apply exists_nat_correct. exists x; split; auto. cbn; now rewrite E. }
   congruence.
 - intros H. destruct (holds env (exists_nat i (DNot f))) eqn:E; auto.
   apply exists_nat_correct in E as [x [Hx E]]. cbn in E. rewrite (H x Hx) in E; discriminate.
Qed.

Definition forall_nats := @gforalls I Z z_ops id_eqb.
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
 revert env; induction ids as [|i ids IH]; intro env; cbn [forall_nats gforalls]; fold forall_nat forall_nats in *.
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

(** Symbolic offsets for the stage-valuation quantifier eliminator.
    Meta variables are independent integer parameters; specializing them
    commutes exactly with eliminating natural-valued valuation variables.
    This does not yet decide the remaining integer-linear parameter problem. *)
Inductive LinearOffset :=
| LOConst (z:Z)
| LOMeta (x:nat)
| LOAdd (u v:LinearOffset)
| LONeg (u:LinearOffset).
Fixpoint offset_eval (E:nat->Z) o :=
 match o with LOConst z=>z | LOMeta x=>E x
 | LOAdd a b=>offset_eval E a+offset_eval E b | LONeg a=> -offset_eval E a end.
Definition linear_ops := offset_ops LinearOffset LOConst LOAdd LONeg.
Definition SymAffine {I:Type} := @AffineOf I LinearOffset.
Definition SymFormula {I:Type} := @FormulaOf I LinearOffset.
Notation saff := aff.
Notation svar := variable.
Notation soff := displacement.
Notation STtrue := DTrue.
Notation STfalse := DFalse.
Notation STle := DLe.
Notation STand := DAnd.
Notation STor := DOr.
Notation STnot := DNot.
Notation sa_vars := aff_vars.
Notation sf_vars := formula_vars.
Notation sany := any_formula.
Section Symbolic.
Context {I:Type}.
Variable id_eqb:I->I->bool.
Definition szero : @SymAffine I := gzero linear_ops.
Definition specialize_aff E := @map_affine I LinearOffset Z (offset_eval E).
Definition smentions := @gmentions I LinearOffset id_eqb.
Definition sshift := @gshift I LinearOffset linear_ops.
Definition sreplace := @greplace I LinearOffset linear_ops id_eqb.
Definition specialize_formula E := @map_formula I LinearOffset Z (offset_eval E).
Definition sreplace_formula := @greplace_formula I LinearOffset linear_ops id_eqb.
Definition satom_breaks := @gatom_breaks I LinearOffset linear_ops id_eqb.
Definition sbreaks := @gbreaks I LinearOffset linear_ops id_eqb.
Definition sexists := @gexists I LinearOffset linear_ops id_eqb.
Definition sforall := @gforall I LinearOffset linear_ops id_eqb.
Definition sforalls := @gforalls I LinearOffset linear_ops id_eqb.
Lemma specialize_sshift E a o :
 specialize_aff E (sshift a o)=ashift (specialize_aff E a) (offset_eval E o).
Proof. destruct a; reflexivity. Qed.
Lemma specialize_smentions E i a :
 smentions i a=mentions id_eqb i (specialize_aff E a).
Proof. destruct a; reflexivity. Qed.
Lemma specialize_replace E i e a :
 specialize_aff E (sreplace i e a)=replace_aff id_eqb i (specialize_aff E e) (specialize_aff E a).
Proof.
 unfold sreplace,replace_aff,greplace; fold smentions sshift (mentions id_eqb) (@ashift I); rewrite specialize_smentions with (E:=E); destruct (mentions id_eqb i (specialize_aff E a)); auto; apply specialize_sshift.
Qed.
Lemma specialize_replace_formula E i e f :
 specialize_formula E (sreplace_formula i e f)=
 replace_formula id_eqb i (specialize_aff E e) (specialize_formula E f).
Proof. induction f; cbn [specialize_formula map_formula sreplace_formula replace_formula greplace_formula]; fold specialize_aff specialize_formula sreplace_formula (replace_formula id_eqb); auto; f_equal; auto; apply specialize_replace. Qed.
Lemma specialize_atom_breaks E i a b :
 map (specialize_aff E) (satom_breaks i a b) =
 atom_breaks id_eqb i (specialize_aff E a) (specialize_aff E b).
Proof.
 unfold satom_breaks,atom_breaks,gatom_breaks; fold smentions sshift (mentions id_eqb) (@ashift I); rewrite !specialize_smentions with (E:=E).
 destruct (mentions id_eqb i (specialize_aff E a)),(mentions id_eqb i (specialize_aff E b)); cbn [map]; auto;
 now rewrite specialize_sshift.
Qed.
Lemma specialize_breaks E i f :
 map (specialize_aff E) (sbreaks i f)=breaks id_eqb i (specialize_formula E f).
Proof. induction f; cbn; rewrite ?map_app; auto using specialize_atom_breaks; now f_equal. Qed.
Lemma specialize_any E fs :
 specialize_formula E (sany fs)=any_formula (map (specialize_formula E) fs).
Proof. induction fs; cbn; congruence. Qed.
Theorem specialize_exists E i f :
 specialize_formula E (sexists i f)=exists_nat id_eqb i (specialize_formula E f).
Proof.
 unfold sexists,exists_nat,gexists; fold szero sbreaks sreplace_formula; fold (@azero I); fold (breaks id_eqb) (replace_formula id_eqb); rewrite specialize_any,map_map.
 assert (H:map (fun e=>specialize_formula E (STand (STle szero e) (sreplace_formula i e f))) (szero::sbreaks i f)=
    map (fun e=>DAnd (DLe azero (specialize_aff E e)) (replace_formula id_eqb i (specialize_aff E e) (specialize_formula E f))) (szero::sbreaks i f)).
 { apply map_ext; intro e; cbn; now rewrite specialize_replace_formula. }
 f_equal. etransitivity; [exact H|].
 rewrite <- (map_map (specialize_aff E) (fun e=>DAnd (DLe azero e) (replace_formula id_eqb i e (specialize_formula E f))) (szero::sbreaks i f)).
 f_equal. cbn [map]. f_equal. apply specialize_breaks.
Qed.
Theorem specialize_forall E i f :
 specialize_formula E (sforall i f)=forall_nat id_eqb i (specialize_formula E f).
Proof. unfold sforall,forall_nat,gforall; fold sexists; fold (exists_nat id_eqb); cbn [specialize_formula map_formula]; now rewrite specialize_exists. Qed.
Theorem specialize_foralls E ids f :
 specialize_formula E (sforalls ids f)=forall_nats id_eqb ids (specialize_formula E f).
Proof. induction ids; cbn [sforalls forall_nats gforalls]; fold sforall sforalls; fold (forall_nat id_eqb) (forall_nats id_eqb); auto; now rewrite specialize_forall,IHids. Qed.
Corollary symbolic_exists_correct E V i f :
 holds V (specialize_formula E (sexists i f))=true <->
 exists z,0<=z /\ holds (setval id_eqb V i z) (specialize_formula E f)=true.
Proof. rewrite specialize_exists; apply exists_nat_correct. Qed.
Corollary symbolic_forall_correct E V i f :
 holds V (specialize_formula E (sforall i f))=true <->
 forall z,0<=z -> holds (setval id_eqb V i z) (specialize_formula E f)=true.
Proof. rewrite specialize_forall; apply forall_nat_correct. Qed.
End Symbolic.

Section Support.
Context {I:Type}.
Variable eqb:I->I->bool.
Hypothesis eqb_spec:forall x y,eqb x y=true <-> x=y.
Lemma sa_shift_vars (a:@SymAffine I) o : sa_vars (sshift a o)=sa_vars a.
Proof. destruct a; reflexivity. Qed.
Lemma sa_mentions_spec i (a:@SymAffine I) : smentions eqb i a=true <-> In i (sa_vars a).
Proof.
 destruct a as [[v|] o]; cbn [smentions gmentions sa_vars svar In].
 - rewrite eqb_spec. split; [intro H; left; symmetry; exact H|intros [H|[]]; symmetry; exact H].
 - split; [discriminate|contradiction].
Qed.
Lemma sa_replace_vars i e (a:@SymAffine I) j :
 In j (sa_vars (sreplace eqb i e a)) ->
 In j (sa_vars e) \/ (j<>i /\ In j (sa_vars a)).
Proof.
 unfold sreplace,greplace; fold (smentions eqb) (@sshift I); destruct (smentions eqb i a) eqn:E.
 - rewrite sa_shift_vars; auto.
 - intros H; right; split; auto; intros ->; apply sa_mentions_spec in H; congruence.
Qed.
Lemma sf_replace_vars i e f j :
 In j (sf_vars (sreplace_formula eqb i e f)) ->
 In j (sa_vars e) \/ (j<>i /\ In j (sf_vars f)).
Proof.
 induction f; cbn; try tauto.
 - rewrite !in_app_iff; intros [H|H]; apply sa_replace_vars in H; tauto.
 - rewrite !in_app_iff; intros [H|H]; [apply IHf1 in H|apply IHf2 in H]; tauto.
 - rewrite !in_app_iff; intros [H|H]; [apply IHf1 in H|apply IHf2 in H]; tauto.
Qed.
Lemma satom_break_vars i a b e j :
 In e (satom_breaks eqb i a b) -> In j (sa_vars e) ->
 j<>i /\ In j (sa_vars a++sa_vars b).
Proof.
 unfold satom_breaks,gatom_breaks; fold (smentions eqb) (@sshift I); destruct (smentions eqb i a) eqn:Ha,(smentions eqb i b) eqn:Hb;
 cbn [In]; try contradiction; intros [<-|[]] H;
 rewrite sa_shift_vars in H; rewrite in_app_iff; split; auto;
 intro K; subst; apply sa_mentions_spec in H; congruence.
Qed.
Lemma sbreak_vars i f e j :
 In e (sbreaks eqb i f) -> In j (sa_vars e) -> j<>i /\ In j (sf_vars f).
Proof.
 induction f; cbn; try contradiction.
 - eauto using satom_break_vars.
 - rewrite !in_app_iff; intros [H|H] Hj; [specialize (IHf1 H Hj)|specialize (IHf2 H Hj)]; tauto.
 - rewrite !in_app_iff; intros [H|H] Hj; [specialize (IHf1 H Hj)|specialize (IHf2 H Hj)]; tauto.
 - auto.
Qed.
Lemma sany_vars (fs:list (@SymFormula I)) j :
 In j (sf_vars (sany fs)) -> exists f, In f fs /\ In j (sf_vars f).
Proof.
 induction fs; cbn; [contradiction|].
 rewrite in_app_iff; intros [H|H]; [exists a; auto|destruct (IHfs H) as [f [H1 H2]]; exists f; auto].
Qed.
Theorem sexists_support i f j :
 In j (sf_vars (sexists eqb i f)) -> j<>i /\ In j (sf_vars f).
Proof.
 unfold sexists,gexists; fold (@szero I) (sbreaks eqb) (sreplace_formula eqb); intro H; apply sany_vars in H as [g [Hg Hj]].
 apply in_map_iff in Hg as [e [<- He]].
 assert (Hej:In j (sa_vars e) -> j<>i /\ In j (sf_vars f)).
 { intro Hv; destruct He as [<-|He]; [contradiction|eapply sbreak_vars; eauto]. }
 cbn in Hj; rewrite !in_app_iff in Hj.
 destruct Hj as [H|H]; [auto|].
 apply sf_replace_vars in H; destruct H; auto.
Qed.
Corollary sforall_support i f j :
 In j (sf_vars (sforall eqb i f)) -> j<>i /\ In j (sf_vars f).
Proof. unfold sforall,gforall; fold (sexists eqb); cbn [sf_vars]; exact (sexists_support i (STnot f) j). Qed.
Theorem sforalls_support ids f j :
 In j (sf_vars (sforalls eqb ids f)) -> ~In j ids /\ In j (sf_vars f).
Proof.
 induction ids as [|i ids IH]; cbn [sforalls gforalls]; fold (sforall eqb) (sforalls eqb); [tauto|].
 intro H; apply sforall_support in H as [Hne H].
 apply IH in H as [Hout Hf]; split; [intro K; destruct K; congruence|exact Hf].
Qed.
Corollary symbolic_close_no_valuation_vars f :
 sf_vars (sforalls eqb (sf_vars f) f)=[].
Proof.
 destruct (sf_vars (sforalls eqb (sf_vars f) f)) as [|j js] eqn:E; auto.
 assert (H:In j (sf_vars (sforalls eqb (sf_vars f) f))) by (rewrite E; now left).
 apply sforalls_support in H; tauto.
Qed.
End Support.

Section Closing.
Context {I:Type}.
Variable eqb:I->I->bool.
Hypothesis eqb_spec:forall x y,eqb x y=true <-> x=y.
Lemma specialized_aff_vars E (a:@SymAffine I) :
 aff_vars (specialize_aff E a)=sa_vars a.
Proof. destruct a; reflexivity. Qed.
Lemma specialized_formula_vars E (f:@SymFormula I) :
 formula_vars (specialize_formula E f)=sf_vars f.
Proof. induction f; cbn; now rewrite ?specialized_aff_vars,?IHf,?IHf1,?IHf2. Qed.
Definition symbolic_close f :=
 sforalls eqb (nodup (id_dec eqb eqb_spec) (sf_vars f)) f.
Theorem symbolic_close_correct E f :
 holds (fun _=>0) (specialize_formula E (symbolic_close f))=true <->
 forall V, (forall i, 0<=V i) -> holds V (specialize_formula E f)=true.
Proof.
 unfold symbolic_close; rewrite specialize_foralls,<-specialized_formula_vars with (E:=E).
 apply valid_formula_correct.
Qed.
Theorem symbolic_close_only_parameters f :
 sf_vars (symbolic_close f) = [].
Proof.
 destruct (sf_vars (symbolic_close f)) as [|j js] eqn:E; auto.
 assert (H:In j (sf_vars (symbolic_close f))) by (rewrite E; now left).
 unfold symbolic_close in H; apply (sforalls_support eqb eqb_spec) in H as [H1 H2].
 exfalso; apply H1; now apply nodup_In.
Qed.
End Closing.
