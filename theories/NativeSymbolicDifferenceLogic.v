(** Symbolic offsets for the stage-valuation quantifier eliminator.
    Meta variables are independent integer parameters; specializing them
    commutes exactly with eliminating natural-valued valuation variables.
    This does not yet decide the remaining integer-linear parameter problem. *)
From Stdlib Require Import List ZArith Bool Lia.
From VTape Require Import NativeDifferenceLogic.
Import ListNotations.
Open Scope Z_scope.
Inductive LinearOffset :=
| LOConst (z:Z)
| LOMeta (x:nat)
| LOAdd (u v:LinearOffset)
| LONeg (u:LinearOffset).
Fixpoint offset_eval (E:nat->Z) o :=
 match o with LOConst z=>z | LOMeta x=>E x
 | LOAdd a b=>offset_eval E a+offset_eval E b | LONeg a=> -offset_eval E a end.
Section Symbolic.
Context {I:Type}.
Variable id_eqb:I->I->bool.
Record SymAffine := saff { svar:option I; soff:LinearOffset }.
Definition szero := saff None (LOConst 0).
Definition specialize_aff E a : @Affine I := aff (svar a) (offset_eval E (soff a)).
Definition sshift a o := saff (svar a) (LOAdd (soff a) o).
Definition smentions i a := match svar a with Some j=>id_eqb i j|None=>false end.
Definition sreplace i e a := if smentions i a then sshift e (soff a) else a.
Inductive SymFormula :=
| STtrue | STfalse | STle (a b:SymAffine)
| STand (p q:SymFormula) | STor (p q:SymFormula) | STnot (p:SymFormula).
Fixpoint specialize_formula E f : @DiffFormula I :=
 match f with STtrue=>DTrue | STfalse=>DFalse
 | STle a b=>DLe (specialize_aff E a) (specialize_aff E b)
 | STand p q=>DAnd (specialize_formula E p) (specialize_formula E q)
 | STor p q=>DOr (specialize_formula E p) (specialize_formula E q)
 | STnot p=>DNot (specialize_formula E p)
 end.
Fixpoint sreplace_formula i e f :=
 match f with STtrue=>STtrue | STfalse=>STfalse
 | STle a b=>STle (sreplace i e a) (sreplace i e b)
 | STand p q=>STand (sreplace_formula i e p) (sreplace_formula i e q)
 | STor p q=>STor (sreplace_formula i e p) (sreplace_formula i e q)
 | STnot p=>STnot (sreplace_formula i e p)
 end.
Definition satom_breaks i a b :=
 match smentions i a,smentions i b with
 | true,false=>[sshift b (LOAdd (LOConst 1) (LONeg (soff a)))]
 | false,true=>[sshift a (LONeg (soff b))]
 | _,_=>[]
 end.
Fixpoint sbreaks i f :=
 match f with STle a b=>satom_breaks i a b
 | STand p q | STor p q=>sbreaks i p ++ sbreaks i q
 | STnot p=>sbreaks i p | _=>[] end.
Fixpoint sany fs :=
 match fs with []=>STfalse | f::rest=>STor f (sany rest) end.
Definition sexists i f :=
 sany (map (fun e=>STand (STle szero e) (sreplace_formula i e f)) (szero::sbreaks i f)).
Definition sforall i f := STnot (sexists i (STnot f)).
Fixpoint sforalls ids f :=
 match ids with []=>f | i::rest=>sforall i (sforalls rest f) end.
Lemma specialize_sshift E a o :
 specialize_aff E (sshift a o)=ashift (specialize_aff E a) (offset_eval E o).
Proof. destruct a; reflexivity. Qed.
Lemma specialize_smentions E i a :
 smentions i a=mentions id_eqb i (specialize_aff E a).
Proof. destruct a; reflexivity. Qed.
Lemma specialize_replace E i e a :
 specialize_aff E (sreplace i e a)=replace_aff id_eqb i (specialize_aff E e) (specialize_aff E a).
Proof.
 unfold sreplace,replace_aff; rewrite specialize_smentions with (E:=E); destruct (mentions id_eqb i (specialize_aff E a)); auto; apply specialize_sshift.
Qed.
Lemma specialize_replace_formula E i e f :
 specialize_formula E (sreplace_formula i e f)=
 replace_formula id_eqb i (specialize_aff E e) (specialize_formula E f).
Proof. induction f; cbn; now rewrite ?specialize_replace,?IHf,?IHf1,?IHf2. Qed.
Lemma specialize_atom_breaks E i a b :
 map (specialize_aff E) (satom_breaks i a b) =
 atom_breaks id_eqb i (specialize_aff E a) (specialize_aff E b).
Proof.
 unfold satom_breaks,atom_breaks. rewrite !specialize_smentions with (E:=E).
 destruct (mentions id_eqb i (specialize_aff E a)),(mentions id_eqb i (specialize_aff E b)); cbn [map]; auto;
 now rewrite specialize_sshift.
Qed.
Lemma specialize_breaks E i f :
 map (specialize_aff E) (sbreaks i f)=breaks id_eqb i (specialize_formula E f).
Proof. induction f; cbn; rewrite ?map_app,?IHf,?IHf1,?IHf2; auto using specialize_atom_breaks. Qed.
Lemma specialize_any E fs :
 specialize_formula E (sany fs)=any_formula (map (specialize_formula E) fs).
Proof. induction fs; cbn; congruence. Qed.
Theorem specialize_exists E i f :
 specialize_formula E (sexists i f)=exists_nat id_eqb i (specialize_formula E f).
Proof.
 unfold sexists,exists_nat; rewrite specialize_any,map_map.
 assert (H:map (fun e=>specialize_formula E (STand (STle szero e) (sreplace_formula i e f))) (szero::sbreaks i f)=
    map (fun e=>DAnd (DLe azero (specialize_aff E e)) (replace_formula id_eqb i (specialize_aff E e) (specialize_formula E f))) (szero::sbreaks i f)).
 { apply map_ext; intro e; cbn; now rewrite specialize_replace_formula. }
 rewrite H. rewrite <- (map_map (specialize_aff E) (fun e=>DAnd (DLe azero e) (replace_formula id_eqb i e (specialize_formula E f))) (szero::sbreaks i f)). cbn [map]. rewrite specialize_breaks; reflexivity.
Qed.
Theorem specialize_forall E i f :
 specialize_formula E (sforall i f)=forall_nat id_eqb i (specialize_formula E f).
Proof. unfold sforall,forall_nat; cbn [specialize_formula]; now rewrite specialize_exists. Qed.
Theorem specialize_foralls E ids f :
 specialize_formula E (sforalls ids f)=forall_nats id_eqb ids (specialize_formula E f).
Proof. induction ids; cbn [sforalls forall_nats]; auto; now rewrite specialize_forall,IHids. Qed.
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
Definition sa_vars (a:@SymAffine I) : list I := match svar a with Some v=>[v]|None=>[] end.
Fixpoint sf_vars (f:@SymFormula I) : list I :=
 match f with STle a b=>sa_vars a++sa_vars b | STand p q | STor p q=>sf_vars p++sf_vars q
 | STnot p=>sf_vars p|_=>[] end.
Lemma sa_shift_vars a o : sa_vars (sshift a o)=sa_vars a.
Proof. destruct a; reflexivity. Qed.
Lemma sa_mentions_spec i a : smentions eqb i a=true <-> In i (sa_vars a).
Proof.
 destruct a as [[v|] o]; cbn [smentions sa_vars svar In].
 - rewrite eqb_spec. split; [intro H; left; symmetry; exact H|intros [H|[]]; symmetry; exact H].
 - split; [discriminate|contradiction].
Qed.
Lemma sa_replace_vars i e a j :
 In j (sa_vars (sreplace eqb i e a)) ->
 In j (sa_vars e) \/ (j<>i /\ In j (sa_vars a)).
Proof.
 unfold sreplace; destruct (smentions eqb i a) eqn:E.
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
 unfold satom_breaks; destruct (smentions eqb i a) eqn:Ha,(smentions eqb i b) eqn:Hb;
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
Lemma sany_vars fs j :
 In j (sf_vars (sany fs)) -> exists f, In f fs /\ In j (sf_vars f).
Proof.
 induction fs; cbn; [contradiction|].
 rewrite in_app_iff; intros [H|H]; [exists a; auto|destruct (IHfs H) as [f [H1 H2]]; exists f; auto].
Qed.
Theorem sexists_support i f j :
 In j (sf_vars (sexists eqb i f)) -> j<>i /\ In j (sf_vars f).
Proof.
 unfold sexists; intro H; apply sany_vars in H as [g [Hg Hj]].
 apply in_map_iff in Hg as [e [<- He]].
 assert (Hej:In j (sa_vars e) -> j<>i /\ In j (sf_vars f)).
 { intro Hv; destruct He as [<-|He]; [contradiction|eapply sbreak_vars; eauto]. }
 cbn in Hj; rewrite !in_app_iff in Hj.
 destruct Hj as [H|H]; [auto|].
 apply sf_replace_vars in H; destruct H; auto.
Qed.
Corollary sforall_support i f j :
 In j (sf_vars (sforall eqb i f)) -> j<>i /\ In j (sf_vars f).
Proof. unfold sforall; cbn [sf_vars]; exact (sexists_support i (STnot f) j). Qed.
Theorem sforalls_support ids f j :
 In j (sf_vars (sforalls eqb ids f)) -> ~In j ids /\ In j (sf_vars f).
Proof.
 induction ids as [|i ids IH]; cbn [sforalls]; [tauto|].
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
