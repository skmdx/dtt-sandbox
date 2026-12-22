(** Effective decisions for all semantic stage side conditions. *)
From Stdlib Require Import List ZArith Bool Lia.
From VTape Require Import AlgebraicKernel NativeDifferenceLogic.
Import ListNotations Algebraic.
Open Scope Z_scope.

Inductive StageId := StageIdVar (r:Ref) (fin:bool) | StageIdWitness (fin:bool).
Definition ref_dec (r s:Ref) : {r=s}+{r<>s}.
Proof. decide equality; [decide equality; apply Z.eq_dec|apply Nat.eq_dec]. Defined.
Definition sid_dec (i j:StageId) : {i=j}+{i<>j}.
Proof. decide equality; try apply Bool.bool_dec; apply ref_dec. Defined.
Definition sid_eqb i j := if sid_dec i j then true else false.
Lemma sid_eqb_spec i j : sid_eqb i j = true <-> i=j.
Proof. unfold sid_eqb; destruct (sid_dec i j); intuition congruence. Qed.

Definition AF := @Affine StageId.
Definition DF := @DiffFormula StageId.
Definition con (z:Z) : AF := aff None z.
Definition vr (i:StageId) : AF := aff (Some i) 0.
Definition df_lt (a b:AF) : DF := DLe (ashift a 1) b.
Definition df_eq (a b:AF) : DF := DAnd (DLe a b) (DLe b a).
Definition df_imply (p q:DF) : DF := DOr (DNot p) q.
Fixpoint all_df (fs:list DF) : DF :=
  match fs with []=>DTrue | f::rest => DAnd f (all_df rest) end.
Lemma all_df_spec E fs :
 holds E (all_df fs) = true <-> forall f, In f fs -> holds E f = true.
Proof. induction fs as [|f fs IH]; cbn; [intuition|rewrite andb_true_iff,IH; firstorder congruence]. Qed.
Lemma df_imply_spec E p q :
 holds E (df_imply p q) = true <-> (holds E p = true -> holds E q = true).
Proof. unfold df_imply; cbn; destruct (holds E p), (holds E q); intuition congruence. Qed.

Definition OF := (AF*AF)%type.
Definition of_literal (n k:nat) : OF := (con (Z.of_nat n),con (Z.of_nat k)).
Definition of_var r : OF := (vr (StageIdVar r false),vr (StageIdVar r true)).
Definition of_witness : OF := (vr (StageIdWitness false),vr (StageIdWitness true)).
Definition of_stage (only_free:bool) (s:StageExpr) : OF :=
 match base s with
 | Ordinal n => of_literal n (offset s)
 | StageVar r =>
   match r with BVar _ => if only_free then of_literal 0 (offset s)
        else (fst (of_var r),ashift (snd (of_var r)) (Z.of_nat (offset s)))
   | FVar _ => (fst (of_var r),ashift (snd (of_var r)) (Z.of_nat (offset s)))
   end
 end.
Definition of_le (a b:OF) : DF :=
 DOr (df_lt (fst a) (fst b))
     (DAnd (df_eq (fst a) (fst b)) (DLe (snd a) (snd b))).
Definition of_lt (a b:OF) : DF := of_le (fst a,ashift (snd a) 1) b.
Definition of_limit (a:OF) : DF := DAnd (DLe (con 1) (fst a)) (df_eq (snd a) azero).
Definition df_sat (only_free:bool) (value:OF) (d:StageDecl) : DF :=
 DAnd (if limiting d then of_limit value else DTrue)
 (DAnd (of_lt value (of_stage only_free (upper d)))
       (all_df (map (fun s=>of_lt (of_stage only_free s) value) (lowers d)))).

Definition env_ord (E:StageId->Z) (r:Ref) :=
 Ord (Z.to_nat (E (StageIdVar r false))) (Z.to_nat (E (StageIdVar r true))).
Definition env_F E x := env_ord E (FVar x).
Definition env_B E i := env_ord E (BVar i).
Definition env_W E := Ord (Z.to_nat (E (StageIdWitness false))) (Z.to_nat (E (StageIdWitness true))).
Definition env_nonneg (E:StageId->Z) := forall i, 0<=E i.
Definition of_matches E (a:OF) (o:ord_w2) :=
 aval E (fst a) = Z.of_nat (ord_tier o) /\ aval E (snd a) = Z.of_nat (ord_fin o).
Lemma of_var_matches E r : env_nonneg E -> of_matches E (of_var r) (env_ord E r).
Proof. intro H; unfold of_matches,of_var,env_ord,vr,aval; cbn; rewrite !Z.add_0_r,!Z2Nat.id; auto. Qed.
Lemma of_witness_matches E : env_nonneg E -> of_matches E of_witness (env_W E).
Proof. intro H; unfold of_matches,of_witness,env_W,vr,aval; cbn; rewrite !Z.add_0_r,!Z2Nat.id; auto. Qed.
Lemma of_stage_matches E q s :
 env_nonneg E -> of_matches E (of_stage q s)
   (eval_stage (env_F E) (if q then fun _=>ord_zero else env_B E) s).
Proof.
 intro H; destruct s as [[n|[x|i]] k]; destruct q;
 unfold of_stage,of_matches,eval_stage,env_F,env_B,ord_add,of_literal,of_var,env_ord,vr,con,aval,ashift; cbn;
 rewrite ?Nat2Z.inj_add, ?Z2Nat.id by auto;
 split; lia || (rewrite Z2Nat.id by auto; lia).
Qed.
Lemma of_le_spec E a b o p :
 of_matches E a o -> of_matches E b p ->
 holds E (of_le a b) = true <-> ord_le o p.
Proof.
 intros [Ha H'a] [Hb H'b]. unfold of_le,df_lt,df_eq; cbn [holds].
 rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,aval_ashift,Ha,H'a,Hb,H'b.
 unfold ord_le. lia.
Qed.
Lemma of_lt_spec E a b o p :
 of_matches E a o -> of_matches E b p ->
 holds E (of_lt a b) = true <-> ord_lt o p.
Proof.
 intros [Ha H'a] Hb. unfold of_lt,ord_lt.
 apply of_le_spec; auto. unfold of_matches,ord_add; cbn [fst snd ord_tier ord_fin]; rewrite aval_ashift,Nat2Z.inj_add,Ha,H'a; auto.
Qed.
Lemma of_limit_spec E a o :
 of_matches E a o -> holds E (of_limit a) = true <-> is_limit_ord o.
Proof.
 intros [Ha H'a]; unfold of_limit,df_eq; cbn [holds]; rewrite !andb_true_iff,!Z.leb_le,Ha,H'a.
 unfold con,azero,aval; cbn. unfold is_limit_ord; lia.
Qed.
Lemma df_sat_spec E q a d o : env_nonneg E -> of_matches E a o ->
 holds E (df_sat q a d) = true <->
 sat_decl (env_F E) (if q then fun _=>ord_zero else env_B E) o d.
Proof.
 intros Hnon Ha; unfold df_sat,sat_decl; cbn [holds]. rewrite !andb_true_iff.
 assert (HL: holds E (if limiting d then of_limit a else DTrue) = true <->
      (limiting d = true -> is_limit_ord o)).
 { destruct (limiting d); [rewrite (of_limit_spec _ _ _ Ha); tauto|cbn; intuition congruence]. }
 rewrite HL,(of_lt_spec _ _ _ _ _ Ha (of_stage_matches E q _ Hnon)),all_df_spec,Forall_forall.
 assert (Hlow : (forall f, In f (map (fun s=>of_lt (of_stage q s) a) (lowers d)) -> holds E f = true) <->
   forall s, In s (lowers d) -> ord_lt (eval_stage (env_F E) (if q then fun _=>ord_zero else env_B E) s) o).
 { split.
   - intros H s Hin. apply (proj1 (of_lt_spec _ _ _ _ _ (of_stage_matches E q s Hnon) Ha)).
     apply H; apply in_map_iff; exists s; auto.
   - intros H f Hin. apply in_map_iff in Hin as [s [<- Hin]].
     apply (proj2 (of_lt_spec _ _ _ _ _ (of_stage_matches E q s Hnon) Ha)); auto. }
 now rewrite Hlow.
Qed.

Definition df_free C x : DF :=
  if Z.ltb (d_val x) (d_val (next_free (stages C))) then
   match lookup_free (free_decls (stages C)) x with
   | Some d => df_sat true (of_var (FVar x)) d | None => DTrue end
  else DTrue.
Definition df_local C i : DF :=
  match lookup_local (lift_decl 1 0) (local_decls (stages C)) i with
  | Some d => df_sat false (of_var (BVar i)) d | None => DTrue end.
Definition df_valid C :=
 DAnd (all_df (map (fun p=>df_free C (fst p)) (free_decls (stages C))))
      (all_df (map (df_local C) (seq 0 (depth_stage C)))).
Lemma lookup_free_key {V} l x (v:V) : lookup_free l x = Some v -> In x (map fst l).
Proof.
 induction l as [|[y w] l IH]; cbn; try discriminate.
 destruct (d_eqb x y) eqn:E; intros H; auto.
 left; destruct x,y; unfold d_eqb,d_diff in E; cbn in E; apply Z.eqb_eq in E; f_equal; lia.
Qed.
Lemma df_free_spec C E x : env_nonneg E ->
 holds E (df_free C x) = true <->
 forall d, d_lt x (next_free (stages C)) ->
 lookup_free (free_decls (stages C)) x = Some d ->
 sat_decl (env_F E) (fun _=>ord_zero) (env_F E x) d.
Proof.
 intro Hnon; unfold df_free,d_lt,d_diff.
 destruct (Z.ltb _ _) eqn:Elt.
 - apply Z.ltb_lt in Elt.
   destruct (lookup_free _ x) as [d|] eqn:El.
   + rewrite (df_sat_spec _ _ _ _ _ Hnon (of_var_matches E _ Hnon)).
     split; [intros H d' Hd K; inversion K; subst; exact H|intros H; apply (H d); auto; lia].
   + cbn; intuition congruence.
 - apply Z.ltb_ge in Elt. cbn; split; [intros; lia|auto].
Qed.
Lemma df_local_spec C E i : env_nonneg E ->
 holds E (df_local C i) = true <->
 forall d, lookup_local (lift_decl 1 0) (local_decls (stages C)) i = Some d ->
 sat_decl (env_F E) (env_B E) (env_B E i) d.
Proof.
 intro Hnon; unfold df_local; destruct (lookup_local _ _ i) as [d|] eqn:El.
 - rewrite (df_sat_spec _ _ _ _ _ Hnon (of_var_matches E _ Hnon)).
   split; [intros H d' Hd; inversion Hd; subst; exact H|intros H; auto].
 - cbn; intuition congruence.
Qed.
Lemma df_valid_spec C E : env_nonneg E ->
 holds E (df_valid C) = true <-> ValidStageVal C (env_F E) (env_B E).
Proof.
 intro Hnon; unfold df_valid, ValidStageVal; cbn [holds]; rewrite andb_true_iff,!all_df_spec; split.
 - intros [HF HB]; split.
   + intros x d Hlt Hlook. apply (proj1 (df_free_spec C E x Hnon)); auto.
     apply lookup_free_key in Hlook. apply in_map_iff in Hlook as [p [Hp Hin]].
     apply HF; apply in_map_iff; exists p; now rewrite Hp.
   + intros i d Hi Hlook; apply (proj1 (df_local_spec C E i Hnon)); auto.
     apply HB; apply in_map; apply in_seq; lia.
 - intros [HF HB]; split.
   + intros f Hin; apply in_map_iff in Hin as [p [<- Hp]].
     apply (proj2 (df_free_spec C E _ Hnon)); exact (HF (fst p)).
   + intros f Hin; apply in_map_iff in Hin as [i [<- Hi]].
     apply in_seq in Hi; apply (proj2 (df_local_spec C E i Hnon)); intros d Hd; eapply HB; [lia|exact Hd].
Qed.

Definition encode_env (F:D->ord_w2) (B:nat->ord_w2) (w:ord_w2) (id:StageId) : Z :=
 let '(o,b) := match id with StageIdVar (FVar x) b => (F x,b)
    | StageIdVar (BVar i) b => (B i,b) | StageIdWitness b => (w,b) end in
 Z.of_nat (if b then ord_fin o else ord_tier o).
Lemma encode_nonneg F B w : env_nonneg (encode_env F B w).
Proof. intros [[x|i] []|[]]; cbn [encode_env]; lia. Qed.
Lemma encode_F F B w x : env_F (encode_env F B w) x = F x.
Proof. unfold env_F,env_ord,encode_env; cbn. rewrite !Nat2Z.id. now destruct (F x). Qed.
Lemma encode_B F B w i : env_B (encode_env F B w) i = B i.
Proof. unfold env_B,env_ord,encode_env; cbn. rewrite !Nat2Z.id. now destruct (B i). Qed.
Lemma eval_stage_ext F B G H s :
 (forall x, F x=G x) -> (forall i, B i=H i) -> eval_stage F B s=eval_stage G H s.
Proof. destruct s as [[n|[x|i]] k]; unfold eval_stage; cbn; intros HF HB; now rewrite ?HF,?HB. Qed.
Lemma sat_decl_ext F B G H o d :
 (forall x, F x=G x) -> (forall i, B i=H i) -> (sat_decl F B o d <-> sat_decl G H o d).
Proof.
 intros HF HB; unfold sat_decl. rewrite (eval_stage_ext F B G H _ HF HB),!Forall_forall.
 setoid_rewrite (eval_stage_ext F B G H _ HF HB); reflexivity.
Qed.
Lemma valid_stage_ext C F B G H :
 (forall x, F x=G x) -> (forall i, B i=H i) -> (ValidStageVal C F B <-> ValidStageVal C G H).
Proof.
 intros HF HB; unfold ValidStageVal.
 split; intros [Hv Hl]; split.
 - intros x d Hx Hd; rewrite <- HF; apply (proj1 (sat_decl_ext F _ G _ _ _ HF (fun _=>eq_refl))); auto.
 - intros i d Hi Hd; rewrite <- HB; apply (proj1 (sat_decl_ext F B G H _ _ HF HB)); auto.
 - intros x d Hx Hd; rewrite HF; apply (proj2 (sat_decl_ext F _ G _ _ _ HF (fun _=>eq_refl))); auto.
 - intros i d Hi Hd; rewrite HB; apply (proj2 (sat_decl_ext F B G H _ _ HF HB)); auto.
Qed.
Lemma semantic_forall (P: (D->ord_w2)->(nat->ord_w2)->Prop) C f :
 (forall E, env_nonneg E -> (holds E f = true <-> P (env_F E) (env_B E))) ->
 (forall F B G H, (forall x,F x=G x) -> (forall i,B i=H i) -> (P F B <-> P G H)) ->
 (valid_formula sid_eqb sid_eqb_spec (df_imply (df_valid C) f) = true <->
   forall F B, ValidStageVal C F B -> P F B).
Proof.
 intros Hf Hext. rewrite valid_formula_correct.
 split.
 - intros Hg F B Hv.
   set (E:=encode_env F B ord_zero).
   pose proof (encode_nonneg F B ord_zero) as Hnon.
   apply (proj1 (Hext (env_F E) (env_B E) F B (encode_F F B _) (encode_B F B _))).
   apply (proj1 (Hf E Hnon)).
   apply (proj1 (df_imply_spec E _ _) (Hg E Hnon)).
   apply (proj2 (df_valid_spec C E Hnon)).
   apply (proj2 (valid_stage_ext C _ _ F B (encode_F F B _) (encode_B F B _))); exact Hv.
 - intros Hg E Hnon.
   apply df_imply_spec; intros Hv.
   apply (proj2 (Hf E Hnon)); apply Hg; now apply (proj1 (df_valid_spec C E Hnon)).
Qed.
Definition stage_leb_sem C s t :=
 valid_formula sid_eqb sid_eqb_spec (df_imply (df_valid C) (of_le (of_stage false s) (of_stage false t))).
Definition stage_ltb_sem C s t :=
 valid_formula sid_eqb sid_eqb_spec (df_imply (df_valid C) (of_lt (of_stage false s) (of_stage false t))).
Definition stage_inb_sem C s d :=
 valid_formula sid_eqb sid_eqb_spec (df_imply (df_valid C) (df_sat false (of_stage false s) d)).
Lemma stage_leb_sem_spec C s t :
 stage_leb_sem C s t = true <-> forall F B, ValidStageVal C F B -> ord_le (eval_stage F B s) (eval_stage F B t).
Proof.
 unfold stage_leb_sem. apply (semantic_forall (fun F B=>ord_le (eval_stage F B s) (eval_stage F B t))).
 - intros E HE; apply of_le_spec; now apply of_stage_matches.
 - intros; now rewrite (eval_stage_ext F B G H s),(eval_stage_ext F B G H t).
Qed.
Lemma stage_ltb_sem_spec C s t :
 stage_ltb_sem C s t = true <-> forall F B, ValidStageVal C F B -> ord_lt (eval_stage F B s) (eval_stage F B t).
Proof.
 unfold stage_ltb_sem. apply (semantic_forall (fun F B=>ord_lt (eval_stage F B s) (eval_stage F B t))).
 - intros E HE; apply of_lt_spec; now apply of_stage_matches.
 - intros; now rewrite (eval_stage_ext F B G H s),(eval_stage_ext F B G H t).
Qed.
Lemma stage_inb_sem_spec C s d :
 stage_inb_sem C s d = true <-> forall F B, ValidStageVal C F B -> sat_decl F B (eval_stage F B s) d.
Proof.
 unfold stage_inb_sem. apply (semantic_forall (fun F B=>sat_decl F B (eval_stage F B s) d)).
 - intros E HE; apply df_sat_spec; auto using of_stage_matches.
 - intros; rewrite (eval_stage_ext F B G H s) by auto; apply sat_decl_ext; auto.
Qed.

Definition with_witness E a b := setval sid_eqb (setval sid_eqb E (StageIdWitness false) a) (StageIdWitness true) b.
Lemma with_witness_nonneg E a b : env_nonneg E -> 0<=a -> 0<=b -> env_nonneg (with_witness E a b).
Proof. intros HE Ha Hb id; unfold with_witness,setval; destruct (sid_eqb (StageIdWitness true) id), (sid_eqb (StageIdWitness false) id); auto. Qed.
Lemma with_witness_F E a b x : env_F (with_witness E a b) x = env_F E x.
Proof. unfold env_F,env_ord,with_witness,setval,sid_eqb; cbn; reflexivity. Qed.
Lemma with_witness_B E a b i : env_B (with_witness E a b) i = env_B E i.
Proof. unfold env_B,env_ord,with_witness,setval,sid_eqb; cbn; reflexivity. Qed.
Lemma with_witness_W E a b : env_W (with_witness E a b) = Ord (Z.to_nat a) (Z.to_nat b).
Proof. unfold env_W,with_witness,setval,sid_eqb; cbn; reflexivity. Qed.
Definition df_inhabited d :=
 exists_nat sid_eqb (StageIdWitness false) (exists_nat sid_eqb (StageIdWitness true) (df_sat false of_witness d)).
Lemma df_inhabited_spec E d : env_nonneg E ->
 holds E (df_inhabited d) = true <-> exists val, sat_decl (env_F E) (env_B E) val d.
Proof.
 intro HE. unfold df_inhabited; rewrite exists_nat_correct. split.
 - intros [a [Ha H]]. apply exists_nat_correct in H as [b [Hb H]].
   change (holds (with_witness E a b) (df_sat false of_witness d) = true) in H.
   pose proof (with_witness_nonneg E a b HE Ha Hb) as Hnon.
   apply (proj1 (df_sat_spec _ _ _ _ _ Hnon (of_witness_matches _ Hnon))) in H.
   rewrite with_witness_W in H. exists (Ord (Z.to_nat a) (Z.to_nat b)).
   apply (proj1 (sat_decl_ext _ _ _ _ _ _ (with_witness_F E a b) (with_witness_B E a b))); exact H.
 - intros [[a b] H]. exists (Z.of_nat a); split; [lia|].
   apply exists_nat_correct. exists (Z.of_nat b); split; [lia|].
   change (holds (with_witness E (Z.of_nat a) (Z.of_nat b)) (df_sat false of_witness d) = true).
   assert (Hnon:env_nonneg (with_witness E (Z.of_nat a) (Z.of_nat b))) by (apply with_witness_nonneg; auto; lia).
   apply (proj2 (df_sat_spec _ _ _ _ _ Hnon (of_witness_matches _ Hnon))).
   rewrite with_witness_W,!Nat2Z.id.
   apply (proj2 (sat_decl_ext _ _ _ _ _ _ (with_witness_F E _ _) (with_witness_B E _ _))); exact H.
Qed.
Definition stage_inhabitedb_sem C d :=
 valid_formula sid_eqb sid_eqb_spec (df_imply (df_valid C) (df_inhabited d)).
Lemma stage_inhabitedb_sem_spec C d :
 stage_inhabitedb_sem C d = true <-> forall F B, ValidStageVal C F B -> exists v, sat_decl F B v d.
Proof.
 unfold stage_inhabitedb_sem. apply (semantic_forall (fun F B=>exists v,sat_decl F B v d)).
 - intros E HE; now apply df_inhabited_spec.
 - intros F B G H HF HB; split; intros [v Hv]; exists v; [apply (proj1 (sat_decl_ext F B G H v d HF HB))|apply (proj2 (sat_decl_ext F B G H v d HF HB))]; auto.
Qed.

Definition stage_wfb C s :=
 stage_scoped (depth4 1 (depth_stage C) 1 0) s &&
 match base s with
 | StageVar (FVar x) =>
     Z.ltb (d_val x) (d_val (next_free (stages C))) &&
     match lookup_free (free_decls (stages C)) x with Some _=>true|None=>false end
 | _=>true
 end.
Lemma stage_wfb_spec C s : stage_wfb C s = true <-> StageWf C s.
Proof.
 unfold stage_wfb,StageWf; rewrite andb_true_iff; destruct s as [[n|[x|i]] k]; cbn [base]; try tauto.
 rewrite andb_true_iff,Z.ltb_lt. unfold d_lt,d_diff.
 destruct (lookup_free _ x) as [d|]; split.
 - intros [H [Hlt _]]; split; auto. exists d; split; [lia|reflexivity].
 - intros [H [d' [Hd E]]]; split; auto; split; auto; lia.
 - intros [_ [_ E]]; discriminate.
 - intros [_ [d [Hd E]]]; discriminate.
Qed.
Definition stage_decl_wfb C d := stage_wfb C (upper d) && forallb (stage_wfb C) (lowers d).
Lemma stage_decl_wfb_spec C d : stage_decl_wfb C d = true <-> StageDeclWf C d.
Proof.
 unfold stage_decl_wfb,StageDeclWf; rewrite andb_true_iff,stage_wfb_spec,forallb_forall,Forall_forall.
 setoid_rewrite stage_wfb_spec; reflexivity.
Qed.
Definition native_stage_leb C s t := stage_wfb C s && stage_wfb C t && stage_leb_sem C s t.
Definition native_stage_ltb C s t := stage_wfb C s && stage_wfb C t && stage_ltb_sem C s t.
Definition native_stage_inb C s d := stage_wfb C s && stage_decl_wfb C d && stage_inb_sem C s d.
Definition native_inhabitedb C d := stage_decl_wfb C d && stage_inhabitedb_sem C d.
Theorem native_stage_leb_spec C s t : native_stage_leb C s t = true <-> StageLe C s t.
Proof. unfold native_stage_leb,StageLe; rewrite !andb_true_iff,!stage_wfb_spec,stage_leb_sem_spec; tauto. Qed.
Theorem native_stage_ltb_spec C s t : native_stage_ltb C s t = true <-> StageLt C s t.
Proof. unfold native_stage_ltb,StageLt; rewrite !andb_true_iff,!stage_wfb_spec,stage_ltb_sem_spec; tauto. Qed.
Theorem native_stage_inb_spec C s d : native_stage_inb C s d = true <-> StageIn C s d.
Proof. unfold native_stage_inb,StageIn; rewrite !andb_true_iff,stage_wfb_spec,stage_decl_wfb_spec,stage_inb_sem_spec; tauto. Qed.
Theorem native_inhabitedb_spec C d : native_inhabitedb C d = true <-> Inhabited C d.
Proof. unfold native_inhabitedb,Inhabited; rewrite andb_true_iff,stage_decl_wfb_spec,stage_inhabitedb_sem_spec; tauto. Qed.
Definition decide_bool P b (H:b=true <-> P) : {P}+{~P}.
Proof. destruct b; [left; now apply H|right; intro HP; apply H in HP; discriminate]. Defined.
Definition native_stage_le_dec C s t := decide_bool _ _ (native_stage_leb_spec C s t).
Definition native_stage_lt_dec C s t := decide_bool _ _ (native_stage_ltb_spec C s t).
Definition native_stage_in_dec C s d := decide_bool _ _ (native_stage_inb_spec C s d).
Definition native_inhabited_dec C d := decide_bool _ _ (native_inhabitedb_spec C d).
Definition native_stage_wf_dec C s := decide_bool _ _ (stage_wfb_spec C s).
Definition native_stage_decl_wf_dec C d := decide_bool _ _ (stage_decl_wfb_spec C d).

Definition lit n k := mkStage (Ordinal n) k.
Definition bstage i k := mkStage (StageVar (BVar i)) k.
Example stage_strict_literal_regression :
 native_stage_ltb (emp_ctx d0 d0) (lit 0 100) (lit 1 0) = true.
Proof. vm_compute; reflexivity. Qed.
Example empty_limit_interval_regression :
 native_inhabitedb (emp_ctx d0 d0) (mkDecl true (lit 1 0) []) = false.
Proof. vm_compute; reflexivity. Qed.
Example nonempty_limit_interval_regression :
 native_inhabitedb (emp_ctx d0 d0) (mkDecl true (lit 1 1) [lit 0 99]) = true.
Proof. vm_compute; reflexivity. Qed.
Example local_stage_bound_regression :
 native_stage_ltb (push_local (StageDomain (mkDecl false (lit 1 0) [])) (emp_ctx d0 d0))
   (bstage 0 100) (lit 1 0) = true.
Proof. vm_compute; reflexivity. Qed.
Example local_stage_unbounded_fin_regression :
 native_stage_leb (push_local (StageDomain (mkDecl false (lit 1 0) [])) (emp_ctx d0 d0))
   (bstage 0 0) (lit 0 100) = false.
Proof. vm_compute; reflexivity. Qed.
