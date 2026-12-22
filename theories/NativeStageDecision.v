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
Definition df_lt := @g_lt StageId Z z_ops.
Definition df_eq := @g_eq StageId Z.
Definition df_imply := @g_imply StageId Z.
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
Definition of_le := @g_pair_le StageId Z z_ops.
Definition of_lt := @g_pair_lt StageId Z z_ops.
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
 intros [Ha H'a] [Hb H'b]. unfold of_le,g_pair_le,g_lt,g_eq; fold (@ashift StageId); cbn [holds].
 rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,aval_ashift.
 change (aval E (fst a) + 1 <= aval E (fst b) \/ (aval E (fst a) <= aval E (fst b) <= aval E (fst a) /\ aval E (snd a) <= aval E (snd b)) <-> ord_le o p).
 rewrite Ha,H'a,Hb,H'b.
 unfold ord_le. lia.
Qed.
Lemma of_lt_spec E a b o p :
 of_matches E a o -> of_matches E b p ->
 holds E (of_lt a b) = true <-> ord_lt o p.
Proof.
 intros [Ha H'a] Hb. unfold of_lt,g_pair_lt,ord_lt; fold of_le (@ashift StageId).
 apply of_le_spec; auto. unfold of_matches,ord_add; cbn [fst snd ord_tier ord_fin]; rewrite aval_ashift.
 change (aval E (fst a) = Z.of_nat (ord_tier o) /\ aval E (snd a) + 1 = Z.of_nat (ord_fin o+1)).
 rewrite Nat2Z.inj_add,Ha,H'a; auto.
Qed.
Lemma of_limit_spec E a o :
 of_matches E a o -> holds E (of_limit a) = true <-> is_limit_ord o.
Proof.
 intros [Ha H'a]; unfold of_limit,df_eq,g_eq; cbn [holds]; rewrite !andb_true_iff,!Z.leb_le,Ha,H'a.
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

(** * Specialization of symbolic stage ranks into the actual native
    semantic stage predicates. The residual formula mentions only integer
    parameters, not stage valuation variables. No parameter feasibility
    algorithm is claimed here. *)
From Stdlib Require Import List ZArith Bool Lia.
From VTape Require Import AlgebraicKernel NativeDifferenceLogic.
Import ListNotations Algebraic.
Open Scope Z_scope.

Inductive SymbolicStageBase :=
| SymOrdinal (tier : LinearOffset)
| SymStageVar (r : Ref).
Record SymbolicStageExpr := sym_stage {
  sym_base : SymbolicStageBase;
  sym_offset : LinearOffset
}.
Definition symbolic_stage_nonnegative E s : Prop :=
  0 <= offset_eval E (sym_offset s) /\
  match sym_base s with SymOrdinal tier => 0 <= offset_eval E tier | _ => True end.
Definition specialize_stage E s : StageExpr :=
  mkStage (match sym_base s with
    | SymOrdinal tier => Ordinal (Z.to_nat (offset_eval E tier))
    | SymStageVar r => StageVar r end)
    (Z.to_nat (offset_eval E (sym_offset s))).

Definition SAF := @SymAffine StageId.
Definition SDF := @SymFormula StageId.
Definition SOF := (SAF*SAF)%type.
Definition scon (o : LinearOffset) : SAF := saff None o.
Definition svr (i : StageId) : SAF := saff (Some i) (LOConst 0).
Definition sym_of_stage (s : SymbolicStageExpr) : SOF :=
 match sym_base s with
 | SymOrdinal tier => (scon tier,scon (sym_offset s))
 | SymStageVar r => (svr (StageIdVar r false),sshift (svr (StageIdVar r true)) (sym_offset s))
 end.
Definition sdf_lt := @g_lt StageId LinearOffset linear_ops.
Definition sdf_eq := @g_eq StageId LinearOffset.
Definition sdf_imply := @g_imply StageId LinearOffset.
Definition sym_of_le := @g_pair_le StageId LinearOffset linear_ops.
Definition sym_of_lt := @g_pair_lt StageId LinearOffset linear_ops.

Definition symbolize_aff := @map_affine StageId Z LinearOffset LOConst.
Definition symbolize_df := @map_formula StageId Z LinearOffset LOConst.
Lemma specialize_symbolize_aff E a : specialize_aff E (symbolize_aff a) = a.
Proof. apply map_affine_roundtrip; reflexivity. Qed.
Lemma specialize_symbolize_df E f : specialize_formula E (symbolize_df f)=f.
Proof. apply map_formula_roundtrip; reflexivity. Qed.

Definition specialize_of E (a : SOF) : OF :=
 (specialize_aff E (fst a), specialize_aff E (snd a)).
Lemma specialize_sym_of_stage E s :
 symbolic_stage_nonnegative E s ->
 specialize_of E (sym_of_stage s)=of_stage false (specialize_stage E s).
Proof.
 destruct s as [[tier|[x|i]] off]; intros [Hoff Htier].
 all: unfold specialize_of,sym_of_stage,specialize_stage,of_stage,of_literal,of_var,scon,svr,
   specialize_aff,sshift,ashift,con,vr; cbn [sym_base sym_offset fst snd svar soff offset_eval base offset].
 all: rewrite ?Z2Nat.id by assumption; try reflexivity.
Qed.
Lemma specialize_sym_of_le E a b :
 specialize_formula E (sym_of_le a b)=of_le (specialize_of E a) (specialize_of E b).
Proof. reflexivity. Qed.
Lemma specialize_sym_of_lt E a b :
 specialize_formula E (sym_of_lt a b)=of_lt (specialize_of E a) (specialize_of E b).
Proof. reflexivity. Qed.

Definition symbolic_stage_sem cmp C s t : SDF :=
 symbolic_close sid_eqb sid_eqb_spec
   (sdf_imply (symbolize_df (df_valid C)) (cmp (sym_of_stage s) (sym_of_stage t))).
Definition symbolic_stage_le_sem := symbolic_stage_sem sym_of_le.
Definition symbolic_stage_lt_sem := symbolic_stage_sem sym_of_lt.
Definition symbolic_eval E (f : SDF) := holds (fun _=>0) (specialize_formula E f).

Lemma symbolic_close_specialize_eval E (f:SDF) :
 symbolic_eval E (symbolic_close sid_eqb sid_eqb_spec f) =
 valid_formula sid_eqb sid_eqb_spec (specialize_formula E f).
Proof.
 unfold symbolic_eval,symbolic_close,valid_formula.
 rewrite specialize_foralls, specialized_formula_vars; reflexivity.
Qed.
Lemma symbolic_stage_sem_specializes C E s t cmp concrete :
 (forall a b, specialize_formula E (cmp a b)=concrete (specialize_of E a) (specialize_of E b)) ->
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 symbolic_eval E (symbolic_stage_sem cmp C s t) =
 valid_formula sid_eqb sid_eqb_spec (df_imply (df_valid C)
   (concrete (of_stage false (specialize_stage E s)) (of_stage false (specialize_stage E t)))).
Proof.
 intros H Hs Ht; unfold symbolic_stage_sem.
 rewrite symbolic_close_specialize_eval.
 cbn [sdf_imply g_imply specialize_formula map_formula].
 fold (@specialize_formula StageId). rewrite specialize_symbolize_df,H.
 rewrite !specialize_sym_of_stage by assumption; reflexivity.
Qed.
Theorem symbolic_stage_le_sem_specializes C E s t :
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 symbolic_eval E (symbolic_stage_le_sem C s t) =
 stage_leb_sem C (specialize_stage E s) (specialize_stage E t).
Proof. apply symbolic_stage_sem_specializes, specialize_sym_of_le. Qed.
Theorem symbolic_stage_lt_sem_specializes C E s t :
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 symbolic_eval E (symbolic_stage_lt_sem C s t) =
 stage_ltb_sem C (specialize_stage E s) (specialize_stage E t).
Proof. apply symbolic_stage_sem_specializes, specialize_sym_of_lt. Qed.

Definition symbolic_stage_wfb C s :=
 stage_wfb C (mkStage (match sym_base s with
   | SymOrdinal _=>Ordinal 0 | SymStageVar r=>StageVar r end) 0).
Lemma symbolic_stage_wfb_specializes C E s :
 symbolic_stage_wfb C s=stage_wfb C (specialize_stage E s).
Proof.
 destruct s as [[tier|[x|i]] off]; reflexivity.
Qed.
Definition symbolic_nonneg_offset o : SDF := STle szero (scon o).
Definition symbolic_stage_guard C s : SDF :=
 STand (if symbolic_stage_wfb C s then STtrue else STfalse)
   (STand (symbolic_nonneg_offset (sym_offset s))
      (match sym_base s with
       | SymOrdinal tier=>symbolic_nonneg_offset tier | _=>STtrue end)).
Definition guarded_order C s t f : SDF :=
 STand (symbolic_stage_guard C s) (STand (symbolic_stage_guard C t) f).
Definition symbolic_stage_le C s t := guarded_order C s t (symbolic_stage_le_sem C s t).
Definition symbolic_stage_lt C s t := guarded_order C s t (symbolic_stage_lt_sem C s t).
Lemma symbolic_eval_and E f g : symbolic_eval E (STand f g)=true <->
 symbolic_eval E f=true /\ symbolic_eval E g=true.
Proof. unfold symbolic_eval; cbn [specialize_formula map_formula holds]; apply andb_true_iff. Qed.
Lemma symbolic_nonneg_offset_correct E o : symbolic_eval E (symbolic_nonneg_offset o)=true <-> 0<=offset_eval E o.
Proof. unfold symbolic_eval,symbolic_nonneg_offset,szero,scon,specialize_aff,aval; cbn. rewrite Z.leb_le; lia. Qed.
Lemma symbolic_eval_bool E (b : bool) : symbolic_eval E (if b then STtrue else STfalse)=true <-> b=true.
Proof. destruct b; simpl; intuition congruence. Qed.
Lemma symbolic_guard_correct C E s :
 symbolic_eval E (symbolic_stage_guard C s)=true <->
 symbolic_stage_nonnegative E s /\ StageWf C (specialize_stage E s).
Proof.
 unfold symbolic_stage_guard,symbolic_stage_nonnegative.
 rewrite !symbolic_eval_and,symbolic_eval_bool,symbolic_nonneg_offset_correct,
   (symbolic_stage_wfb_specializes C E s),stage_wfb_spec.
 destruct s as [[tier|r] off]; cbn [sym_base sym_offset].
 - rewrite symbolic_nonneg_offset_correct; tauto.
 - unfold symbolic_eval at 1; cbn [specialize_formula map_formula holds]; tauto.
Qed.
Lemma symbolic_guarded_order_correct C E s t f (P:Prop) :
 (symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
  symbolic_eval E f=true <-> P) ->
 (symbolic_eval E (guarded_order C s t f)=true <->
 symbolic_stage_nonnegative E s /\ symbolic_stage_nonnegative E t /\
 StageWf C (specialize_stage E s) /\ StageWf C (specialize_stage E t) /\ P).
Proof.
 intro H; unfold guarded_order; rewrite !symbolic_eval_and,!symbolic_guard_correct.
 split; [intros [[Hs Hws] [[Ht Hwt] Hf]]|intros [Hs [Ht [Hws [Hwt HP]]]]];
 specialize (H Hs Ht); tauto.
Qed.
Theorem symbolic_stage_le_correct C E s t :
 symbolic_eval E (symbolic_stage_le C s t)=true <->
 symbolic_stage_nonnegative E s /\ symbolic_stage_nonnegative E t /\
 StageLe C (specialize_stage E s) (specialize_stage E t).
Proof.
 apply symbolic_guarded_order_correct; intros Hs Ht.
 rewrite symbolic_stage_le_sem_specializes by assumption; apply stage_leb_sem_spec.
Qed.
Theorem symbolic_stage_lt_correct C E s t :
 symbolic_eval E (symbolic_stage_lt C s t)=true <->
 symbolic_stage_nonnegative E s /\ symbolic_stage_nonnegative E t /\
 StageLt C (specialize_stage E s) (specialize_stage E t).
Proof.
 apply symbolic_guarded_order_correct; intros Hs Ht.
 rewrite symbolic_stage_lt_sem_specializes by assumption; apply stage_ltb_sem_spec.
Qed.

Lemma symbolic_stage_guard_no_vars C s : sf_vars (symbolic_stage_guard C s)=[].
Proof.
 unfold symbolic_stage_guard,symbolic_nonneg_offset.
 destruct (symbolic_stage_wfb C s), (sym_base s); reflexivity.
Qed.
Lemma symbolic_guarded_order_only_parameters C s t f :
 sf_vars f=[] -> sf_vars (guarded_order C s t f) = [].
Proof. intro H; unfold guarded_order; cbn [sf_vars]; now rewrite !symbolic_stage_guard_no_vars,H. Qed.
Theorem symbolic_stage_le_only_parameters C s t : sf_vars (symbolic_stage_le C s t) = [].
Proof. apply symbolic_guarded_order_only_parameters, symbolic_close_only_parameters. Qed.
Theorem symbolic_stage_lt_only_parameters C s t : sf_vars (symbolic_stage_lt C s t) = [].
Proof. apply symbolic_guarded_order_only_parameters, symbolic_close_only_parameters. Qed.
Corollary symbolic_stage_le_exact_nonnegative C E s t :
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 (symbolic_eval E (symbolic_stage_le C s t)=true <->
 StageLe C (specialize_stage E s) (specialize_stage E t)).
Proof. intros Hs Ht; rewrite symbolic_stage_le_correct; tauto. Qed.
Corollary symbolic_stage_lt_exact_nonnegative C E s t :
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 (symbolic_eval E (symbolic_stage_lt C s t)=true <->
 StageLt C (specialize_stage E s) (specialize_stage E t)).
Proof. intros Hs Ht; rewrite symbolic_stage_lt_correct; tauto. Qed.

(** Decidability of context wellformedness for stage-only declarations. *)
From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.
Local Open Scope nat_scope.

Definition stage_only_ctx F sf L tf : Context :=
 mkContext (mkLayer F sf L) (mkLayer [] tf []).
Fixpoint stage_free_ok (F : list (D*StageDecl)) (sf : D) : bool :=
 match F with
 | []=>true
 | (x,d)::rest => Z.ltb 0 (d_diff sf x) &&
      stage_free_ok rest x &&
      native_inhabitedb (stage_only_ctx rest x [] d0) d
 end.
Fixpoint stage_local_ok F sf (L : list StageDecl) : bool :=
 match L with
 | []=>stage_free_ok F sf
 | d::rest=>stage_local_ok F sf rest &&
              native_inhabitedb (stage_only_ctx F sf rest d0) d
 end.
Lemma stage_only_inhabited_irrel C C' d :
 stages C=stages C' -> (Inhabited C d <-> Inhabited C' d).
Proof.
 intros H. unfold Inhabited,StageDeclWf,StageWf,ValidStageVal,depth_stage; now rewrite H.
Qed.
Lemma stage_only_free_pad_amount x sf :
 d_lt x sf -> exists rs, d_shift (d_shift x 1%Z) (Z.of_nat rs)=sf.
Proof.
 destruct x as [x],sf as [sf]; unfold d_lt,d_diff,d_shift; simpl; intro H.
 exists (Z.to_nat (sf-x-1)); f_equal. rewrite Z2Nat.id; lia.
Qed.
Lemma stage_only_cursor_zero x : d_shift x 0%Z=x.
Proof. destruct x; unfold d_shift; simpl; f_equal; lia. Qed.
Lemma stage_free_ok_sound F : forall sf tf,
 stage_free_ok F sf=true -> WfCtx (stage_only_ctx F sf [] tf).
Proof.
 induction F as [|[x d] F IH]; intros sf tf H; [apply ctx_emp|].
 cbn [stage_free_ok] in H; rewrite !andb_true_iff in H; destruct H as [[Hlt HF] Hd].
 apply Z.ltb_lt in Hlt; change (d_lt x sf) in Hlt.
 destruct (stage_only_free_pad_amount _ _ Hlt) as [rs E].
 apply native_inhabitedb_spec in Hd.
 assert (HD : Inhabited (stage_only_ctx F x [] tf) d).
 { apply (proj1 (stage_only_inhabited_irrel _ _ _ eq_refl)); exact Hd. }
 assert (HC : Check (stage_only_ctx F x [] tf) (StageDomain d) (inl (upper d))) by
   (apply check_stg; [apply IH; exact HF|split; auto]).
 pose proof (ctx_free_pad (stage_only_ctx F x [] tf) (StageDomain d) (upper d) rs 0
    (IH x tf HF) eq_refl eq_refl HC) as HW.
 change (WfCtx (stage_only_ctx ((x,d)::F) (d_shift (d_shift x 1%Z) (Z.of_nat rs)) [] (d_shift tf 0%Z))) in HW.
 rewrite E,stage_only_cursor_zero in HW; exact HW.
Qed.
Lemma stage_local_ok_sound F sf L tf :
 stage_local_ok F sf L=true -> WfCtx (stage_only_ctx F sf L tf).
Proof.
 induction L as [|d L IH]; simpl; intro H.
 - now apply stage_free_ok_sound.
 - apply andb_true_iff in H as [HL HD].
   apply native_inhabitedb_spec in HD.
   assert (HD' : Inhabited (stage_only_ctx F sf L tf) d).
   { apply (proj1 (stage_only_inhabited_irrel _ _ _ eq_refl)); exact HD. }
   exact (ctx_local (stage_only_ctx F sf L tf) (StageDomain d) (upper d) (IH HL)
     (check_stg _ d (inl (upper d)) (IH HL) (conj eq_refl HD'))).
Qed.
Lemma stage_only_complete C :
 WfCtx C -> free_decls (terms C)=[] -> local_decls (terms C)=[] ->
 stage_local_ok (free_decls (stages C)) (next_free (stages C)) (local_decls (stages C))=true.
Proof.
 intro HW; induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True);
   try exact I; intros HF HL.
 - reflexivity.
 - destruct d as [d|A]; [|discriminate].
   assert (E : local_decls (stages C)=[]) by (unfold depth_stage in e; now apply length_zero_iff_nil in e).
   specialize (IHHW HF HL). rewrite E in IHHW; cbn [stage_local_ok] in IHHW.
   cbn [pad_ctx push_free pad_layer append_free stages free_decls next_free local_decls] in *.
   rewrite E; cbn [stage_local_ok stage_free_ok].
   rewrite !andb_true_iff; split; [split|].
   + apply Z.ltb_lt, d_lt_next_native.
   + exact IHHW.
   + apply native_inhabitedb_spec.
     assert (Es : stages C = stages (stage_only_ctx (free_decls (stages C)) (next_free (stages C)) [] d0)).
     { destruct C as [[sf sc sl] ts]; cbn in E; subst sl; reflexivity. }
     apply (proj1 (stage_only_inhabited_irrel C _ d Es)); eapply checked_stage_inhabited; exact c.
 - destruct d as [d|A]; [|discriminate].
   cbn [push_local append_local map_local stages free_decls next_free local_decls terms] in *.
   apply andb_true_iff; split.
   + apply IHHW; [exact HF|]. destruct (local_decls (terms C)); [reflexivity|discriminate].
   + apply native_inhabitedb_spec.
     assert (Es : stages C = stages (stage_only_ctx (free_decls (stages C)) (next_free (stages C)) (local_decls (stages C)) d0)).
     { destruct C as [[] ts]; reflexivity. }
     apply (proj1 (stage_only_inhabited_irrel C _ d Es)); eapply checked_stage_inhabited; exact c.
Qed.
Theorem stage_only_ctx_spec F sf L tf :
 stage_local_ok F sf L=true <-> WfCtx (stage_only_ctx F sf L tf).
Proof.
 split; [apply stage_local_ok_sound|].
 intro HW; exact (stage_only_complete _ HW eq_refl eq_refl).
Qed.
Definition native_stage_only_wf_dec F sf L tf :
 {WfCtx (stage_only_ctx F sf L tf)}+{~WfCtx (stage_only_ctx F sf L tf)} :=
 decide_bool _ _ (stage_only_ctx_spec F sf L tf).
Print Assumptions native_stage_only_wf_dec.
