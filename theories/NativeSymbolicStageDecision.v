(** * Specialization of symbolic stage ranks into the actual native
    semantic stage predicates. The residual formula mentions only integer
    parameters, not stage valuation variables. No parameter feasibility
    algorithm is claimed here. *)
From Stdlib Require Import List ZArith Bool Lia.
From VTape Require Import AlgebraicKernel NativeDifferenceLogic NativeSymbolicDifferenceLogic NativeStageDecision.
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
Definition sdf_lt (a b : SAF) : SDF := STle (sshift a (LOConst 1)) b.
Definition sdf_eq (a b : SAF) : SDF := STand (STle a b) (STle b a).
Definition sdf_imply (p q : SDF) : SDF := STor (STnot p) q.
Definition sym_of_le (a b : SOF) : SDF :=
 STor (sdf_lt (fst a) (fst b))
       (STand (sdf_eq (fst a) (fst b)) (STle (snd a) (snd b))).
Definition sym_of_lt (a b : SOF) : SDF :=
 sym_of_le (fst a,sshift (snd a) (LOConst 1)) b.

Definition symbolize_aff (a : AF) : SAF := saff (variable a) (LOConst (displacement a)).
Fixpoint symbolize_df (f : DF) : SDF :=
 match f with DTrue=>STtrue | DFalse=>STfalse
 | DLe a b=>STle (symbolize_aff a) (symbolize_aff b)
 | DAnd p q=>STand (symbolize_df p) (symbolize_df q)
 | DOr p q=>STor (symbolize_df p) (symbolize_df q)
 | DNot p=>STnot (symbolize_df p)
 end.
Lemma specialize_symbolize_aff E a : specialize_aff E (symbolize_aff a) = a.
Proof. destruct a; reflexivity. Qed.
Lemma specialize_symbolize_df E f : specialize_formula E (symbolize_df f)=f.
Proof. induction f; cbn; now rewrite ?specialize_symbolize_aff,?IHf,?IHf1,?IHf2. Qed.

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
Proof.
 unfold sym_of_le,sdf_lt,sdf_eq,of_le,df_lt,df_eq,specialize_of; cbn [specialize_formula fst snd].
 rewrite specialize_sshift; reflexivity.
Qed.
Lemma specialize_sym_of_lt E a b :
 specialize_formula E (sym_of_lt a b)=of_lt (specialize_of E a) (specialize_of E b).
Proof.
 unfold sym_of_lt,of_lt; rewrite specialize_sym_of_le.
 unfold specialize_of; cbn [fst snd]; rewrite specialize_sshift; reflexivity.
Qed.

Definition symbolic_stage_le_sem C s t : SDF :=
 symbolic_close sid_eqb sid_eqb_spec
   (sdf_imply (symbolize_df (df_valid C)) (sym_of_le (sym_of_stage s) (sym_of_stage t))).
Definition symbolic_stage_lt_sem C s t : SDF :=
 symbolic_close sid_eqb sid_eqb_spec
   (sdf_imply (symbolize_df (df_valid C)) (sym_of_lt (sym_of_stage s) (sym_of_stage t))).
Definition symbolic_eval E (f : SDF) := holds (fun _=>0) (specialize_formula E f).

Lemma symbolic_close_specialize_eval E (f:SDF) :
 symbolic_eval E (symbolic_close sid_eqb sid_eqb_spec f) =
 valid_formula sid_eqb sid_eqb_spec (specialize_formula E f).
Proof.
 unfold symbolic_eval,symbolic_close,valid_formula.
 rewrite specialize_foralls, specialized_formula_vars; reflexivity.
Qed.
Theorem symbolic_stage_le_sem_specializes C E s t :
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 symbolic_eval E (symbolic_stage_le_sem C s t) =
 stage_leb_sem C (specialize_stage E s) (specialize_stage E t).
Proof.
 intros Hs Ht. unfold symbolic_stage_le_sem,stage_leb_sem.
 rewrite symbolic_close_specialize_eval.
 cbn [sdf_imply specialize_formula]. rewrite specialize_symbolize_df,specialize_sym_of_le.
 rewrite !specialize_sym_of_stage by assumption. reflexivity.
Qed.
Theorem symbolic_stage_lt_sem_specializes C E s t :
 symbolic_stage_nonnegative E s -> symbolic_stage_nonnegative E t ->
 symbolic_eval E (symbolic_stage_lt_sem C s t) =
 stage_ltb_sem C (specialize_stage E s) (specialize_stage E t).
Proof.
 intros Hs Ht. unfold symbolic_stage_lt_sem,stage_ltb_sem.
 rewrite symbolic_close_specialize_eval.
 cbn [sdf_imply specialize_formula]. rewrite specialize_symbolize_df,specialize_sym_of_lt.
 rewrite !specialize_sym_of_stage by assumption. reflexivity.
Qed.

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
Definition symbolic_stage_le C s t : SDF :=
 STand (symbolic_stage_guard C s) (STand (symbolic_stage_guard C t) (symbolic_stage_le_sem C s t)).
Definition symbolic_stage_lt C s t : SDF :=
 STand (symbolic_stage_guard C s) (STand (symbolic_stage_guard C t) (symbolic_stage_lt_sem C s t)).
Lemma symbolic_eval_and E f g : symbolic_eval E (STand f g)=true <->
 symbolic_eval E f=true /\ symbolic_eval E g=true.
Proof. unfold symbolic_eval; cbn [specialize_formula holds]; apply andb_true_iff. Qed.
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
 - unfold symbolic_eval at 1; cbn [specialize_formula holds]; tauto.
Qed.
Theorem symbolic_stage_le_correct C E s t :
 symbolic_eval E (symbolic_stage_le C s t)=true <->
 symbolic_stage_nonnegative E s /\ symbolic_stage_nonnegative E t /\
 StageLe C (specialize_stage E s) (specialize_stage E t).
Proof.
 unfold symbolic_stage_le. rewrite !symbolic_eval_and,!symbolic_guard_correct.
 split.
 - intros [[Hs Hws] [[Ht Hwt] Hsem]].
   rewrite symbolic_stage_le_sem_specializes in Hsem by assumption.
   pose proof (proj1 (stage_leb_sem_spec _ _ _) Hsem) as Horder. exact (conj Hs (conj Ht (conj Hws (conj Hwt Horder)))).
 - intros [Hs [Ht [Hws [Hwt Hsem]]]].
   split; [split; assumption|split; [split; assumption|]].
   rewrite symbolic_stage_le_sem_specializes by assumption. exact (proj2 (stage_leb_sem_spec _ _ _) Hsem).
Qed.
Theorem symbolic_stage_lt_correct C E s t :
 symbolic_eval E (symbolic_stage_lt C s t)=true <->
 symbolic_stage_nonnegative E s /\ symbolic_stage_nonnegative E t /\
 StageLt C (specialize_stage E s) (specialize_stage E t).
Proof.
 unfold symbolic_stage_lt. rewrite !symbolic_eval_and,!symbolic_guard_correct.
 split.
 - intros [[Hs Hws] [[Ht Hwt] Hsem]].
   rewrite symbolic_stage_lt_sem_specializes in Hsem by assumption.
   pose proof (proj1 (stage_ltb_sem_spec _ _ _) Hsem) as Horder. exact (conj Hs (conj Ht (conj Hws (conj Hwt Horder)))).
 - intros [Hs [Ht [Hws [Hwt Hsem]]]].
   split; [split; assumption|split; [split; assumption|]].
   rewrite symbolic_stage_lt_sem_specializes by assumption. exact (proj2 (stage_ltb_sem_spec _ _ _) Hsem).
Qed.

Lemma symbolic_stage_guard_no_vars C s : sf_vars (symbolic_stage_guard C s)=[].
Proof.
 unfold symbolic_stage_guard,symbolic_nonneg_offset.
 destruct (symbolic_stage_wfb C s), (sym_base s); reflexivity.
Qed.
Theorem symbolic_stage_le_only_parameters C s t : sf_vars (symbolic_stage_le C s t) = [].
Proof.
 unfold symbolic_stage_le,symbolic_stage_le_sem; cbn [sf_vars].
 rewrite !symbolic_stage_guard_no_vars; cbn [app].
 apply symbolic_close_only_parameters.
Qed.
Theorem symbolic_stage_lt_only_parameters C s t : sf_vars (symbolic_stage_lt C s t) = [].
Proof.
 unfold symbolic_stage_lt,symbolic_stage_lt_sem; cbn [sf_vars].
 rewrite !symbolic_stage_guard_no_vars; cbn [app].
 apply symbolic_close_only_parameters.
Qed.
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

