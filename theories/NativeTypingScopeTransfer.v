(** Discharge the four scope-edit premises directly in the native algebraic syntax. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeTypingScope NativeScopeOperations.
Import Algebraic.

Lemma native_lift_stage_scoped : forall t a s m u n k,
  scoped a (depth4 s m u n) t = true ->
  scoped a (depth4 s (m+k) u n) (lift Stage k 0 t) = true.
Proof. intros; now apply native_lift_stage_scope_direct. Qed.
Lemma native_lift_term_scoped : forall t a s m u n k,
  scoped a (depth4 s m u n) t = true ->
  scoped a (depth4 s m u (n+k)) (lift Term k 0 t) = true.
Proof. intros; now apply native_lift_term_scope_direct. Qed.
Lemma native_sub_stage_scoped : forall p t v s m u n,
  scoped Stage (depth4 s m u n) p = true ->
  scoped Term (depth4 s (S m) u n) t = true ->
  sub Stage p 0 t = Some v -> scoped Term (depth4 s m u n) v = true.
Proof. exact native_sub_stage_scope_direct. Qed.
Lemma native_sub_term_scoped : forall p t v s m u n,
  scoped Term (depth4 s m u n) p = true ->
  scoped Term (depth4 s m u (S n)) t = true ->
  sub Term p 0 t = Some v -> scoped Term (depth4 s m u n) v = true.
Proof. exact native_sub_term_scope_direct. Qed.
Theorem native_typing_scope C M T :
  HasType C M T -> TypeScope C M T.
Proof.
  apply (typing_scope native_lift_stage_scoped native_lift_term_scoped
    native_sub_stage_scoped native_sub_term_scoped).
Qed.
Theorem native_typing_raw_wf C M T :
  HasType C M T -> raw_wf M /\ raw_wf T.
Proof.
  apply (typing_raw_wf native_lift_stage_scoped native_lift_term_scoped
    native_sub_stage_scoped native_sub_term_scoped).
Qed.
Theorem native_empty_typing_scope s t M T :
  HasType (emp_ctx s t) M T ->
  scoped Term (depth4 0 0 0 0) M = true /\ scoped Term (depth4 0 0 0 0) T = true.
Proof. intros H; apply native_typing_scope in H as [_ H]; exact H. Qed.
