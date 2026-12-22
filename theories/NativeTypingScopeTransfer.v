(** Discharge the four scope-edit premises of native typing regularity
    using the previously verified operation correspondence. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel NativeTypingScope NativeKernelEquivalence NativeOperationsEquivalence AlgebraicEquivalence AlgebraicEncoding.
From VTape Require ScopeSub.
From VTape Require AlgebraicBridge.
Import Algebraic Encoding.

Lemma native_lift_stage_scoped : forall t a s m u n k,
  scoped a (depth4 s m u n) t = true ->
  scoped a (depth4 s (m+k) u n) (lift Stage k 0 t) = true.
Proof.
  intros t a s m u n k H. apply native_scoped_equiv in H. apply native_scoped_equiv.
  rewrite native_lift_erase. apply ScopeSub.H_scoped_lift_2. exact H.
Qed.

Lemma native_lift_term_scoped : forall t a s m u n k,
  scoped a (depth4 s m u n) t = true ->
  scoped a (depth4 s m u (n+k)) (lift Term k 0 t) = true.
Proof.
  intros t a s m u n k H. apply native_scoped_equiv in H. apply native_scoped_equiv.
  rewrite native_lift_erase. apply ScopeSub.H_scoped_lift_4. exact H.
Qed.

Lemma native_sub_stage_scoped : forall p t v s m u n,
  scoped Stage (depth4 s m u n) p = true ->
  scoped Term (depth4 s (S m) u n) t = true ->
  sub Stage p 0 t = Some v -> scoped Term (depth4 s m u n) v = true.
Proof.
  intros p t v s m u n Hp Ht E. apply native_scoped_equiv in Hp,Ht. apply native_scoped_equiv.
  rewrite sub_reference in E.
  change (import_checked (O.sub 2 (erase p) 0 (erase t)) = Some v) in E.
  apply checked_import_exact in E as [_ E]. rewrite E.
  now apply ScopeSub.H_scoped_sub_2.
Qed.

Lemma native_sub_term_scoped : forall p t v s m u n,
  scoped Term (depth4 s m u n) p = true ->
  scoped Term (depth4 s m u (S n)) t = true ->
  sub Term p 0 t = Some v -> scoped Term (depth4 s m u n) v = true.
Proof.
  intros p t v s m u n Hp Ht E. apply native_scoped_equiv in Hp,Ht. apply native_scoped_equiv.
  rewrite sub_reference in E.
  change (import_checked (O.sub 4 (erase p) 0 (erase t)) = Some v) in E.
  apply checked_import_exact in E as [_ E]. rewrite E.
  now apply ScopeSub.H_scoped_sub_4.
Qed.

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
