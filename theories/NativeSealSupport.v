(** The declared part of a seal-compatible assignment satisfies the
    principal-ideal support condition. Raw free scoping, in contrast,
    records only availability of the grade, not validity of the key. *)
From Stdlib Require Import List Bool Arith Lia.
From VTape Require Import AlgebraicKernel NativeMembership NativeTypedAssignment
  NativeSealAssignment NativeGradeScopedAssignment NativeGradeAlgebra
  NativeTypingScope NativeTypingScopeTransfer NativeCanonicityScope NativeComprehension.
Import ListNotations Algebraic.

Definition principal_mode (g:ScopeAxis) : option SealMode :=
  match g with
  | Free Stage => Some (Some (false,false))
  | Free Term => Some (Some (false,true))
  | Local Stage => Some (Some (true,false))
  | Local Term => None
  end.
Definition principal_context (g:ScopeAxis) C :=
  match principal_mode g with
  | None => C
  | Some mode => project_ctx (Seal mode) C
  end.
Lemma principal_mode_exact g b :
 visible (mode_visibility (principal_mode g)) b = below b g.
Proof. destruct g as [[]|[]], b as [[]|[]]; reflexivity. Qed.
Lemma principal_context_depth g C b :
 cdepth (principal_context g C) b=grade_depth g (cdepth C) b.
Proof. destruct g as [[]|[]], b as [[]|[]], C as [[] []]; reflexivity. Qed.
Lemma principal_context_lookup C a v :
 declared_lookup (principal_context (reference_grade a v) C) a v=declared_lookup C a v.
Proof. destruct a,v,C as [[] []]; reflexivity. Qed.

Lemma seal_compatible_principal C D rho g :
 SealCompatibleAssignment C D rho ->
 TypedAssignment (principal_context g C) (principal_context g D) rho.
Proof. intros [H K]; destruct g as [[]|[]]; [apply K|apply K|apply K|exact H]. Qed.

Lemma member_image_scoped C a (d:DomainAt a) (p:ElementAt a) :
 Member C a d p -> scoped a (cdepth C) (image_as_tm a p)=true.
Proof.
 destruct a.
 - intros [_ [Hs _]]; change (stage_scoped (cdepth C) p=true).
   now apply stage_wf_scope.
 - intros H; exact (proj1 (proj2 (native_typing_scope _ _ _ H))).
Qed.
Theorem seal_compatible_declared_support C D rho :
 SealCompatibleAssignment C D rho ->
 forall a v (d:DomainAt a), declared_lookup C a v=Some d ->
 scoped a (grade_depth (reference_grade a v) (cdepth D))
          (image_as_tm a (rho a v))=true.
Proof.
 intros H a v d HL.
 destruct (seal_compatible_principal C D rho (reference_grade a v) H) as [_ [_ HR]].
 rewrite <- principal_context_lookup in HL.
 destruct (HR a v d HL) as [e [_ HM]].
 pose proof (member_image_scoped _ _ _ _ HM) as HS.
 eapply scoped_mono_native; [|exact HS].
 intros b; rewrite principal_context_depth; lia.
Qed.

(** If every syntactically available reference has an actual declaration,
    the declared support law implies the stronger raw-scope condition.
    This premise is deliberately explicit; it is generally false for raw
    scoping of free coordinates. *)
Corollary seal_compatible_implies_grade_scoped_on_covered_refs C D rho :
 SealCompatibleAssignment C D rho ->
 (forall a v, ref_scoped a (cdepth C) v=true ->
   exists d:DomainAt a, declared_lookup C a v=Some d) ->
 GradeScopedAssignment (cdepth C) (cdepth D) rho.
Proof.
 intros H K a v E. destruct (K a v E) as [d HL].
 exact (seal_compatible_declared_support C D rho H a v d HL).
Qed.

Corollary seal_compatible_scope_on_covered_refs C D rho b M :
  SealCompatibleAssignment C D rho ->
  (forall a v, ref_scoped a (cdepth C) v=true ->
    exists d:DomainAt a, declared_lookup C a v=Some d) ->
  scoped b (cdepth C) M=true ->
  exists U, assignment_apply rho M=Some U /\ scoped b (cdepth D) U=true.
Proof.
  intros H K HS. eapply grade_assignment_preserves_scope; [|exact HS].
  eapply seal_compatible_implies_grade_scoped_on_covered_refs; eauto.
Qed.
