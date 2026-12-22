From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeReducibility NativeReducibilityTower NativeSemanticElimination NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition NoFree C := free_decls (stages C) = [] /\ free_decls (terms C) = [].
Definition SemEnv C (sv : list ord_w2) (tv : list tm) :=
  NoFree C /\ length sv = depth_stage C /\ length tv = depth_term C /\ closed_terms tv /\
  ValidStageVal C (fun _ => ord_zero) (local_values sv) /\
  (forall i p A, nth_error tv i = Some p ->
    lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
    exists A' rank R, close_locals sv tv A = Some A' /\ NativeRedTyAt rank A' R /\ R p).

Definition sem_stage sv s := eval_stage (fun _ => ord_zero) (local_values sv) s.
Definition sem_decl sv d :=
  mkDecl (limiting d) (literal_stage (sem_stage sv (upper d)))
    (map (fun s => literal_stage (sem_stage sv s)) (lowers d)).
Definition close_domain sv tv d :=
  match d with
  | StageDomain d => Some (StageDomain (sem_decl sv d))
  | TermDomain A => option_map TermDomain (close_locals sv tv A)
  end.
Definition close_under d sv tv M :=
  bind_opt (instantiate_local Stage (domain_delta d) (stage_images sv) M)
    (instantiate_local Term (match d with StageDomain _ => 0 | TermDomain _ => 1 end) tv).
Definition project_sv mode (sv : list ord_w2) :=
  if keep (shape_action (Seal mode)) (Local Stage) then sv else nil.
Definition project_tv mode (tv : list tm) :=
  if keep (shape_action (Seal mode)) (Local Term) then tv else nil.

Record NativeEnvLaws : Prop := {
  env_empty : forall sf tf, SemEnv (emp_ctx sf tf) [] [];
  env_lookup : forall C sv tv i A,
    WfCtx C -> SemEnv C sv tv ->
    lookup_local (lift Term 1 0) (local_decls (terms C)) i = Some A ->
    exists p A' rank R, close_locals sv tv (var (BVar i)) = Some p /\
      close_locals sv tv A = Some A' /\ NativeRedTyAt rank A' R /\ R p;
  env_push_term : forall C sv tv A a p rank R s,
    SemEnv C sv tv -> Check C (TermDomain A) (inl s) ->
    close_locals sv tv A = Some a -> NativeRedTyAt rank a R -> R p ->
    SemEnv (push_local (TermDomain A) C) sv (p::tv);
  env_push_stage : forall C sv tv d s v,
    SemEnv C sv tv -> Check C (StageDomain d) (inl s) ->
    stage_argument (sem_decl sv d) (stage (literal_stage v)) ->
    SemEnv (push_local (StageDomain d) C) (v::sv) tv;
  env_project : forall C sv tv mode,
    WfCtx C -> SemEnv C sv tv ->
    SemEnv (project_ctx (Seal mode) C) (project_sv mode sv) (project_tv mode tv)
}.
Record NativeClosureLaws : Prop := {
  law_univ : forall sv tv s, closed_terms tv ->
    stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
    close_locals sv tv (univ s) = Some (univ (literal_stage (sem_stage sv s)));
  law_atom : forall sv tv s, closed_terms tv ->
    stage_scoped (depth4 0 (length sv) 0 (length tv)) s = true ->
    close_locals sv tv (stage s) = Some (stage (literal_stage (sem_stage sv s)));
  law_under_total : forall C sv tv d M T, SemEnv C sv tv ->
    HasType (push_local d C) M T -> exists m, close_under d sv tv M = Some m;
  law_binder_close : forall C sv tv d e M m r,
    SemEnv C sv tv -> DomainScope C d -> close_domain sv tv d = Some e -> close_under d sv tv M = Some m ->
    close_locals sv tv (domain_cell r d |>> M) = Some (domain_cell r e |>> m);
  law_binder_open : forall C sv tv d M r t,
    SemEnv C sv tv -> DomainScope C d -> close_locals sv tv (domain_cell r d |>> M) = Some t ->
    exists e m, close_domain sv tv d = Some e /\ close_under d sv tv M = Some m /\
      t = domain_cell r e |>> m;
  law_extend_term_close : forall C sv tv A p M T m,
    SemEnv C sv tv -> NativeClosed Term p -> HasType (push_local (TermDomain A) C) M T ->
    close_under (TermDomain A) sv tv M = Some m ->
    close_locals sv (p::tv) M = sub Term p 0 m;
  law_extend_stage_close : forall C sv tv d v M T m,
    SemEnv C sv tv -> HasType (push_local (StageDomain d) C) M T ->
    close_under (StageDomain d) sv tv M = Some m ->
    close_locals (v::sv) tv M = sub Stage (stage (literal_stage v)) 0 m;
  law_apply_close : forall C sv tv a P F p f,
    SemEnv C sv tv -> close_locals sv tv P = Some p -> close_locals sv tv F = Some f ->
    close_locals sv tv (cell_apply a P |>> F) = Some (cell_apply a p |>> f);
  law_sub_close : forall C sv tv d P F B B' p b,
    SemEnv C sv tv -> Check C d (inr P) -> HasType C F (domain_cell Pi d |>> B) ->
    sub (domain_axis d) P 0 B = Some B' ->
    close_locals sv tv P = Some p -> close_under d sv tv B = Some b ->
    close_locals sv tv B' = sub (domain_axis d) p 0 b;
  law_seal_close : forall C sv tv mode E e T,
    SemEnv C sv tv -> HasType (project_ctx (Seal mode) C) E T ->
    close_locals (project_sv mode sv) (project_tv mode tv) E = Some e ->
    close_locals sv tv (cell_seal mode |>> E) = Some (cell_seal mode |>> e);
  law_seal_type_close : forall C sv tv mode T t s,
    SemEnv C sv tv -> HasType (project_ctx (Seal mode) C) T (univ s) ->
    close_locals (project_sv mode sv) (project_tv mode tv) T = Some t ->
    close_locals sv tv T = Some t;
  law_typed_closed : forall C sv tv M T m, SemEnv C sv tv -> HasType C M T ->
    close_locals sv tv M = Some m -> NativeClosed Term m;
  law_type_closed : forall C sv tv M T t, SemEnv C sv tv -> HasType C M T ->
    close_locals sv tv T = Some t -> NativeClosed Term t
}.

