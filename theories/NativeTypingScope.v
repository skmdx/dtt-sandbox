(** Syntactic scoping of native contexts and typing derivations. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition flag {A} (l : list A) := match l with [] => 0 | _::_ => 1 end.
Definition fs C := flag (free_decls (stages C)).
Definition ft C := flag (free_decls (terms C)).
Definition cdepth C := depth4 (fs C) (depth_stage C) (ft C) (depth_term C).

Lemma flag_bound {A} (l : list A) : flag l <= 1.
Proof. destruct l; simpl; lia. Qed.
Lemma depth4_mono s m t n s' m' t' n' :
  s<=s' -> m<=m' -> t<=t' -> n<=n' ->
  depth_le (depth4 s m t n) (depth4 s' m' t' n').
Proof. intros; intros [[]|[]]; assumption. Qed.
Lemma cdepth_small C : free_small (cdepth C).
Proof. intros []; apply flag_bound. Qed.

Lemma flag_lookup {V} (l : list (D*V)) x v :
  lookup_free l x = Some v -> flag l = 1.
Proof. destruct l; [discriminate|reflexivity]. Qed.
Lemma lookup_free_Forall {V} (P : V -> Prop) l x v :
  Forall (fun p => P (snd p)) l -> lookup_free l x = Some v -> P v.
Proof. induction l as [|[y u] l IH]; simpl; [discriminate|].
  inversion 1; destruct (d_eqb x y); intros E; [inversion E; subst; auto|eauto].
Qed.
Lemma lookup_local_bound {V} (f:V->V) L i v :
  lookup_local f L i = Some v -> i < length L.
Proof. revert i v; induction L; intros [|i] v H; simpl in *; try discriminate; try lia.
  destruct (lookup_local f L i) eqn:E; try discriminate; eapply IHL in E; lia.
Qed.

Definition local_scope (s m t : nat) (L : list tm) : Prop :=
  forall i A, nth_error L i = Some A ->
  scoped Term (depth4 s m t (length L - S i)) A = true.
Definition ContextScope C :=
  Forall (fun p => scoped Term (depth4 (fs C) 0 (ft C) 0) (snd p) = true)
    (free_decls (terms C)) /\
  local_scope (fs C) (depth_stage C) (ft C) (local_decls (terms C)).

Definition DomainScope C d :=
  forallb (scoped (argument_sort (shape (domain_cell Pi d))) (cdepth C))
    (args (domain_cell Pi d)) = true.
Definition CheckScope C d q :=
  ContextScope C /\ DomainScope C d /\
  match q with inl s => stage_scoped (cdepth C) s = true
  | inr P => scoped (domain_axis d) (cdepth C) P = true end.
Definition TypeScope C M T :=
  ContextScope C /\ scoped Term (cdepth C) M = true /\ scoped Term (cdepth C) T = true.

Lemma stage_wf_scope C s : StageWf C s -> stage_scoped (cdepth C) s = true.
Proof.
  destruct s as [[n|[x|i]] k]; intros [H E]; cbn [stage_scoped ref_scoped base] in *; auto.
  destruct E as [d [_ Hd]]. change (Nat.leb 1 (fs C) = true). unfold fs. rewrite (flag_lookup _ _ _ Hd). reflexivity.
Qed.

Lemma stage_domain_scope C d : StageDeclWf C d -> DomainScope C (StageDomain d).
Proof.
  intros [Hu Hl]; unfold DomainScope; destruct d as [l u ls]; cbn [domain_cell cell_stage args shape argument_sort upper lowers].
  apply forallb_forall. intros z Hz. apply in_map_iff in Hz as [s [<- [E|E]]].
  - subst. change (stage_scoped (cdepth C) s=true). apply stage_wf_scope; assumption.
  - change (stage_scoped (cdepth C) s=true). apply stage_wf_scope. eapply Forall_forall; eauto.
Qed.

Lemma local_scope_cons s m t L A :
  scoped Term (depth4 s m t (length L)) A = true ->
  local_scope s m t L -> local_scope s m t (A::L).
Proof.
  intros HA HL [|i] B E; simpl in E; cbn [length].
  - inversion E; subst; replace (S (length L) - 1) with (length L) by lia; exact HA.
  - replace (S (length L) - S (S i)) with (length L - S i) by lia. eauto.
Qed.

Lemma domain_arity d r : arity_ok (shape (domain_cell r d)) (length (args (domain_cell r d))) = true.
Proof. destruct d as [sd|A]; [destruct sd|]; reflexivity. Qed.
Lemma domain_scope_role C d r :
  DomainScope C d ->
  forallb (scoped (argument_sort (shape (domain_cell r d))) (cdepth C))
    (args (domain_cell r d)) = true.
Proof. destruct d; destruct r; exact (fun H=>H). Qed.

Lemma depth_push_local C d a :
  run_action (shape_action (shape (domain_cell Pi d))) (cdepth C) a =
  cdepth (push_local d C) a.
Proof.
  destruct C as [[sg is sl] [tg it tl]], d, a as [[]|[]];
  unfold run_action, shape_action, cdepth, fs, ft, depth_stage, depth_term,
    push_local, append_local, map_local, depth4;
  cbn; rewrite ?length_map; lia.
Qed.
Lemma depth_lambda C d a :
  run_action (shape_action (shape (domain_cell Lambda d))) (cdepth C) a =
  cdepth (push_local d C) a.
Proof. destruct d as [D|A]; [exact (depth_push_local C (StageDomain D) a)|exact (depth_push_local C (TermDomain A) a)]. Qed.
Lemma depth_seal C mode a :
  run_action (shape_action (Seal mode)) (cdepth C) a =
  cdepth (project_ctx (Seal mode) C) a.
Proof.
  destruct C as [[sg is sl] [tg it tl]], mode as [[s t]|], a as [[]|[]];
  try destruct s,t;
  unfold run_action, shape_action, cdepth, fs, ft, depth_stage, depth_term,
    project_ctx, project_layer, depth4;
  cbn; lia.
Qed.
Lemma depth_project_le C mode : depth_le (cdepth (project_ctx (Seal mode) C)) (cdepth C).
Proof. intro a. rewrite <- depth_seal; unfold run_action, shape_action; simpl.
  destruct (seal_mask mode a); cbn; lia.
Qed.

Section ScopeRegularity.
Hypothesis lift_stage_scoped : forall t a s m u n k,
  scoped a (depth4 s m u n) t = true ->
  scoped a (depth4 s (m+k) u n) (lift Stage k 0 t) = true.
Hypothesis lift_term_scoped : forall t a s m u n k,
  scoped a (depth4 s m u n) t = true ->
  scoped a (depth4 s m u (n+k)) (lift Term k 0 t) = true.
Hypothesis sub_stage_scoped : forall p t v s m u n,
  scoped Stage (depth4 s m u n) p = true ->
  scoped Term (depth4 s (S m) u n) t = true ->
  sub Stage p 0 t = Some v -> scoped Term (depth4 s m u n) v = true.
Hypothesis sub_term_scoped : forall p t v s m u n,
  scoped Term (depth4 s m u n) p = true ->
  scoped Term (depth4 s m u (S n)) t = true ->
  sub Term p 0 t = Some v -> scoped Term (depth4 s m u n) v = true.

Lemma lookup_local_scoped s m t L i A :
  local_scope s m t L -> lookup_local (lift Term 1 0) L i = Some A ->
  scoped Term (depth4 s m t (length L)) A = true.
Proof.
  revert i A; induction L as [|B L IH]; intros [|i] A H E; simpl in E; try discriminate.
  - inversion E; subst. simpl. replace (S (length L)) with (length L + 1) by lia.
    apply lift_term_scoped. specialize (H 0 B eq_refl); simpl in H.
    replace (length L - 0) with (length L) in H by lia. exact H.
  - destruct (lookup_local (lift Term 1 0) L i) eqn:EL; simpl in E; try discriminate.
    inversion E; subst. simpl. replace (S (length L)) with (length L+1) by lia.
    apply lift_term_scoped. eapply IH; [|exact EL].
    intros j C EC. specialize (H (S j) C EC); exact H.
Qed.

Lemma context_scope_emp s t : ContextScope (emp_ctx s t).
Proof. split; [constructor|intros [] ? H; discriminate]. Qed.

Lemma scope_context_push_local C d :
  ContextScope C -> DomainScope C d -> ContextScope (push_local d C).
Proof.
  destruct C as [[sg is sl] [tg it tl]], d as [D|A];
  unfold ContextScope,fs,ft,depth_stage,push_local,append_local,map_local; simpl;
  intros [HF HL] HD; split; try exact HF.
  - unfold local_scope in *. intros i B H.
    rewrite nth_error_map in H. destruct (nth_error tl i) eqn:E; simpl in H; try discriminate.
    inversion H; subst. rewrite length_map.
    replace (S (length sl)) with (length sl+1) by lia.
    apply lift_stage_scoped. eauto.
  - unfold DomainScope in HD; cbn [domain_cell cell_term shape argument_sort args forallb] in HD.
    apply andb_true_iff in HD as [HA _].
    apply local_scope_cons; auto.
Qed.

Lemma scope_context_pad C rs rt :
  ContextScope C -> ContextScope (pad_ctx rs rt C).
Proof. destruct C as [[] []]; exact (fun H=>H). Qed.

Lemma scope_context_push_free C d :
  depth_stage C = 0 -> depth_term C = 0 ->
  ContextScope C -> DomainScope C d -> ContextScope (push_free d C).
Proof.
  destruct C as [[sg is sl] [tg it tl]], d as [D|A];
  unfold ContextScope,fs,ft,depth_stage,depth_term,push_free,append_free; simpl;
  intros E1 E2 [HF HL] HD;
  apply length_zero_iff_nil in E1,E2; subst sl tl; split; try solve [intros [] ? H; discriminate].
  - eapply Forall_impl; [|exact HF]; intros [x B] H; eapply scoped_mono_native; [|exact H].
    apply depth4_mono; auto using flag_bound.
  - constructor.
    + unfold DomainScope in HD; cbn [domain_cell cell_term shape argument_sort args forallb] in HD.
      apply andb_true_iff in HD as [HA _].
      unfold cdepth,fs,ft,depth_stage,depth_term in HA; simpl in HA.
      eapply scoped_mono_native; [|exact HA].
      apply depth4_mono; auto using flag_bound.
    + eapply Forall_impl; [|exact HF]; intros [x B] H; eapply scoped_mono_native; [|exact H].
      apply depth4_mono; auto using flag_bound.
Qed.

Lemma scoped_domain_prepend C d r M :
  DomainScope C d -> scoped Term (cdepth (push_local d C)) M = true ->
  scoped Term (cdepth C) (domain_cell r d |>> M) = true.
Proof.
  intros HD HM. rewrite scoped_prepend, domain_arity, (domain_scope_role C d r HD); simpl.
  eapply scoped_mono_native; [|exact HM]. intro a; destruct r;
  rewrite ?depth_push_local, ?depth_lambda; lia.
Qed.

Lemma scoped_pi_body C d B :
  scoped Term (cdepth C) (domain_cell Pi d |>> B) = true ->
  scoped Term (cdepth (push_local d C)) B = true.
Proof.
  rewrite scoped_prepend, !andb_true_iff. intros [_ H].
  eapply scoped_mono_native; [|exact H]. intro a; rewrite depth_push_local; lia.
Qed.

Lemma stage_check_scope C d q :
  ContextScope C -> StageCheck C d q -> CheckScope C (StageDomain d) q.
Proof.
  intros HC; destruct q as [s|P]; simpl.
  - intros [-> [[Hu Hl] _]]. split; [exact HC|]; split; [apply stage_domain_scope; split; assumption|apply stage_wf_scope; exact Hu].
  - intros [s [-> [Hs [Hd _]]]]. split; [exact HC|]; split; [apply stage_domain_scope; exact Hd|].
    exact (stage_wf_scope C s Hs).
Qed.

Lemma head_scope C h T :
  ContextScope C -> HeadType C h T -> TypeScope C (Node [] h) T.
Proof.
  intros HC HT; split; [exact HC|].
  destruct h as [[|] s|[x|i]]; simpl in HT; try contradiction.
  - destruct HT as [t [[Hs [Ht _]] ->]]. split; [exact (stage_wf_scope C s Hs)|exact (stage_wf_scope C t Ht)].
  - destruct HT as [_ E]; split.
    + change (Nat.leb 1 (ft C) = true). unfold ft; rewrite (flag_lookup _ _ _ E); reflexivity.
    + destruct HC as [HF _].
      pose proof (lookup_free_Forall (fun z => scoped Term (depth4 (fs C) 0 (ft C) 0) z = true) _ _ _ HF E) as H.
      eapply scoped_mono_native; [|exact H]. apply depth4_mono; lia.
  - split.
    + apply Nat.ltb_lt. eapply lookup_local_bound; eauto.
    + destruct HC as [_ HL]. eapply lookup_local_scoped; eauto.
Qed.

Theorem typing_scope_mutual :
  (forall C, WfCtx C -> ContextScope C) /\
  (forall C d q, Check C d q -> CheckScope C d q) /\
  (forall C M T, HasType C M T -> TypeScope C M T).
Proof.
  apply typing_ind.
  - exact context_scope_emp.
  - intros C d s rs rt HC IH HCm HCn Hd IHd.
    apply scope_context_pad. eapply scope_context_push_free; eauto; exact (proj1 (proj2 IHd)).
  - intros C d s HC IH Hd IHd. apply scope_context_push_local; auto. exact (proj1 (proj2 IHd)).
  - intros C d q HC IH Hd. now apply stage_check_scope.
  - intros C A q H IH. destruct q as [s|P]; unfold CheckScope, DomainScope; simpl in *.
    + destruct IH as [HC [HA Hs]]. split; [exact HC|]. split; [now rewrite HA|exact Hs].
    + destruct IH as [HC [HP HA]]. split; [exact HC|]. split; [now rewrite HA|exact HP].
  - intros C hd T HC IH HT. now apply head_scope.
  - intros C d M B sd sc Hd IHd HB IHB HM IHM.
    destruct IHd as [HC [HD _]]. destruct IHB as [_ [HBs _]]. destruct IHM as [_ [HMs _]].
    split; [exact HC|]. split; auto using scoped_domain_prepend.
  - intros C d B sd s Hd IHd Hle HB IHB.
    destruct IHd as [HC [HD _]]. destruct IHB as [_ [HBs _]].
    split; [exact HC|]. split; auto using scoped_domain_prepend.
    exact (stage_wf_scope C s (proj1 (proj2 Hle))).
  - intros C d P M B B' HM IHM Hd IHd Es.
    destruct IHM as [HC [HMs HT]]. destruct IHd as [_ [HD HP]].
    apply scoped_pi_body in HT. split; [exact HC|]; split.
    + rewrite scoped_prepend; cbn [cell_apply shape args arity_ok argument_sort forallb].
      destruct d; simpl in HP |- *; rewrite HP; simpl.
      all: eapply scoped_mono_native; [|exact HMs]; intros [[]|[]]; unfold run_action,shape_action; simpl; lia.
    + destruct d; cbn [domain_axis] in *.
      * eapply sub_stage_scoped; [exact HP| |exact Es].
        destruct C as [[sg is sl] [tg it tl]]; unfold push_local,append_local,map_local,cdepth,fs,ft,depth_stage,depth_term in HT |- *; simpl in HT |- *.
        now rewrite length_map in HT.
      * eapply sub_term_scoped; [exact HP|exact HT|exact Es].
  - intros C mode E T s HC IH HT IHT HE IHE.
    destruct IHE as [_ [HEs HTs]]; split; [exact IH|]; split.
    + rewrite scoped_prepend. cbn [cell_seal shape args arity_ok forallb].
      eapply scoped_mono_native; [|exact HEs]; intro a; rewrite depth_seal; lia.
    + eapply scoped_mono_native; [apply depth_project_le|exact HTs].
  - intros C M A B s HM IHM Hc HB IHB.
    destruct IHM as [HC [HMsc HA]]. destruct IHB as [_ [HBsc _]]. split; [exact HC|]; auto.
Qed.
Theorem typing_scope C M T :
  HasType C M T -> TypeScope C M T.
Proof. exact (proj2 (proj2 typing_scope_mutual) C M T). Qed.
Theorem typing_raw_wf C M T :
  HasType C M T -> raw_wf M /\ raw_wf T.
Proof.
  intro H. apply typing_scope in H as [_ [HM HT]].
  split; eapply scoped_to_raw; eauto using cdepth_small.
Qed.
End ScopeRegularity.
