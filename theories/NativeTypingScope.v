(** Syntactic scoping of native contexts and typing derivations. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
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

(** * Native scope preservation for lifts and substitutions. This module
    works directly on algebraic cells, without the numerical encoding. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Definition add_depth a k (x : Depth) : Depth :=
 fun b => if scope_axis_eqb b (Local a) then x b + k else x b.
Lemma add_depth_mono a k x : depth_le x (add_depth a k x).
Proof. intros b; unfold add_depth; destruct (scope_axis_eqb b (Local a)); lia. Qed.
Lemma add_depth_action a k sh x :
 keep (shape_action sh) (Local a)=true ->
 depth_le (add_depth a k (run_action (shape_action sh) x))
          (run_action (shape_action sh) (add_depth a k x)).
Proof.
 intros H b. unfold add_depth. destruct b as [[]|[]],a; cbn [scope_axis_eqb axis_eqb];
 try (rewrite ?run_action; lia);
 unfold run_action; rewrite ?H; simpl; lia.
Qed.
Lemma ref_lift_scoped_native a k z x v :
 ref_scoped a x v=true ->
 ref_scoped a (add_depth a k x) (lift_ref k z v)=true.
Proof.
 destruct v as [f|i],a; cbn [ref_scoped lift_ref add_depth scope_axis_eqb axis_eqb]; try tauto.
 all: destruct (z <=? i); cbn [ref_scoped add_depth scope_axis_eqb axis_eqb];
      intros H; apply Nat.ltb_lt in H; apply Nat.ltb_lt; lia.
Qed.

Lemma ref_scope_other a b k x v :
 a<>b -> ref_scoped b x v=true -> ref_scoped b (add_depth a k x) v=true.
Proof.
 destruct v; unfold add_depth,ref_scoped; destruct a,b; cbn [scope_axis_eqb axis_eqb];
 intros H E; try contradiction; exact E.
Qed.
Lemma lift_stage_scope_native k z x s :
 stage_scoped x s=true -> stage_scoped (add_depth Stage k x) (lift_stage k z s)=true.
Proof. destruct s as [[n|v] off]; cbn [stage_scoped base lift_stage]; auto using ref_lift_scoped_native. Qed.
Lemma lift_stage_scope_other k x s :
 stage_scoped x s=true -> stage_scoped (add_depth Term k x) s=true.
Proof. destruct s as [[n|v] off]; cbn [stage_scoped base]; intros H; [reflexivity|eapply ref_scope_other; [discriminate|exact H]]. Qed.
Lemma lift_coord_scope_native a b k z x h :
 coord_scoped b x h=true ->
 coord_scoped b (add_depth a k x) (lift_coord a k z h)=true.
Proof.
 destruct a,b,h; try destruct u; cbn [coord_scoped lift_coord]; intros H; try discriminate;
 eauto using lift_stage_scope_native,lift_stage_scope_other,ref_lift_scoped_native.
Qed.

Lemma native_scope_lift t :
 forall a b k z x, scoped b x t=true ->
 scoped b (add_depth a k x) (lift a k z t)=true.
Proof.
 induction t as [hd|c m Hargs IH] using tape_ind; intros a b k z x H.
 - change (coord_scoped b (add_depth a k x) (lift_coord a k z hd)=true). apply lift_coord_scope_native; exact H.
 - destruct b; [destruct m; discriminate|].
   rewrite scoped_prepend in H.
   apply andb_true_iff in H as [H Hm]; apply andb_true_iff in H as [Ha Hxs].
   rewrite lift_prepend_native,scoped_prepend. cbn [with_args shape args].
   rewrite map_length,Ha. cbn [andb]. apply andb_true_iff; split.
   + apply forallb_forall; intros u Hu. apply in_map_iff in Hu as [v [<- Hv]].
     apply Forall_forall with (x:=v) in Hargs; [|exact Hv].
     apply Hargs. eapply forallb_forall; eauto.
   + destruct (keep (shape_action (shape c)) (Local a)) eqn:E.
     * eapply scoped_mono_native; [apply add_depth_action; exact E|apply IH; exact Hm].
     * eapply scoped_mono_native; [apply action_mono,add_depth_mono|exact Hm].
Qed.

Lemma native_lift_stage_scope_direct t a s m u n k z :
 scoped a (depth4 s m u n) t=true ->
 scoped a (depth4 s (m+k) u n) (lift Stage k z t)=true.
Proof.
 intro H. eapply scoped_mono_native; [|eapply native_scope_lift; exact H].
 intros [[]|[]]; reflexivity || lia.
Qed.
Lemma native_lift_term_scope_direct t a s m u n k z :
 scoped a (depth4 s m u n) t=true ->
 scoped a (depth4 s m u (n+k)) (lift Term k z t)=true.
Proof.
 intro H. eapply scoped_mono_native; [|eapply native_scope_lift; exact H].
 intros [[]|[]]; reflexivity || lia.
Qed.

Definition SubScopeSpec a p (k : LocalDepth) (x : Depth) : Prop :=
 match a with
 | Stage => exists m, x (Local Stage)=m+fst k /\
              scoped Stage (depth4 (x (Free Stage)) m 0 0) p=true
 | Term => exists m n, x (Local Stage)=m+fst k /\ x (Local Term)=n+snd k /\
              scoped Term (depth4 (x (Free Stage)) m (x (Free Term)) n) p=true
 end.

Lemma sub_scope_cutoff a p k x :
 SubScopeSpec a p k x -> selected_depth a k <= x (Local a).
Proof. destruct a; intros [m H]; [cbn [selected_depth] in *; lia|destruct H as [n [Hs [Ht Hp]]]; cbn [selected_depth] in *; lia]. Qed.

Lemma sub_scope_image a p k x :
 SubScopeSpec a p k x -> scoped a x (lift_image a p k)=true.
Proof.
 destruct a.
 - intros [m [Hm Hp]]. cbn [lift_image].
   eapply scoped_mono_native; [|eapply native_lift_stage_scope_direct; exact Hp].
   intros [[]|[]]; cbn [depth4]; lia.
 - intros [m [n [Hm [Hn Hp]]]]. cbn [lift_image].
   eapply scoped_mono_native; [|eapply native_lift_stage_scope_direct; eapply native_lift_term_scope_direct; exact Hp].
   intros [[]|[]]; cbn [depth4]; lia.
Qed.

Lemma sub_scope_active a p sh k x k' :
 SubScopeSpec a p k x -> advance_sub a sh k=Some k' ->
 SubScopeSpec a p k' (run_action (shape_action sh) x).
Proof.
 destruct a,k as [ks kt],sh as [mode|b r|b]; cbn [SubScopeSpec fst snd advance_sub shape_action keep increment] in *.
 all: try (destruct mode as [[s t]|]; try destruct s,t; cbn [seal_mask] in *; try discriminate).
 all: try destruct b.
 all: intros H E; inversion E; subst k'; clear E.
 all: unfold run_action,shape_action; simpl; rewrite ?Nat.add_0_r.
 all: try solve [destruct H as [m [Hm Hp]]; exists m; split; [lia|exact Hp]].
 all: destruct H as [m [n [Hm [Hn Hp]]]]; exists m,n; repeat split; try lia; exact Hp.
Qed.

Lemma scoped_stage_atom_shape t x :
 scoped Stage x t=true -> exists s, t=stage s /\ stage_scoped x s=true.
Proof. destruct t as [cs [[|] s|v]]; destruct cs; try discriminate. intros H; exists s; auto. Qed.

Lemma sub_leaf_scope_native a p k b x hd :
 SubScopeSpec a p k x ->
 coord_scoped b (add_depth a 1 x) hd=true ->
 exists u, sub_leaf a p k hd=Some u /\ scoped b x u=true.
Proof.
 intros Hspec Hscope.
 pose proof (sub_scope_cutoff _ _ _ _ Hspec) as Hk.
 pose proof (sub_scope_image _ _ _ _ Hspec) as Himage.
 destruct a,b,hd as [[] [[n|[f|i]] off]|[f|i]];
 cbn [coord_scoped stage_scoped ref_scoped add_depth scope_axis_eqb axis_eqb base] in Hscope; try discriminate;
 try solve [eexists; split; [reflexivity|exact Hscope]].
 all: cbn [sub_leaf local_index].
 all: destruct (i <? selected_depth _ k) eqn:El.
 all: try solve [eexists; split; [reflexivity|cbn [scoped coord_scoped stage_scoped ref_scoped base]; apply Nat.ltb_lt; apply Nat.ltb_lt in El; lia]].
 all: destruct (i =? selected_depth _ k) eqn:Eeq.
 all: try solve [eexists; split; [reflexivity|cbn [scoped coord_scoped stage_scoped ref_scoped base set_local_index]; apply Nat.ltb_lt in Hscope; apply Nat.ltb_ge in El; apply Nat.eqb_neq in Eeq; apply Nat.ltb_lt; lia]].
 all: try solve [exists (lift_image Term p k); split; [destruct (lift_image Term p k); reflexivity|exact Himage]].
 all: destruct (scoped_stage_atom_shape _ _ Himage) as [s [Es Hs]]; rewrite Es; destruct s as [base off']; eexists; split; [reflexivity|exact Hs].
Qed.

Lemma add_depth_action_reverse a k sh x :
 keep (shape_action sh) (Local a)=true ->
 depth_le (run_action (shape_action sh) (add_depth a k x))
          (add_depth a k (run_action (shape_action sh) x)).
Proof.
 intros H b. unfold add_depth. destruct b as [[]|[]],a; cbn [scope_axis_eqb axis_eqb];
 try (rewrite ?run_action; lia);
 unfold run_action; rewrite ?H; simpl; lia.
Qed.
Lemma add_depth_action_drop a k sh x :
 keep (shape_action sh) (Local a)=false ->
 depth_le (run_action (shape_action sh) (add_depth a k x))
          (run_action (shape_action sh) x).
Proof.
 intros H b. unfold add_depth. destruct b as [[]|[]],a; cbn [scope_axis_eqb axis_eqb];
 try (rewrite ?run_action; lia);
 unfold run_action; rewrite ?H; simpl; lia.
Qed.

Theorem native_scope_sub_edit t :
 forall a p k b x, SubScopeSpec a p k x ->
 scoped b (add_depth a 1 x) t=true ->
 exists U, edit (advance_sub a) (sub_leaf a p) k t=Some U /\ scoped b x U=true.
Proof.
 induction t as [hd|c m Hargs IH] using tape_ind; intros a p k b x Hspec Ht.
 - apply sub_leaf_scope_native; auto.
 - destruct b; [destruct m; discriminate|].
   rewrite scoped_prepend in Ht. apply andb_true_iff in Ht as [H Hm].
   apply andb_true_iff in H as [Ha Hxs].
   assert (Eargs : exists ys, map_opt (edit (advance_sub a) (sub_leaf a p) k) (args c)=Some ys /\
      length ys=length (args c) /\ forallb (scoped (argument_sort (shape c)) x) ys=true).
   { clear Ha. induction Hargs as [|u us Hu Hus IHus]; simpl in Hxs; [exists []; auto|].
     apply andb_true_iff in Hxs as [Hu' Hus'].
     destruct (Hu _ _ _ _ _ Hspec Hu') as [v [Ev Hv]].
     destruct (IHus Hus') as [vs [Evs [El Hvs]]].
     exists (v::vs); cbn [map_opt bind_opt length forallb].
     rewrite Ev,Evs,El,Hv,Hvs; auto. }
   destruct Eargs as [ys [Eys [El Hys]]].
   rewrite edit_prepend,Eys. cbn [bind_opt].
   destruct (advance_sub a (shape c) k) as [k'|] eqn:Eadv.
   + assert (Hkeep : keep (shape_action (shape c)) (Local a)=true).
     { unfold advance_sub in Eadv; destruct (keep (shape_action (shape c)) (Local a)); [reflexivity|discriminate]. }
     assert (Hm' : scoped Term (add_depth a 1 (run_action (shape_action (shape c)) x)) m=true).
     { eapply scoped_mono_native; [apply add_depth_action_reverse; exact Hkeep|exact Hm]. }
     destruct (IH a p k' Term (run_action (shape_action (shape c)) x)
       (sub_scope_active _ _ _ _ _ _ Hspec Eadv) Hm') as [n [En Hn]].
     exists (with_args ys c|>>n); rewrite En; split; [reflexivity|].
     rewrite scoped_prepend; cbn [with_args args shape]. now rewrite El,Ha,Hys,Hn.
   + assert (Hkeep : keep (shape_action (shape c)) (Local a)=false).
     { unfold advance_sub in Eadv; destruct (keep (shape_action (shape c)) (Local a)); [discriminate|reflexivity]. }
     exists (with_args ys c|>>m); split; [reflexivity|].
     rewrite scoped_prepend; cbn [with_args args shape]. rewrite El,Ha,Hys; simpl.
     eapply scoped_mono_native; [apply add_depth_action_drop; exact Hkeep|exact Hm].
Qed.

From VTape Require Import NativeCanonicityShapes.
Theorem native_scope_sub_at t a p k b x :
 SubScopeSpec a p k x -> scoped b (add_depth a 1 x) t=true ->
 exists U, sub_at a p (fst k) (snd k) t=Some U /\ scoped b x U=true.
Proof.
 intros Hspec Ht. destruct (native_scope_sub_edit t a p k b x Hspec Ht) as [U [EU HU]].
 exists U; split; [|exact HU]. unfold sub_at,sub_at_raw,checked.
 destruct k as [k l]; cbn [fst snd] in *. rewrite EU; cbn [bind_opt].
 rewrite (scoped_structural _ _ _ HU); reflexivity.
Qed.
Lemma scoped_stage_term_depth_irrel t fs ls ft lt :
 scoped Stage (depth4 fs ls ft lt) t=true -> scoped Stage (depth4 fs ls 0 0) t=true.
Proof.
 destruct t as [cs [[|] [[k|[f|i]] off]|v]]; destruct cs; try discriminate; exact (fun H=>H).
Qed.
Lemma native_sub_stage_scope_direct p t v s m u n :
 scoped Stage (depth4 s m u n) p=true ->
 scoped Term (depth4 s (S m) u n) t=true ->
 sub Stage p 0 t=Some v -> scoped Term (depth4 s m u n) v=true.
Proof.
 intros Hp Ht E.
 assert (HS : SubScopeSpec Stage p (0,0) (depth4 s m u n)).
 { cbn [SubScopeSpec fst depth4]. exists m; split; [lia|exact (scoped_stage_term_depth_irrel p s m u n Hp)]. }
 assert (HT : scoped Term (add_depth Stage 1 (depth4 s m u n)) t=true).
 { eapply scoped_mono_native; [|exact Ht]. intros [[]|[]]; cbn [add_depth depth4 scope_axis_eqb axis_eqb]; lia. }
 destruct (native_scope_sub_at t Stage p (0,0) Term _ HS HT) as [U [EU HU]].
 change (sub Stage p 0 t=Some U) in EU. rewrite E in EU; inversion EU; subst; exact HU.
Qed.
Lemma native_sub_term_scope_direct p t v s m u n :
 scoped Term (depth4 s m u n) p=true ->
 scoped Term (depth4 s m u (S n)) t=true ->
 sub Term p 0 t=Some v -> scoped Term (depth4 s m u n) v=true.
Proof.
 intros Hp Ht E.
 assert (HS : SubScopeSpec Term p (0,0) (depth4 s m u n)).
 { cbn [SubScopeSpec fst snd depth4]. exists m,n; repeat split; auto; lia. }
 assert (HT : scoped Term (add_depth Term 1 (depth4 s m u n)) t=true).
 { eapply scoped_mono_native; [|exact Ht]. intros [[]|[]]; cbn [add_depth depth4 scope_axis_eqb axis_eqb]; lia. }
 destruct (native_scope_sub_at t Term p (0,0) Term _ HS HT) as [U [EU HU]].
 change (sub Term p 0 t=Some U) in EU. rewrite E in EU; inversion EU; subst; exact HU.
Qed.

Lemma native_raw_sub_direct a p k M U :
 (exists m n, scoped a (depth4 1 m 1 n) p=true) -> raw_wf M ->
 sub a p k M=Some U -> raw_wf U.
Proof.
 intros [mp [np Hp]] [m [n HM]] E.
 destruct a.
 - set (x:=depth4 1 (mp+m+k) 1 n).
   assert (HS:SubScopeSpec Stage p (k,0) x).
   { exists (mp+m); split; [reflexivity|].
     apply (scoped_stage_term_depth_irrel p 1 (mp+m) 1 np).
     eapply scoped_mono_native; [|exact Hp]; intros [[]|[]]; cbn [depth4]; lia. }
   assert (HT:scoped Term (add_depth Stage 1 x) M=true).
   { eapply scoped_mono_native; [|exact HM]; intros [[]|[]]; unfold x,add_depth,depth4; cbn; lia. }
   destruct (native_scope_sub_at M Stage p (k,0) Term x HS HT) as [V [EV HV]].
   change (sub Stage p k M=Some V) in EV; rewrite E in EV; inversion EV; subst.
   exists (mp+m+k),n; exact HV.
 - set (x:=depth4 1 (mp+m) 1 (np+n+k)).
   assert (HS:SubScopeSpec Term p (0,k) x).
   { exists (mp+m),(np+n); unfold x; cbn [depth4 fst snd]; repeat split; try lia.
     eapply scoped_mono_native; [|exact Hp]; intros [[]|[]]; cbn [depth4]; lia. }
   assert (HT:scoped Term (add_depth Term 1 x) M=true).
   { eapply scoped_mono_native; [|exact HM]; intros [[]|[]]; unfold x,add_depth,depth4; cbn; lia. }
   destruct (native_scope_sub_at M Term p (0,k) Term x HS HT) as [V [EV HV]].
   change (sub Term p k M=Some V) in EV; rewrite E in EV; inversion EV; subst.
   exists (mp+m),(np+n+k); exact HV.
Qed.

(** Direct scope preservation of native parallel reduction. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicityShapes.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Lemma seal_action_depth_le mode x :
 depth_le (run_action (shape_action (Seal mode)) x) x.
Proof.
 intros [[]|[]]; destruct mode as [[s t]|]; try destruct s,t;
 unfold run_action,shape_action; simpl; lia.
Qed.
Lemma binder_action_add_depth b r x :
 depth_le (run_action (shape_action (Positive b r)) x) (add_depth (binder_axis b) 1 x).
Proof.
 intros [[]|[]]; destruct b; unfold run_action,shape_action,add_depth; simpl; lia.
Qed.
Lemma negative_action_depth_eq a x :
 forall b, run_action (shape_action (Negative a)) x b=x b.
Proof. intros b; apply negative_scope_identity. Qed.
Lemma scoped_peel_native a m : forall b x,
 scoped Term x m=true -> peel a m=Some b ->
 scoped Term (add_depth a 1 x) b=true.
Proof.
 induction m as [h|c m Hargs IH] using tape_ind; intros b x Hs Hp; [discriminate|].
 rewrite scoped_prepend in Hs; apply andb_true_iff in Hs as [_ HM].
 rewrite peel_prepend in Hp. destruct (shape c) as [mode|bin r|ax] eqn:E; try discriminate.
 - specialize (IH b _ HM Hp).
   eapply scoped_mono_native; [|exact IH].
   intro i. unfold add_depth. pose proof (seal_action_depth_le mode x i) as Hle.
   destruct (scope_axis_eqb i (Local a)); lia.
 - destruct r; try discriminate.
   destruct (axis_eqb a (binder_axis bin)) eqn:Ea; try discriminate.
   inversion Hp; subst b.
   assert (Eaxis : a=binder_axis bin) by (destruct a,bin; try discriminate; reflexivity).
   subst a. eapply scoped_mono_native; [|exact HM].
   apply binder_action_add_depth.
Qed.

Lemma sub_scope_zero a p x :
 scoped a x p=true -> SubScopeSpec a p (0,0) x.
Proof.
 intros HP; destruct a.
 - cbn [SubScopeSpec fst]. exists (x (Local Stage)); split; [lia|].
   apply (scoped_stage_term_depth_irrel p (x (Free Stage)) (x (Local Stage)) (x (Free Term)) (x (Local Term))).
   eapply scoped_mono_native; [|exact HP]. intros [[]|[]]; reflexivity || lia.
 - cbn [SubScopeSpec fst snd]. exists (x (Local Stage)),(x (Local Term)); repeat split; try lia.
   eapply scoped_mono_native; [|exact HP]. intros [[]|[]]; reflexivity || lia.
Qed.
Lemma native_sub_scope_zero a p b out x :
 scoped a x p=true -> scoped Term (add_depth a 1 x) b=true ->
 sub a p 0 b=Some out -> scoped Term x out=true.
Proof.
 intros HP HB Hsub.
 destruct (native_scope_sub_at b a p (0,0) Term x (sub_scope_zero _ _ _ HP) HB) as [u [Hu Hs]].
 destruct a; [change (sub Stage p 0 b=Some u) in Hu|change (sub Term p 0 b=Some u) in Hu]; rewrite Hsub in Hu; inversion Hu; subst; exact Hs.
Qed.
Lemma scoped_args_step_preserve xs ys :
 Forall2 (fun u v => forall a x, scoped a x u=true -> scoped a x v=true) xs ys ->
 forall a x, forallb (scoped a x) xs=true -> forallb (scoped a x) ys=true.
Proof.
 intros H; induction H; intros a d E; simpl in *; [reflexivity|].
 apply andb_true_iff in E as [Ex Erest]. rewrite (H _ _ Ex),(IHForall2 _ _ Erest); reflexivity.
Qed.
Lemma scoped_step_length xs ys : Forall2 Step xs ys -> length xs=length ys.
Proof. induction 1; simpl; congruence. Qed.

Theorem native_step_scope_direct M N : Step M N ->
 forall a x, scoped a x M=true -> scoped a x N=true.
Proof.
 induction 1 as [hd|sh xs ys M N out Ha Hside Hargs IHargs HM IHM Hr] using Step_ind_full;
 intros a x Hs; [exact Hs|].
 destruct a; [destruct M; discriminate|].
 rewrite scoped_prepend in Hs. apply andb_true_iff in Hs as [H Hm].
 apply andb_true_iff in H as [_ Hxs].
 pose proof (scoped_args_step_preserve _ _ IHargs _ _ Hxs) as Hys.
 pose proof (IHM _ _ Hm) as HN.
 destruct Hr as [->|[[Hseal ->]|[a [p [p' [b [Esh [Exs [Eys [Hpeel0 [Hpeel Hsub]]]]]]]]]]].
 - rewrite scoped_prepend. cbn [shape args] in *.
   rewrite <- (scoped_step_length _ _ Hargs),Ha,Hys,HN; reflexivity.
 - destruct sh as [mode|bin r|ax]; try discriminate.
   eapply scoped_mono_native; [apply seal_action_depth_le|exact HN].
 - subst sh xs ys. cbn [shape args forallb argument_sort] in Hys,HN.
   assert (Hp : scoped a x p'=true).
   { destruct a; simpl in Hys; now rewrite andb_true_r in Hys. }
   assert (HN' : scoped Term x N=true).
   { eapply scoped_mono_native; [|exact HN]. intro i; rewrite negative_action_depth_eq; lia. }
   assert (Hb : scoped Term (add_depth a 1 x) b=true) by (eapply scoped_peel_native; eauto).
   exact (native_sub_scope_zero a p' b out x Hp Hb Hsub).
Qed.

(** Discharge the four scope-edit premises directly in the native algebraic syntax. *)
From Stdlib Require Import List Arith Lia.
From VTape Require Import AlgebraicKernel.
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
