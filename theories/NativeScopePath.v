(** * Chronological scope paths, prefix scoping, and context actions.

    The action of a path records exactly its surviving incoming scope and
    its number of locally introduced binders.  All equality laws about
    actions are pointwise; functional extensionality is not assumed. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeBoundary NativeTypingScope.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Section Actions.
Context {A : Type}.
Fixpoint path_action (p : list (ScopeAction A)) : ScopeAction A :=
  match p with [] => identity_action
  | f::rest => compose_action (path_action rest) f end.
Definition run_actions (p : list (ScopeAction A)) (x : A -> nat) : A -> nat :=
  fold_left (fun d f => run_action f d) p x.

Theorem path_action_run p x a :
  run_action (path_action p) x a = run_actions p x a.
Proof.
 revert x; induction p as [|f p IH]; intro x; cbn [path_action run_actions fold_left].
 - apply run_identity.
 - rewrite run_compose; apply IH.
Qed.

Lemma run_actions_ext p x y : (forall a, x a=y a) -> forall a, run_actions p x a=run_actions p y a.
Proof. revert x y; induction p as [|f p IH]; intros x y E a; [apply E|].
 cbn [run_actions fold_left]. apply IH. intro b; unfold run_action; now rewrite E.
Qed.

Theorem path_action_append p q x a :
  run_action (path_action (p++q)) x a =
  run_action (compose_action (path_action q) (path_action p)) x a.
Proof.
 rewrite path_action_run,run_compose,path_action_run.
 unfold run_actions at 1. rewrite fold_left_app.
 apply run_actions_ext; intro b; symmetry; apply path_action_run.
Qed.

Lemma path_keep p a :
 keep (path_action p) a = forallb (fun f=>keep f a) p.
Proof.
 induction p as [|f p IH]; cbn [path_action identity_action compose_action keep forallb].
 - reflexivity.
 - rewrite IH,andb_comm; reflexivity.
Qed.

Lemma path_increment_snoc p f a :
 increment (path_action (p++[f])) a =
 increment f a + bit (keep f a) * increment (path_action p) a.
Proof.
 pose proof (path_action_append p [f] (fun _=>0) a) as E.
 rewrite run_compose in E. unfold run_action in E.
 cbn [path_action identity_action compose_action keep increment] in E.
 simpl in E; rewrite !Nat.mul_0_r,!Nat.add_0_l in E.
 lia.
Qed.

Lemma path_keep_snoc p f a :
 keep (path_action (p++[f])) a = keep (path_action p) a && keep f a.
Proof. rewrite !path_keep,forallb_app; cbn [forallb]; now rewrite andb_true_r. Qed.

Definition ActionPointwise (f g : ScopeAction A) :=
 forall x a, run_action f x a=run_action g x a.
Theorem action_pointwise_fields f g :
 ActionPointwise f g <->
 (forall a, keep f a=keep g a) /\ (forall a, increment f a=increment g a).
Proof.
 split.
 - intro H.
   assert (E : forall a, increment f a=increment g a).
   { intro a; specialize (H (fun _=>0) a). unfold run_action in H; lia. }
   split; [|exact E]. intro a.
   specialize (H (fun _=>1) a). specialize (E a). unfold run_action in H.
   destruct (keep f a),(keep g a); simpl in *; try reflexivity; lia.
 - intros [Hk Hi] x a. unfold run_action. now rewrite Hk,Hi.
Qed.
Corollary path_action_append_fields p q :
 (forall a, keep (path_action (p++q)) a =
            keep (compose_action (path_action q) (path_action p)) a) /\
 (forall a, increment (path_action (p++q)) a =
            increment (compose_action (path_action q) (path_action p)) a).
Proof. apply action_pointwise_fields. exact (path_action_append p q). Qed.
End Actions.

(** A branch edge at a cell does not enter the cell's continuation scope. *)
Inductive ScopeEdge := ContinueEdge (s : Shape) | BranchEdge (s : Shape).
Definition edge_action e : ScopeAction ScopeAxis :=
 match e with ContinueEdge s=>shape_action s | BranchEdge _=>identity_action end.
Definition edge_path_action p := path_action (map edge_action p).
Definition shape_path_action p := path_action (map shape_action p).
Definition prefix_action (p:list (Cell tm)) := shape_path_action (map shape p).
Definition prefix_depth (p:list (Cell tm)) (x:Depth) : Depth :=
 fold_left (fun d c=>run_action (shape_action (shape c)) d) p x.

Lemma prefix_action_run p x a :
 run_action (prefix_action p) x a=prefix_depth p x a.
Proof.
 unfold prefix_action,shape_path_action. rewrite path_action_run,map_map.
 unfold run_actions,prefix_depth.
 revert x; induction p as [|c p IH]; intros x; cbn; auto.
Qed.
Lemma edge_path_append p q x a :
 run_action (edge_path_action (p++q)) x a =
 run_action (edge_path_action q) (run_action (edge_path_action p) x) a.
Proof. unfold edge_path_action; rewrite map_app,path_action_append,run_compose; reflexivity. Qed.

Fixpoint prepend_prefix (p:list (Cell tm)) (M:tm) : tm :=
 match p with []=>M | c::rest=> c |>> prepend_prefix rest M end.
Fixpoint prefix_ok (p:list (Cell tm)) (x:Depth) : bool :=
 match p with []=>true | c::rest=>
  arity_ok (shape c) (length (args c)) &&
  forallb (scoped (argument_sort (shape c)) x) (args c) &&
  prefix_ok rest (run_action (shape_action (shape c)) x)
 end.
Theorem scoped_prefix p x M :
 scoped Term x (prepend_prefix p M) =
 prefix_ok p x && scoped Term (prefix_depth p x) M.
Proof.
 revert x; induction p as [|c p IH]; intros x; cbn [prepend_prefix prefix_ok prefix_depth fold_left].
 - reflexivity.
 - rewrite scoped_prepend,IH. destruct (arity_ok (shape c) (length (args c))),
   (forallb (scoped (argument_sort (shape c)) x) (args c)),
   (prefix_ok p (run_action (shape_action (shape c)) x)); reflexivity.
Qed.
Corollary scoped_prefix_continuation p x M :
 scoped Term x (prepend_prefix p M)=true -> scoped Term (prefix_depth p x) M=true.
Proof. rewrite scoped_prefix; now intros H; apply andb_true_iff in H. Qed.

(** Local references after a path are either new binder slots, incoming
    references shifted by the surviving local additions, or out of scope.
    Introduced j denotes slot j (newest surviving binder first); a separate
    stack below identifies these slots with positions in the path. *)
Inductive LocalOrigin :=
| Introduced (slot:nat)
| Inherited (index:nat)
| OutOfScope.
Definition local_origin (f:ScopeAction ScopeAxis) a depth i : LocalOrigin :=
 let d := increment f (Local a) in
 if i <? d then Introduced i
 else if keep f (Local a) && (i-d <? depth) then Inherited (i-d)
 else OutOfScope.

Theorem local_origin_introduced f a depth i j :
 local_origin f a depth i=Introduced j <->
 i=j /\ i<increment f (Local a).
Proof.
 unfold local_origin. destruct (i <? increment f (Local a)) eqn:E.
 - apply Nat.ltb_lt in E; split; intros H; [inversion H; subst; lia|destruct H as [-> _]; reflexivity].
 - apply Nat.ltb_ge in E. destruct (keep f (Local a) && (i-increment f (Local a) <? depth)); split; intros H; [discriminate|lia|discriminate|lia].
Qed.
Theorem local_origin_inherited f a depth i j :
 local_origin f a depth i=Inherited j <->
 keep f (Local a)=true /\ i=increment f (Local a)+j /\ j<depth.
Proof.
 unfold local_origin. destruct (i <? increment f (Local a)) eqn:E.
 - apply Nat.ltb_lt in E; split; intros H; [discriminate|lia].
 - apply Nat.ltb_ge in E. destruct (keep f (Local a)) eqn:Ef; cbn [andb].
   + destruct (i-increment f (Local a) <? depth) eqn:Et.
     * apply Nat.ltb_lt in Et. split; intros H.
       -- injection H as H; subst j; repeat split; auto; lia.
       -- destruct H as [_ [H1 H2]]. f_equal; lia.
     * apply Nat.ltb_ge in Et. split; intros H; [discriminate|lia].
   + split; intros H; [discriminate|destruct H as [H _]; discriminate].
Qed.
Theorem local_origin_out_of_scope f a depth i :
 local_origin f a depth i=OutOfScope <->
 bit (keep f (Local a))*depth+increment f (Local a)<=i.
Proof.
 unfold local_origin. destruct (i <? increment f (Local a)) eqn:E.
 - apply Nat.ltb_lt in E. split; intros H; [discriminate|lia].
 - apply Nat.ltb_ge in E.
   destruct (keep f (Local a)); cbn [bit andb].
   + destruct (i-increment f (Local a) <? depth) eqn:Et.
     * apply Nat.ltb_lt in Et. split; intros H; [discriminate|lia].
     * apply Nat.ltb_ge in Et. split; intros H; [lia|reflexivity].
   + split; intros H; [lia|reflexivity].
Qed.
Corollary local_origin_scoped f a x i :
 ref_scoped a (run_action f x) (BVar i)=true <->
 local_origin f a (x (Local a)) i<>OutOfScope.
Proof.
 cbn [ref_scoped]. rewrite Nat.ltb_lt. unfold not. rewrite local_origin_out_of_scope. unfold run_action; lia.
Qed.

(** Surviving introduced binder positions along a scope edge path. Branch
    edges are identity transitions, and a later seal clears the blocked axis. *)
Definition binder_stack_step a (edge:ScopeEdge) (pos:nat) (xs:list nat) :=
 let f:=edge_action edge in
 let kept:=if keep f (Local a) then xs else [] in
 if increment f (Local a)=?1 then pos::kept else kept.
Fixpoint binder_stack a (p:list ScopeEdge) (pos:nat) (xs:list nat) : list nat :=
 match p with []=>xs | e::rest=>binder_stack a rest (S pos) (binder_stack_step a e pos xs) end.
Definition surviving_binder_positions a p := binder_stack a p 0 [].

Lemma edge_increment_small e a : increment (edge_action e) (Local a)<=1.
Proof.
 destruct e as [s|s]; [destruct s as [mode|b r|ax]|]; try destruct b; destruct a; simpl; lia.
Qed.
Lemma binder_stack_step_length a e pos xs :
 length (binder_stack_step a e pos xs)=
 bit (keep (edge_action e) (Local a))*length xs+increment (edge_action e) (Local a).
Proof.
 unfold binder_stack_step. pose proof (edge_increment_small e a) as H.
 destruct (keep (edge_action e) (Local a)),(increment (edge_action e) (Local a)=?1) eqn:E;
 cbn [bit length] in *; apply Nat.eqb_eq in E || apply Nat.eqb_neq in E; lia.
Qed.
Theorem binder_stack_length a p pos xs :
 length (binder_stack a p pos xs)=
 run_action (edge_path_action p) (fun _=>length xs) (Local a).
Proof.
 revert pos xs; induction p as [|e p IH]; intros pos xs.
 - cbn [binder_stack edge_path_action map path_action]; rewrite run_identity; reflexivity.
 - cbn [binder_stack edge_path_action map path_action].
   rewrite IH,run_compose,binder_stack_step_length. unfold run_action.
   reflexivity.
Qed.
Corollary surviving_binder_count a p :
 length (surviving_binder_positions a p)=increment (edge_path_action p) (Local a).
Proof. unfold surviving_binder_positions; rewrite binder_stack_length; unfold run_action; simpl; lia. Qed.
Theorem introduced_slot_has_position a p depth i j :
 local_origin (edge_path_action p) a depth i=Introduced j ->
 exists pos, nth_error (surviving_binder_positions a p) j=Some pos.
Proof.
 intro H; apply local_origin_introduced in H as [<- Hi].
 rewrite <- surviving_binder_count in Hi.
 destruct (nth_error (surviving_binder_positions a p) i) eqn:E; [eauto|].
 apply nth_error_None in E; lia.
Qed.

(** Context-only projection and extension laws.  They do not assert that
    the corresponding term cells commute or can be erased without checking. *)
Lemma project_local_stage_keep m D C :
 seal_mask m (Local Stage)=true ->
 project_ctx (Seal m) (push_local (StageDomain D) C) =
 push_local (StageDomain D) (project_ctx (Seal m) C).
Proof. destruct m as [[s t]|]; [destruct s,t|]; try discriminate; reflexivity. Qed.
Lemma project_local_stage_drop m D C :
 seal_mask m (Local Stage)=false ->
 project_ctx (Seal m) (push_local (StageDomain D) C) =
 project_ctx (Seal m) C.
Proof. destruct m as [[s t]|]; [destruct s,t|]; try discriminate; reflexivity. Qed.
Lemma project_local_term_drop m A C :
 project_ctx (Seal m) (push_local (TermDomain A) C) = project_ctx (Seal m) C.
Proof. destruct m as [[s t]|]; [destruct s,t|]; reflexivity. Qed.
Theorem project_local_domain m d C :
 project_ctx (Seal m) (push_local d C) =
 if seal_mask m (Local (domain_axis d))
 then push_local d (project_ctx (Seal m) C)
 else project_ctx (Seal m) C.
Proof.
 destruct d as [D|A]; cbn [domain_axis].
 - destruct (seal_mask m (Local Stage)) eqn:E; [apply project_local_stage_keep|apply project_local_stage_drop]; exact E.
 - rewrite seal_mask_proper; apply project_local_term_drop.
Qed.

Lemma project_free_domain m d C :
 project_ctx (Seal m) (push_free d C) =
 if seal_mask m (Free (domain_axis d))
 then push_free d (project_ctx (Seal m) C)
 else project_ctx (Seal m) C.
Proof. destruct m as [[s t]|],d; try destruct s,t; reflexivity. Qed.
Lemma project_padding m rs rt C :
 project_ctx (Seal m) (pad_ctx rs rt C) =
 pad_ctx (if seal_mask m (Free Stage) then rs else 0)
         (if seal_mask m (Free Term) then rt else 0)
         (project_ctx (Seal m) C).
Proof. destruct m as [[s t]|]; try destruct s,t; reflexivity. Qed.

Inductive ContextEdge :=
| ExtendEdge (d : Domain)
| ProjectEdge (m : SealMode)
| UnchangedEdge.
Definition context_edge_action e : ScopeAction ScopeAxis :=
 match e with ExtendEdge d=>shape_action (shape (domain_cell Pi d))
 | ProjectEdge m=>shape_action (Seal m) | UnchangedEdge=>identity_action end.
Definition run_context_edge e C :=
 match e with ExtendEdge d=>push_local d C | ProjectEdge m=>project_ctx (Seal m) C
 | UnchangedEdge=>C end.
Definition context_path p C := fold_left (fun C e=>run_context_edge e C) p C.
Definition context_path_action p := path_action (map context_edge_action p).
Lemma context_edge_depth e C a :
 cdepth (run_context_edge e C) a = run_action (context_edge_action e) (cdepth C) a.
Proof.
 destruct e; simpl; [symmetry; apply depth_push_local|symmetry; apply depth_seal|symmetry; apply run_identity].
Qed.
Theorem context_path_depth p C a :
 cdepth (context_path p C) a = run_action (context_path_action p) (cdepth C) a.
Proof.
 revert C a; induction p as [|e p IH]; intros C a.
 - cbn [context_path fold_left context_path_action map path_action]; rewrite run_identity; reflexivity.
 - cbn [context_path fold_left context_path_action map path_action].
   rewrite IH,run_compose. unfold run_action. now rewrite context_edge_depth.
Qed.

Lemma binder_stack_step_member a e pos xs j :
 In j (binder_stack_step a e pos xs) <->
 (j=pos /\ increment (edge_action e) (Local a)=1) \/
 (In j xs /\ keep (edge_action e) (Local a)=true).
Proof.
 unfold binder_stack_step. destruct (keep (edge_action e) (Local a)) eqn:K,
    (increment (edge_action e) (Local a)=?1) eqn:I.
 all: simpl.
 - apply Nat.eqb_eq in I; intuition congruence.
 - apply Nat.eqb_neq in I; intuition congruence.
 - apply Nat.eqb_eq in I; intuition congruence.
 - apply Nat.eqb_neq in I; intuition congruence.
Qed.
Lemma edge_path_keep_cons e p a :
 keep (edge_path_action (e::p)) a =
 keep (edge_path_action p) a && keep (edge_action e) a.
Proof. reflexivity. Qed.

(** A surviving binder tag really is an introducing edge at that position,
    and all edges after it retain the corresponding local axis. Conversely
    every such position survives. *)
Theorem binder_stack_origin a p pos xs j :
 In j (binder_stack a p pos xs) <->
 (In j xs /\ keep (edge_path_action p) (Local a)=true) \/
 (exists pre e post, p=pre++e::post /\ j=pos+length pre /\
  increment (edge_action e) (Local a)=1 /\
  keep (edge_path_action post) (Local a)=true).
Proof.
 revert pos xs; induction p as [|e p IH]; intros pos xs.
 - cbn [binder_stack edge_path_action map path_action identity_action keep].
   split; [auto|intros [[H _]|[pre [e [post [H _]]]]]; [exact H|destruct pre; discriminate]].
 - cbn [binder_stack]. rewrite IH.
   rewrite binder_stack_step_member,edge_path_keep_cons,andb_true_iff.
   split.
   + intros [[Hstep Hrest]|[pre [ed [post [Hp [Hj [Hincr Hrest]]]]]]]; [destruct Hstep as [[Hj Hincr]|[Hj Hkeep]]|].
     * right. exists [],e,p; simpl; repeat split; auto; lia.
     * left; tauto.
     * right. exists (e::pre),ed,post. simpl. repeat split; auto; [now rewrite Hp|lia].
   + intros [[Hj [Hrest Hkeep]]|[pre [ed [post [Hp [Hj [Hincr Hrest]]]]]]].
     * left; tauto.
     * destruct pre as [|h pre].
       -- cbn in Hp,Hj; inversion Hp; subst; left; split; [left; split; [lia|exact Hincr]|exact Hrest].
       -- cbn in Hp,Hj. inversion Hp; subst.
          right. exists pre,ed,post; repeat split; auto; lia.
Qed.
Corollary introduced_slot_position_origin a p depth i j :
 local_origin (edge_path_action p) a depth i=Introduced j ->
 exists pos pre e post,
 nth_error (surviving_binder_positions a p) j=Some pos /\
 p=pre++e::post /\ pos=length pre /\
 increment (edge_action e) (Local a)=1 /\
 keep (edge_path_action post) (Local a)=true.
Proof.
 intro H. destruct (introduced_slot_has_position _ _ _ _ _ H) as [pos Hpos].
 pose proof (nth_error_In _ _ Hpos) as Hin.
 unfold surviving_binder_positions in Hin. apply binder_stack_origin in Hin.
 destruct Hin as [[Hin _]|[pre [e [post [Hp [Hpos' [Hi Hk]]]]]]].
 - contradiction.
 - exists pos,pre,e,post; repeat split; auto.
Qed.


(** The executable boundary editor and the bounded origin judgement agree
    whenever the recovered index lies in the incoming context. *)
Theorem boundary_origin_exact f a depth i j :
  local_origin f a depth i=Inherited j <->
  entrance f a (BVar i)=Some (BVar j) /\ j<depth.
Proof.
  rewrite local_origin_inherited. unfold entrance.
  destruct (keep f (Local a)) eqn:K; cbn [andb].
  - destruct (increment f (Local a) <=? i)%nat eqn:E;
    [apply Nat.leb_le in E|apply Nat.leb_gt in E].
    + split.
      * intros [_ [Hi Hj]]. split; [f_equal; f_equal; lia|exact Hj].
      * intros [H Hj]; injection H as H; repeat split; auto; lia.
    + split; [lia|intros [H _]; discriminate].
  - split; intros H; destruct H as [H _]; discriminate.
Qed.
