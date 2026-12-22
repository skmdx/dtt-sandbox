(** Open stage substitution algebra, with arbitrary cutoffs. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeLocalInstantiation NativeOpenSubCongruence NativeCanonicityShapes NativeCanonicity.
From VTape Require Import NativeTermWeakening.
From VTape Require Import NativeParallelDevelopment.
From VTape Require Import NativeRawAssignmentFusion.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma stage_sub_other_depth p d2 d4 M :
 sub_at Stage (stage p) d2 d4 M = sub Stage (stage p) d2 M.
Proof.
 exact (native_sub_stage_second M (stage p) d2 d4 0).
Qed.
Lemma stage_sub_prepend p k c M ys N :
 structuralb (c|>>M)=true ->
 map_opt (sub Stage (stage p) k) (args c)=Some ys ->
 (if keep (shape_action (shape c)) (Local Stage)
   then sub Stage (stage p) (k+increment (shape_action (shape c)) (Local Stage)) M
   else Some M)=Some N ->
 sub Stage (stage p) k (c|>>M)=Some (with_args ys c|>>N).
Proof.
 intros Hs Ha Hm. rewrite structuralb_prepend in Hs.
 apply andb_true_iff in Hs as [Hs HM]; apply andb_true_iff in Hs as [Harity _].
 eapply native_sub_prepend_single; [apply stage_single_depth_image|exact Harity|auto|exact Ha|exact Hm].
Qed.
Definition stage_subst p k M := match sub Stage (stage p) k M with Some N=>N|None=>M end.
Lemma stage_subst_exact p k M : structuralb M=true -> sub Stage (stage p) k M=Some (stage_subst p k M).
Proof. intro H; unfold stage_subst. destruct (native_sub_cutoff_total Stage (stage p) k M (ex_intro _ p eq_refl) H) as [N [HN _]]; now rewrite HN. Qed.
Lemma stage_subst_struct p k M : structuralb M=true -> structuralb (stage_subst p k M)=true.
Proof. intro H; apply (checked_some _ _ (stage_subst_exact p k M H)). Qed.
Lemma stage_subst_lift_cancel p k M : structuralb M=true ->
 stage_subst p k (lift Stage 1 k M)=M.
Proof.
 intros H. unfold stage_subst. rewrite native_sub_lift_cancel by exact H; reflexivity.
Qed.
Lemma stage_subst_lift_stage p k M : structuralb M=true ->
 stage_subst p (S k) (lift Stage 1 0 M)=lift Stage 1 0 (stage_subst p k M).
Proof.
 intro H.
 pose proof (native_lift_sub_before_checked Stage Stage (stage p) M (stage_subst p k M)
   1 0 k 0 I (Nat.le_0_l _) (stage_subst_exact p k M H)) as E.
 unfold sub_at_pair,raised_local in E; cbn [fst snd axis_eqb] in E.
 replace (k+1) with (S k) in E by lia.
 change (sub Stage (stage p) (S k) (lift Stage 1 0 M)=Some (lift Stage 1 0 (stage_subst p k M))) in E.
 rewrite stage_subst_exact in E by now apply lift_structural_native.
 congruence.
Qed.
Lemma stage_subst_lift_term p k M : structuralb M=true ->
 stage_subst p k (lift Term 1 0 M)=lift Term 1 0 (stage_subst p k M).
Proof.
 intro H. pose proof (native_sub_stage_lift_term (stage p) k 0 M (ex_intro _ p eq_refl) H) as E.
 rewrite !stage_subst_exact in E by auto using lift_structural_native; simpl in E. now inversion E.
Qed.
Lemma stage_subst_beta p k a q M U :
 Image a q -> structuralb M=true -> sub a q 0 M=Some U ->
 sub a (stage_subst p k q) 0 (stage_subst p (k+bump Stage a) M)=Some (stage_subst p k U).
Proof.
 intros Hq HM E.
 pose proof (image_structural a q Hq) as Hqs.
 pose proof (checked_some _ _ E) as [_ HU].
 pose proof (native_raw_single_substitution_beta Stage a (stage p) q M k
    (stage_single_depth_image (stage p)) (ex_intro _ p eq_refl) Hq HM) as Hb.
 change (bit (axis_eqb Stage a)) with (bump Stage a) in Hb.
 rewrite E in Hb; cbn [bind_opt] in Hb.
 rewrite (stage_subst_exact p k U HU), (stage_subst_exact p k q Hqs),
    (stage_subst_exact p (k+bump Stage a) M HM) in Hb.
 cbn [bind_opt] in Hb. symmetry; exact Hb.
Qed.
From VTape Require Import NativeSNSubstitution NativeTypingScope.
Lemma stage_subst_scope_id p k a M fs ls ft lt :
 scoped a (depth4 fs ls ft lt) M=true -> ls<=k -> stage_subst p k M=M.
Proof. intros H Hl. unfold stage_subst; now rewrite (sub_absent_scope Stage a (stage p) k M fs ls ft lt H Hl). Qed.
Lemma stage_subst_apply p k a P M :
 structuralb (cell_apply a P|>>M)=true ->
 stage_subst p k (cell_apply a P|>>M)=cell_apply a (stage_subst p k P)|>>stage_subst p k M.
Proof.
 intro H; unfold stage_subst at 1.
 assert (HP:structuralb P=true).
 { rewrite structuralb_prepend in H; cbn in H; repeat rewrite andb_true_iff in H; tauto. }
 assert (HM:structuralb M=true) by (rewrite structuralb_prepend in H; apply andb_true_iff in H; tauto).
 pose proof (stage_subst_exact p k P HP) as EP; pose proof (stage_subst_exact p k M HM) as EM.
 erewrite stage_sub_prepend; [reflexivity|exact H|cbn [map_opt bind_opt args cell_apply]; now rewrite EP|].
 cbn [cell_apply shape shape_action identity_action keep increment]; now rewrite Nat.add_0_r.
Qed.
Lemma stage_subst_seal p k mode M :
 structuralb (cell_seal mode|>>M)=true ->
 stage_subst p k (cell_seal mode|>>M)=cell_seal mode|>>
   (if seal_mask mode (Local Stage) then stage_subst p k M else M).
Proof.
 intro H; unfold stage_subst at 1.
 assert (HM:structuralb M=true) by (rewrite structuralb_prepend in H; apply andb_true_iff in H; tauto).
 erewrite stage_sub_prepend; [reflexivity|exact H|reflexivity|].
 cbn [cell_seal shape shape_action keep increment]; rewrite Nat.add_0_r.
 destruct (seal_mask mode (Local Stage)); [apply stage_subst_exact; exact HM|reflexivity].
Qed.
Lemma stage_subst_term_dom p k r A M :
 structuralb (cell_term r A|>>M)=true ->
 stage_subst p k (cell_term r A|>>M)=cell_term r (stage_subst p k A)|>>stage_subst p k M.
Proof.
 intro H; unfold stage_subst at 1.
 assert (HA:structuralb A=true).
 { rewrite structuralb_prepend in H; cbn in H; repeat rewrite andb_true_iff in H; tauto. }
 assert (HM:structuralb M=true) by (rewrite structuralb_prepend in H; apply andb_true_iff in H; tauto).
 pose proof (stage_subst_exact p k A HA) as EA.
 erewrite stage_sub_prepend; [reflexivity|exact H|cbn [map_opt bind_opt args cell_term]; now rewrite EA|].
 cbn [cell_term shape shape_action keep increment binder_axis]; rewrite Nat.add_0_r. now apply stage_subst_exact.
Qed.
Lemma stage_subst_var p k v : stage_subst p k (var v)=var v.
Proof. destruct v; reflexivity. Qed.
Lemma stage_subst_conv p k A B :
 ScopedImage Stage (stage p) -> Conv A B -> Conv (stage_subst p k A) (stage_subst p k B).
Proof.
 intros HP HC; destruct HC as [HA [HB Hrest]].
 eapply (open_sub_conv_general Stage (stage p) k A B); [exact HP|exact (conj HA (conj HB Hrest))|apply stage_subst_exact; now apply raw_wf_structural|apply stage_subst_exact; now apply raw_wf_structural].
Qed.
From VTape Require Import NativeStageSlice.
Lemma stage_subst_stage_atom p k s :
 stage_subst p k (stage s)=stage (inst_stage_at p k s).
Proof. unfold stage_subst; now rewrite sub_stage_atom_slice.
Qed.
Lemma stage_subst_univ p k s :
 stage_subst p k (univ s)=univ (inst_stage_at p k s).
Proof. unfold stage_subst; now rewrite sub_universe_slice.
Qed.
Definition stage_subst_domain p k d :=
 match d with StageDomain D=>StageDomain (inst_decl_at p k D) | TermDomain A=>TermDomain (stage_subst p k A) end.
Definition stage_subst_query p k (q:Query) :=
 match q with inl s=>inl (inst_stage_at p k s) | inr P=>inr (stage_subst p k P) end.
Lemma stage_subst_stages_map p k ss :
 map_opt (sub Stage (stage p) k) (map stage ss)=Some (map stage (map (inst_stage_at p k) ss)).
Proof.
 induction ss; cbn [map map_opt bind_opt]; auto.
 rewrite (stage_subst_exact p k (stage a) eq_refl), stage_subst_stage_atom, IHss; reflexivity.
Qed.
Lemma stage_subst_dom_cell p k r d M : structuralb (domain_cell r d|>>M)=true ->
 stage_subst p k (domain_cell r d|>>M)=domain_cell r (stage_subst_domain p k d)|>>stage_subst p (k+domain_delta d) M.
Proof.
 destruct d as [[lim up lows]|A]; cbn [stage_subst_domain domain_cell domain_delta].
 - intro H; unfold stage_subst at 1.
   assert (HM:structuralb M=true) by (rewrite structuralb_prepend in H; apply andb_true_iff in H; tauto).
   erewrite stage_sub_prepend; [reflexivity|exact H| |].
   + unfold cell_stage; cbn [args]. exact (stage_subst_stages_map p k (up::lows)).
   + change (sub Stage (stage p) (k+1) M=Some (stage_subst p (k+1) M)). now apply stage_subst_exact.
 - rewrite Nat.add_0_r; apply stage_subst_term_dom.
Qed.
Lemma stage_subst_domain_axis p k d : domain_axis (stage_subst_domain p k d)=domain_axis d.
Proof. destruct d; reflexivity. Qed.
Lemma stage_subst_delta p k d : domain_delta (stage_subst_domain p k d)=domain_delta d.
Proof. destruct d; reflexivity. Qed.
Lemma stage_subst_delta_univ p k d s :
 stage_subst p (k+domain_delta d) (lift Stage (domain_delta d) 0 (univ s)) =
 lift Stage (domain_delta d) 0 (univ (inst_stage_at p k s)).
Proof.
 destruct d; cbn [domain_delta].
 - replace (k+1) with (S k) by lia. rewrite stage_subst_lift_stage by reflexivity. now rewrite stage_subst_univ.
 - rewrite Nat.add_0_r. change (stage_subst p k (univ (lift_stage 0 0 s))=univ (lift_stage 0 0 (inst_stage_at p k s))).
   assert (H:forall t, lift_stage 0 0 t=t).
   { intros [[n|[x|i]] off]; unfold lift_stage,lift_ref; cbn; auto; now rewrite Nat.add_0_r. }
   now rewrite !H,stage_subst_univ.
Qed.

From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStageSlice NativeTypingScope NativeCanonicityShapes NativeCanonicity NativeStageValuation NativeOpenSubCongruence.
Import ListNotations Algebraic.

Record StageSubContext (C C' : Context) (p : StageExpr) (k : nat) : Prop := {
 ssc_slice : StageSlice C C' p k;
 ssc_terms_free : free_decls (terms C') = free_decls (terms C);
 ssc_terms_cursor : next_free (terms C') = next_free (terms C);
 ssc_terms_local : local_decls (terms C') = map (stage_subst p k) (local_decls (terms C));
 ssc_terms_struct : Forall (fun A => structuralb A=true) (local_decls (terms C))
}.

Lemma stage_sub_context_scope C : WfCtx C -> ContextScope C.
Proof.
 exact (proj1 (typing_scope_mutual native_lift_stage_scoped native_lift_term_scoped native_sub_stage_scoped native_sub_term_scoped) C).
Qed.
Lemma wfctx_local_term_struct C : WfCtx C ->
 Forall (fun A => structuralb A=true) (local_decls (terms C)).
Proof.
 intros HW. destruct (stage_sub_context_scope C HW) as [_ HL].
 apply Forall_forall; intros A HA. apply In_nth_error in HA as [i E].
 eapply scoped_structural. exact (HL i A E).
Qed.
Lemma check_domain_struct C d s :
 Check C d (inl s) ->
 match d with StageDomain _ => True | TermDomain A => structuralb A=true end.
Proof.
 destruct d; intro H; [exact I|].
 inversion H; subst; cbn [query_subject query_type] in *. match goal with HT : HasType C A (univ s) |- _ => exact (raw_wf_structural _ (proj1 (native_typing_raw_wf _ _ _ HT))) end.
Qed.

Lemma stage_sub_context_here C d p :
 WfCtx C -> StageIn C p d -> StageSubContext (push_local (StageDomain d) C) C p 0.
Proof.
 intros HW HI. constructor.
 - now apply stage_slice_here.
 - reflexivity.
 - reflexivity.
 - cbn [push_local terms map_local local_decls]. rewrite map_map.
   assert (E : forall A, In A (local_decls (terms C)) -> stage_subst p 0 (lift Stage 1 0 A)=A).
   { intros A HA. apply stage_subst_lift_cancel. pose proof (wfctx_local_term_struct C HW) as Hall. apply Forall_forall with (x:=A) in Hall; [exact Hall|exact HA]. }
   assert (Emap : map (fun A => stage_subst p 0 (lift Stage 1 0 A)) (local_decls (terms C)) = map (fun A=>A) (local_decls (terms C))) by (apply map_ext_in; exact E). rewrite map_id in Emap. symmetry; exact Emap.
 - cbn [push_local terms map_local local_decls]. rewrite Forall_map.
   eapply Forall_impl; [|apply wfctx_local_term_struct; exact HW].
   intros A HA. now apply lift_structural_native.
Qed.
Lemma stage_sub_context_push_stage C C' p k d :
 StageSubContext C C' p k ->
 StageSubContext (push_local (StageDomain d) C)
                 (push_local (StageDomain (inst_decl_at p k d)) C') p (S k).
Proof.
 intros HS. constructor.
 - apply stage_slice_push_stage; exact (ssc_slice _ _ _ _ HS).
 - exact (ssc_terms_free _ _ _ _ HS).
 - exact (ssc_terms_cursor _ _ _ _ HS).
 - cbn [push_local terms local_decls map_local].
   rewrite (ssc_terms_local _ _ _ _ HS), !map_map.
   apply map_ext_in; intros A HA. symmetry; apply stage_subst_lift_stage.
   pose proof (ssc_terms_struct _ _ _ _ HS) as Hall. apply Forall_forall with (x:=A) in Hall; [exact Hall|exact HA].
 - cbn [push_local terms local_decls map_local]. rewrite Forall_map.
   eapply Forall_impl; [|exact (ssc_terms_struct _ _ _ _ HS)].
   intros A HA; now apply lift_structural_native.
Qed.
Lemma stage_sub_context_push_term C C' p k A :
 StageSubContext C C' p k -> structuralb A=true ->
 StageSubContext (push_local (TermDomain A) C) (push_local (TermDomain (stage_subst p k A)) C') p k.
Proof.
 intros HS HA. constructor.
 - apply stage_slice_push_term; exact (ssc_slice _ _ _ _ HS).
 - exact (ssc_terms_free _ _ _ _ HS).
 - exact (ssc_terms_cursor _ _ _ _ HS).
 - cbn [push_local terms local_decls append_local map]. rewrite (ssc_terms_local _ _ _ _ HS); reflexivity.
 - cbn [push_local terms local_decls append_local]. constructor; [exact HA|exact (ssc_terms_struct _ _ _ _ HS)].
Qed.
Lemma stage_sub_context_push C C' p k d s :
 StageSubContext C C' p k -> Check C d (inl s) ->
 StageSubContext (push_local d C) (push_local (stage_subst_domain p k d) C') p (k+domain_delta d).
Proof.
 intros HS HD; destruct d; cbn [stage_subst_domain domain_delta].
 - replace (k+1) with (S k) by lia; now apply stage_sub_context_push_stage.
 - rewrite Nat.add_0_r. apply stage_sub_context_push_term; [exact HS|exact (check_domain_struct C (TermDomain A) s HD)].
Qed.

Lemma stage_sub_context_project_keep C C' p k mode :
 StageSubContext C C' p k -> seal_mask mode (Local Stage)=true ->
 StageSubContext (project_ctx (Seal mode) C) (project_ctx (Seal mode) C') p k.
Proof.
 intros HS HK. constructor.
 - apply stage_slice_project_keep; [exact (ssc_slice _ _ _ _ HS)|exact HK].
 - destruct mode as [[s t]|]; [destruct s,t|]; cbn [project_ctx project_layer terms free_decls]; try reflexivity; exact (ssc_terms_free _ _ _ _ HS).
 - destruct mode as [[s t]|]; [destruct s,t|]; cbn [project_ctx project_layer terms next_free]; try reflexivity; exact (ssc_terms_cursor _ _ _ _ HS).
 - destruct mode as [[s t]|]; [destruct s,t|]; reflexivity.
 - destruct mode as [[s t]|]; [destruct s,t|]; constructor.
Qed.
Lemma stage_sub_context_project_drop C C' p k mode :
 StageSubContext C C' p k -> seal_mask mode (Local Stage)=false ->
 project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Proof.
 intros HS HD. pose proof (stage_slice_project_drop _ _ _ _ _ (ssc_slice _ _ _ _ HS) HD) as E.
 assert (Et : terms (project_ctx (Seal mode) C)=terms (project_ctx (Seal mode) C')).
 { destruct C as [S [l c L]], C' as [S' [l' c' L']].
   pose proof (ssc_terms_free _ _ _ _ HS) as Ef; pose proof (ssc_terms_cursor _ _ _ _ HS) as Ec.
   cbn in Ef,Ec; subst l' c'. destruct mode as [[s t]|]; [destruct s,t|]; reflexivity. }
 destruct (project_ctx (Seal mode) C), (project_ctx (Seal mode) C'); cbn in E,Et; congruence.
Qed.

Lemma lookup_local_term_struct L i A :
 Forall (fun A=>structuralb A=true) L ->
 lookup_local (lift Term 1 0) L i=Some A -> structuralb A=true.
Proof.
 intros H; revert i A; induction H; intros [|i] A E; simpl in E; try discriminate.
 - inversion E; subst. now apply lift_structural_native.
 - destruct (lookup_local (lift Term 1 0) l i) as [B|] eqn:EB; [|discriminate].
   inversion E; subst. apply lift_structural_native. eapply IHForall; exact EB.
Qed.
Lemma lookup_local_stage_subst p k L i :
 Forall (fun A=>structuralb A=true) L ->
 lookup_local (lift Term 1 0) (map (stage_subst p k) L) i =
 option_map (stage_subst p k) (lookup_local (lift Term 1 0) L i).
Proof.
 intros H; revert i; induction H as [|A L HA HL IH]; intros [|i]; simpl; try reflexivity.
 - now rewrite stage_subst_lift_term.
 - rewrite IH.
   destruct (lookup_local (lift Term 1 0) L i) as [B|] eqn:EB; simpl; [|reflexivity].
   rewrite stage_subst_lift_term; [reflexivity|eapply lookup_local_term_struct; eauto].
Qed.
Lemma stage_sub_context_lookup_local C C' p k i A :
 StageSubContext C C' p k ->
 lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
 lookup_local (lift Term 1 0) (local_decls (terms C')) i=Some (stage_subst p k A).
Proof.
 intros HS HA. rewrite (ssc_terms_local _ _ _ _ HS), lookup_local_stage_subst; [now rewrite HA|exact (ssc_terms_struct _ _ _ _ HS)].
Qed.
Lemma stage_sub_context_free_type C p k x T :
 WfCtx C -> lookup_free (free_decls (terms C)) x=Some T -> stage_subst p k T=T.
Proof.
 intros HW HT. destruct (stage_sub_context_scope C HW) as [HF _].
 pose proof (lookup_free_Forall (fun A=>scoped Term (depth4 (fs C) 0 (ft C) 0) A=true) _ _ _ HF HT) as Hs.
 eapply stage_subst_scope_id; [exact Hs|lia].
Qed.
Lemma stage_sub_context_head_term C C' p k v T :
 StageSubContext C C' p k -> WfCtx C ->
 HeadType C (TermCoord v) T -> HeadType C' (TermCoord v) (stage_subst p k T).
Proof.
 intros HS HW HT; destruct v as [x|i]; cbn [HeadType] in *.
 - destruct HT as [Hlt Hlook].
   rewrite (stage_sub_context_free_type C p k x T HW Hlook), (ssc_terms_free _ _ _ _ HS), (ssc_terms_cursor _ _ _ _ HS); auto.
 - eapply stage_sub_context_lookup_local; eauto.
Qed.
Theorem stage_sub_head C C' p k hd T :
 StageSubContext C C' p k -> WfCtx C -> HeadType C hd T -> WfCtx C' ->
 HasType C' (stage_subst p k (Node [] hd)) (stage_subst p k T).
Proof.
 intros HS HW HT HW'.
 destruct hd as [[|] s|v]; [contradiction| |].
 - destruct HT as [t [Hlt ->]].
   change (HasType C' (stage_subst p k (univ s)) (stage_subst p k (univ t))).
   rewrite !stage_subst_univ. apply h_head; [exact HW'|].
   exists (inst_stage_at p k t); split; [eapply stage_lt_slice; [exact (ssc_slice _ _ _ _ HS)|exact Hlt]|reflexivity].
 - change (HasType C' (stage_subst p k (var v)) (stage_subst p k T)).
   rewrite stage_subst_var. apply h_head; [exact HW'|eapply stage_sub_context_head_term; eauto].
Qed.

(** The typing mutual induction for stage substitution. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeTypingTransport NativeStageSlice NativeTypingScope NativeCanonicityShapes NativeStageValuation NativeLocalInstantiation NativeOpenSubCongruence NativeTermWeakening.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).
Lemma stage_sub_image_scope p : ScopedImage Stage (stage p).
Proof.
 destruct p as [[n|[x|i]] off]; try (exists 0,0; reflexivity).
 exists (S i),0; change (i <? S i = true); apply Nat.ltb_lt; lia.
Qed.
Lemma stage_sub_typed_struct C M T : HasType C M T -> structuralb M=true /\ structuralb T=true.
Proof. intro H; apply native_typing_raw_wf in H as [HM HT]; split; now apply raw_wf_structural. Qed.
Lemma stage_sub_check_image C d P : Check C d (inr P) -> Image (domain_axis d) P.
Proof.
 intro H; inversion H as [C0 D q HW Hstage|C0 A q HT]; subst.
 - cbn [domain_axis Image]. simpl in Hstage; destruct Hstage as [s [-> _]]; eauto.
 - cbn [domain_axis Image]. exact (proj1 (stage_sub_typed_struct _ _ _ HT)).
Qed.
Lemma stage_sub_cumul C C' p k A B :
 StageSlice C C' p k -> Cumul C A B -> Cumul C' (stage_subst p k A) (stage_subst p k B).
Proof.
 intros HS [HC|[s [t [HA [Hle HB]]]]]; [left; apply stage_subst_conv; auto using stage_sub_image_scope|].
 right; exists (inst_stage_at p k s),(inst_stage_at p k t).
 split; [rewrite <- stage_subst_univ; apply stage_subst_conv; auto using stage_sub_image_scope|].
 split; [eauto using stage_le_slice|rewrite <- stage_subst_univ; apply stage_subst_conv; auto using stage_sub_image_scope].
Qed.
Lemma stage_sub_sealed_type p k C mode T s :
 seal_mask mode (Local Stage)=false ->
 HasType (project_ctx (Seal mode) C) T (univ s) -> stage_subst p k T=T.
Proof.
 intros H HT; apply native_typing_scope in HT as [_ [HS _]].
 assert (E:depth_stage (project_ctx (Seal mode) C)=0).
 { destruct mode as [[b t]|]; try destruct b,t; reflexivity || discriminate. }
 unfold cdepth in HS; rewrite E in HS.
 eapply stage_subst_scope_id; [exact HS|lia].
Qed.

Section Transport.
Variable R : Context -> Context -> StageExpr -> nat -> Prop.
Hypothesis R_slice : forall C C' p k, R C C' p k -> StageSlice C C' p k.
Hypothesis R_push : forall C C' p k d s, R C C' p k -> WfCtx C -> Check C d (inl s) ->
 R (push_local d C) (push_local (stage_subst_domain p k d) C') p (k+domain_delta d).
Hypothesis R_keep : forall C C' p k mode, R C C' p k -> seal_mask mode (Local Stage)=true ->
 R (project_ctx (Seal mode) C) (project_ctx (Seal mode) C') p k.
Hypothesis R_drop : forall C C' p k mode, R C C' p k -> seal_mask mode (Local Stage)=false ->
 project_ctx (Seal mode) C=project_ctx (Seal mode) C'.
Hypothesis R_head : forall C C' p k hd T, R C C' p k -> WfCtx C ->
 HeadType C hd T -> WfCtx C' -> HasType C' (stage_subst p k (Node [] hd)) (stage_subst p k T).

(** Structural side conditions at cell boundaries, independent of the source typing induction. *)
Lemma stage_transport_binder_struct C d role M T r :
 Check C d (inl r) -> HasType (push_local d C) M T ->
 structuralb (domain_cell role d|>>M)=true.
Proof.
 intros HD HM. pose proof (proj1 (stage_sub_typed_struct _ _ _ HM)) as HS.
 rewrite structuralb_prepend,HS,andb_true_r.
 destruct d as [[lim up lows]|A].
 - unfold domain_cell,cell_stage; cbn [shape args arity_ok].
   rewrite length_map; cbn [length Nat.leb andb]. apply forallb_forall.
   intros x Hx. apply in_map_iff in Hx as [z [<- _]]. reflexivity.
 - pose proof (check_domain_struct _ _ _ HD) as H.
   cbn [domain_cell cell_term shape args arity_ok forallb]. now rewrite H.
Qed.
Lemma stage_transport_app_struct C d P M B :
 HasType C M (domain_cell Pi d|>>B) -> Check C d (inr P) ->
 structuralb (cell_apply (domain_axis d) P|>>M)=true.
Proof.
 intros HM HD; rewrite structuralb_prepend.
 cbn [cell_apply shape args arity_ok forallb].
 rewrite (image_structural _ _ (stage_sub_check_image _ _ _ HD)),
   (proj1 (stage_sub_typed_struct _ _ _ HM)); reflexivity.
Qed.
Definition stage_transport_state := (StageExpr * nat)%type.
Definition stage_transport_tm (st:stage_transport_state) := stage_subst (fst st) (snd st).
Definition stage_transport_rank (st:stage_transport_state) := inst_stage_at (fst st) (snd st).
Definition stage_transport_decl (st:stage_transport_state) := inst_decl_at (fst st) (snd st).
Definition stage_transport_under (st:stage_transport_state) (d:Domain) :=
 (fst st,snd st+domain_delta d).
Definition stage_transport_relation (st:stage_transport_state) C C' :=
 R C C' (fst st) (snd st) /\ WfCtx C'.

Lemma stage_substitution_transport_laws :
 @TypingTransportLaws stage_transport_state stage_transport_tm stage_transport_rank
   stage_transport_decl stage_transport_under stage_transport_relation.
Proof.
 constructor.
 - intros [p k] C C' [_ HC']; exact HC'.
 - intros [p k] C C' d r [HR HW] HD HD'.
   split; cbn [stage_transport_under fst snd].
   + eapply R_push; [exact HR|eapply termweak_check_context; exact HD|exact HD].
   + eapply ctx_local; eauto.
 - intros [p k] C C' d q [HR HW] HC HQ.
   change (StageCheck C' (inst_decl_at p k d) (stage_subst_query p k q)).
   destruct q as [s|P]; cbn [stage_subst_query].
   + eapply stage_check_slice_inl; eauto.
   + simpl in HQ; destruct HQ as [s [-> Hin]]. rewrite stage_subst_stage_atom.
     exists (inst_stage_at p k s); split; [reflexivity|eapply stage_in_slice; eauto].
 - intros [p k] C C' hd T [HR HW] HC HH. eapply R_head; eauto.
 - intros [p k] r; apply stage_subst_univ.
 - intros [p k] C C' d role M T r [HR HW] HD HM.
   change (stage_subst p k (domain_cell role d|>>M)=
     domain_cell role (stage_subst_domain p k d)|>>stage_subst p (k+domain_delta d) M).
   apply stage_subst_dom_cell; eapply stage_transport_binder_struct; eauto.
 - intros [p k] C C' d M B [HR HW] HM.
   change (stage_subst p k (domain_cell Pi d|>>B)=
     domain_cell Pi (stage_subst_domain p k d)|>>stage_subst p (k+domain_delta d) B).
   apply stage_subst_dom_cell; exact (proj2 (stage_sub_typed_struct _ _ _ HM)).
 - intros [p k] C C' d P M B [HR HW] HM HD.
   change (stage_subst p k (cell_apply (domain_axis d) P|>>M)=
     cell_apply (domain_axis (stage_subst_domain p k d)) (stage_subst p k P)|>>stage_subst p k M).
   rewrite stage_subst_domain_axis; apply stage_subst_apply; eapply stage_transport_app_struct; eauto.
 - intros [p k] C C' s t [HR HW] Hle; eapply stage_le_slice; eauto.
 - intros [p k] d r.
   change (stage_subst p (k+domain_delta d) (lift Stage (domain_delta d) 0 (univ r))=
     lift Stage (domain_delta (stage_subst_domain p k d)) 0 (univ (inst_stage_at p k r))).
   rewrite stage_subst_delta; apply stage_subst_delta_univ.
 - intros [p k] C C' d P M B B' [HR HW] HM HD E.
   change (sub (domain_axis (stage_subst_domain p k d)) (stage_subst p k P) 0
     (stage_subst p (k+domain_delta d) B)=Some (stage_subst p k B')).
   rewrite stage_subst_domain_axis.
   pose proof (proj2 (stage_sub_typed_struct _ _ _ HM)) as HB.
   assert (Hstr:structuralb B=true) by (rewrite structuralb_prepend in HB; apply andb_true_iff in HB; tauto).
   pose proof (stage_subst_beta p k (domain_axis d) P B B' (stage_sub_check_image _ _ _ HD) Hstr E) as E'.
   assert (Hdel : bump Stage (domain_axis d)=domain_delta d) by (destruct d; reflexivity).
   now rewrite Hdel in E'.
 - intros [p k] C C' M A B r [HR HW] HM HC HB; eapply stage_sub_cumul; eauto.
 - intros [p k] C C' mode E T r [HR HW] HC HT HE.
   pose proof (proj1 (stage_sub_typed_struct _ _ _ (h_seal C mode E T r HC HT HE))) as Hstr.
   destruct (seal_mask mode (Local Stage)) eqn:Hkeep.
   + left; exists (p,k); split.
     * split; cbn [stage_transport_relation fst snd]; [eauto|apply native_project_wf; exact HW].
     * unfold stage_transport_tm; cbn [fst snd]. rewrite stage_subst_seal by exact Hstr. rewrite Hkeep. auto.
   + right; split; [eauto|split].
     * unfold stage_transport_tm; cbn [fst snd]. rewrite stage_subst_seal by exact Hstr. now rewrite Hkeep.
     * eapply stage_sub_sealed_type; eauto.
Qed.

Theorem stage_substitution_typing_mutual :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> forall C' p k, R C C' p k -> WfCtx C' ->
    Check C' (stage_subst_domain p k d) (stage_subst_query p k q)) /\
 (forall C M T, HasType C M T -> forall C' p k, R C C' p k -> WfCtx C' ->
    HasType C' (stage_subst p k M) (stage_subst p k T)).
Proof.
 split; [intros; exact I|split].
 - intros C d q H C' p k HR HW.
   exact (@transport_check stage_transport_state stage_transport_tm stage_transport_rank stage_transport_decl
     stage_transport_under stage_transport_relation stage_substitution_transport_laws
     C d q H (p,k) C' (conj HR HW)).
 - intros C M T H C' p k HR HW.
   exact (@transport_typing stage_transport_state stage_transport_tm stage_transport_rank stage_transport_decl
     stage_transport_under stage_transport_relation stage_substitution_transport_laws
     C M T H (p,k) C' (conj HR HW)).
Qed.
End Transport.


Theorem native_stage_substitution_general C C' p k M T :
 StageSubContext C C' p k -> WfCtx C' -> HasType C M T ->
 HasType C' (stage_subst p k M) (stage_subst p k T).
Proof.
 intros HR HW HT.
 apply (proj2 (proj2 (stage_substitution_typing_mutual StageSubContext
   ssc_slice
   (fun C C' p k d s H _ HD => stage_sub_context_push C C' p k d s H HD)
   stage_sub_context_project_keep stage_sub_context_project_drop stage_sub_head)) C M T HT C' p k HR HW).
Qed.
Theorem native_typed_stage_substitution C d p M T U V :
 WfCtx C -> StageIn C p d -> HasType (push_local (StageDomain d) C) M T ->
 sub Stage (stage p) 0 M=Some U -> sub Stage (stage p) 0 T=Some V ->
 HasType C U V.
Proof.
 intros HW HP HT EU EV.
 pose proof (native_stage_substitution_general _ _ _ _ _ _ (stage_sub_context_here C d p HW HP) HW HT) as H.
 destruct (stage_sub_typed_struct _ _ _ HT) as [HM Ht].
 pose proof (stage_subst_exact p 0 M HM) as E1.
 pose proof (stage_subst_exact p 0 T Ht) as E2.
 rewrite EU in E1; rewrite EV in E2; inversion E1; inversion E2; subst; exact H.
Qed.
Print Assumptions native_typed_stage_substitution.
