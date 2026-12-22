(** Open stage substitution algebra, with arbitrary cutoffs. *)
From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeClosureCongruence NativeOpenSubCongruence
 NativeInstantiationAlgebra NativeCanonicityShapes NativeCanonicityProgress
 Internal.ReductionTransport Internal.OperationTransport Internal.TapeEncoding Internal.EncodingEquivalence.
From VTape Require Import NativeStageWeakening.
From VTape Require Internal.TapeScope Internal.ReductionBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := prepend (at level 60,right associativity).

Lemma stage_sub_other_depth p d2 d4 M :
 sub_at Stage (stage p) d2 d4 M = sub Stage (stage p) d2 M.
Proof.
 unfold sub; rewrite !sub_at_reference. unfold ReductionBridge.sub_at; cbn [axis_eqb axis_num ReductionBridge.axis_num].
 rewrite (TapeScope.sub_at_2_d4_irrel _ _ d2 d4 0); reflexivity.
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
 destruct (map_opt_sub_raw _ _ _ _ _ Ha) as [Har [Hl Hys]].
 change (checked (edit (advance_sub Stage) (sub_leaf Stage (stage p)) (sub_depths Stage k) (c |>> M)) = Some (with_args ys c |>> N)).
 rewrite edit_prepend, Har. cbn [bind_opt].
 destruct (keep (shape_action (shape c)) (Local Stage)) eqn:E.
 - assert (Hadv : exists st, advance_sub Stage (shape c) (sub_depths Stage k) = Some st) by (unfold advance_sub; rewrite E; eauto).
   destruct Hadv as [[d2 d4] Hadv]. rewrite Hadv.
   pose proof (advance_sub_selected _ _ _ _ Hadv) as Hk.
   change (d2 = k+increment (shape_action (shape c)) (Local Stage)) in Hk.
   assert (Hsub : sub_at Stage (stage p) d2 d4 M = Some N) by (rewrite stage_sub_other_depth,Hk; exact Hm).
   destruct (checked_some _ _ Hsub) as [Hmr Hnr].
   change (checked (option_map (prepend (with_args ys c)) (edit (advance_sub Stage) (sub_leaf Stage (stage p)) (d2,d4) M)) = Some (with_args ys c |>> N)).
   change (edit (advance_sub Stage) (sub_leaf Stage (stage p)) (d2,d4) M = Some N) in Hmr.
   rewrite Hmr. unfold checked; cbn [option_map bind_opt]. rewrite structuralb_prepend.
   cbn [with_args shape args]. rewrite Hl,Harity,Hys,Hnr; reflexivity.
 - assert (Hadv:advance_sub Stage (shape c) (sub_depths Stage k)=None) by (unfold advance_sub; now rewrite E).
   rewrite Hadv. inversion Hm; subst N. unfold checked; cbn [bind_opt]. rewrite structuralb_prepend.
   cbn [with_args shape args]. now rewrite Hl,Harity,Hys,HM.
Qed.
Definition stage_subst p k M := match sub Stage (stage p) k M with Some N=>N|None=>M end.
Lemma stage_subst_exact p k M : structuralb M=true -> sub Stage (stage p) k M=Some (stage_subst p k M).
Proof. intro H; unfold stage_subst. destruct (native_sub_cutoff_total Stage (stage p) k M (ex_intro _ p eq_refl) H) as [N [HN _]]; now rewrite HN. Qed.
Lemma stage_subst_struct p k M : structuralb M=true -> structuralb (stage_subst p k M)=true.
Proof. intro H; apply (checked_some _ _ (stage_subst_exact p k M H)). Qed.
Lemma stage_subst_raw p k M : structuralb M=true ->
 erase (stage_subst p k M)=O.sub 2 (erase (stage p)) k (erase M).
Proof.
 intro H; pose proof (stage_subst_exact p k M H) as E. rewrite sub_reference in E.
 apply ReductionBridge.sub_erase in E as [_ E]; exact E.
Qed.
Lemma stage_subst_lift_cancel p k M : structuralb M=true ->
 stage_subst p k (lift Stage 1 k M)=M.
Proof.
 intros H. unfold stage_subst. rewrite native_sub_lift_cancel by exact H; reflexivity.
Qed.
Lemma stage_subst_lift_stage p k M : structuralb M=true ->
 stage_subst p (S k) (lift Stage 1 0 M)=lift Stage 1 0 (stage_subst p k M).
Proof.
 intro H.
 assert (E : erase (stage_subst p (S k) (lift Stage 1 0 M))=erase (lift Stage 1 0 (stage_subst p k M))).
 { rewrite stage_subst_raw by now apply lift_structural_native.
   rewrite !native_lift_erase,stage_subst_raw by exact H.
   cbn [axis_num]. rewrite !TapeScope.sub_2_eq.
   apply structural_equiv in H.
   symmetry. replace (S k) with (k+1) by lia. apply TapeScope.lift_sub_at_2_le; auto; lia. }
 apply (f_equal read) in E; now rewrite !read_erase in E.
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
 intros Hq HM E. pose proof (image_structural a q Hq) as Hqs.
 pose proof (checked_some _ _ E) as [_ HU].
 rewrite sub_reference in E |- *; apply ReductionBridge.sub_erase in E as [_ E].
 apply ReductionBridge.sub_erase; split; [now apply stage_subst_struct|].
 rewrite !stage_subst_raw by auto. rewrite E.
 apply structural_equiv in HM,Hqs.
 destruct (stage_image_legacy (stage p) (ex_intro _ p eq_refl)) as [mp Hp].
 destruct a; cbn [axis_num ReductionBridge.axis_num bump axis_eqb bit].
 - destruct (stage_image_legacy q Hq) as [mq Hq'].
   pose proof (TapeScope.sub_at_sub_zero_2_2 _ 1 mp _ 1 mq _ k 0 Hp Hq' HM) as He.
   rewrite !TapeScope.sub_2_eq in He. rewrite !TapeScope.sub_2_eq. replace (k+1) with (S k) by lia. exact He.
 - rewrite Nat.add_0_r. rewrite !TapeScope.sub_2_eq, !TapeScope.sub_4_eq.
   pose proof (TapeScope.sub_at_sub_zero_2_4 _ 1 mp _ _ k 0 Hp Hqs HM) as He. rewrite ?TapeScope.sub_2_eq,?TapeScope.sub_4_eq in He. exact He.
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
