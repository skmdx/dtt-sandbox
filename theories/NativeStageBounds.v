(** * Uniform finite tier bounds for all valuations of a well-formed native
    context. Every declaration is bounded by a finite earlier stage expression. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicKernel NativeStageValuation.
Import ListNotations Algebraic.

Lemma eval_lift_stage_tail F B s :
 eval_stage F B (lift_stage 1 0 s) = eval_stage F (fun i => B (S i)) s.
Proof.
 destruct s as [[n|[x|i]] off]; try reflexivity.
 unfold eval_stage,lift_stage,lift_ref; simpl.
 replace (i+1)%nat with (S i) by lia; reflexivity.
Qed.

Lemma sat_decl_lift_stage_tail F B v d :
 sat_decl F B v (lift_decl 1 0 d) <-> sat_decl F (fun i => B (S i)) v d.
Proof.
 destruct d as [lim up lows]; unfold sat_decl,lift_decl; cbn [limiting upper lowers].
 rewrite eval_lift_stage_tail.
 assert (E : Forall (fun low => ord_lt (eval_stage F B low) v) (map (lift_stage 1 0) lows)
  <-> Forall (fun low => ord_lt (eval_stage F (fun i => B (S i)) low) v) lows).
 { rewrite Forall_map,!Forall_forall. split; intros H s Hs; specialize (H s Hs);
   try rewrite eval_lift_stage_tail in H; try rewrite eval_lift_stage_tail; exact H. }
 rewrite E; tauto.
Qed.

Lemma valid_stage_local_tail C d F B :
 ValidStageVal (push_local (StageDomain d) C) F B ->
 ValidStageVal C F (fun i => B (S i)).
Proof.
 intros [HF HL]; split; [exact HF|].
 intros i e Hi He. specialize (HL (S i) (lift_decl 1 0 e)).
 assert (Hlen : S i < depth_stage (push_local (StageDomain d) C)) by (change (S i < S (depth_stage C)); lia).
 assert (Hlook : lookup_local (lift_decl 1 0) (local_decls (stages (push_local (StageDomain d) C))) (S i) =
                 Some (lift_decl 1 0 e)).
 { change (option_map (lift_decl 1 0) (lookup_local (lift_decl 1 0) (local_decls (stages C)) i) = Some (lift_decl 1 0 e)).
   now rewrite He. }
 specialize (HL Hlen Hlook).
 apply sat_decl_lift_stage_tail; exact HL.
Qed.
Lemma valid_stage_local_new C d F B :
 ValidStageVal (push_local (StageDomain d) C) F B ->
 sat_decl F (fun i => B (S i)) (B 0) d.
Proof.
 intros [_ HL]. apply sat_decl_lift_stage_tail.
 apply (HL 0 (lift_decl 1 0 d)); [change (0 < S (depth_stage C)); lia|reflexivity].
Qed.

Lemma valid_stage_zerodepth_irrel C F B B' :
 depth_stage C=0 -> ValidStageVal C F B -> ValidStageVal C F B'.
Proof. intros E [HF HL]; split; [exact HF|intros i d Hi Hli; lia]. Qed.

Lemma valid_stage_free_old C d rs rt F B :
 depth_stage C = 0 ->
 ValidStageVal (pad_ctx rs rt (push_free d C)) F B ->
 ValidStageVal C F B.
Proof.
 intros Hz [HF HL]; split; [|intros i e Hi Hli; lia].
 intros x e Hlt Hlook. destruct d as [d|A].
 - eapply HF.
   + change (d_lt x (d_shift (d_shift (next_free (stages C)) 1) (Z.of_nat rs))).
     apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 Hlt).
   + change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x) = Some e).
     rewrite (d_eqb_false_lt_native _ _ Hlt); exact Hlook.
 - eapply HF.
   + change (d_lt x (d_shift (next_free (stages C)) (Z.of_nat rs))). now apply d_lt_shift_native.
   + exact Hlook.
Qed.

Lemma valid_stage_free_new C d rs rt F B :
 ValidStageVal (pad_ctx rs rt (push_free (StageDomain d) C)) F B ->
 sat_decl F (fun _ => ord_zero) (F (next_free (stages C))) d.
Proof.
 intros [HF _]. eapply HF.
 - change (d_lt (next_free (stages C)) (d_shift (d_shift (next_free (stages C)) 1) (Z.of_nat rs))).
   apply d_lt_next_native.
 - change ((if d_eqb (next_free (stages C)) (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) (next_free (stages C))) = Some d).
   unfold d_eqb,d_diff; rewrite Z.sub_diag; reflexivity.
Qed.

Lemma lookup_local_exists {A} (f : A -> A) l i :
 i < length l -> exists d, lookup_local f l i = Some d.
Proof.
 revert i; induction l as [|x xs IH]; intros [|i] Hi; simpl in *; try lia.
 - eexists; reflexivity.
 - destruct (IH i) as [d E]; [lia|]. rewrite E; eexists; reflexivity.
Qed.

Definition ContextTierBound C k : Prop :=
 forall F B, ValidStageVal C F B ->
 (forall x d, d_lt x (next_free (stages C)) ->
   lookup_free (free_decls (stages C)) x = Some d -> ord_tier (F x) < k) /\
 (forall i, i < depth_stage C -> ord_tier (B i) < k).

Definition stage_constant_bound s :=
 match base s with Ordinal n => S n | _ => 0 end.

Lemma stage_wf_eval_tier_bound C k s F B :
 ContextTierBound C k -> StageWf C s -> ValidStageVal C F B ->
 ord_tier (eval_stage F B s) < Nat.max k (stage_constant_bound s).
Proof.
 intros HC [Hsc Hwf] Hval. destruct (HC F B Hval) as [HF HL].
 destruct s as [[n|[x|i]] off].
 - cbn [eval_stage ord_add ord_lim ord_tier stage_constant_bound base offset]. lia.
 - destruct Hwf as [d [Hlt Hlook]]. pose proof (HF x d Hlt Hlook) as H.
   cbn [eval_stage ord_add ord_tier stage_constant_bound base offset]. lia.
 - change ((i <? depth_stage C)%nat = true) in Hsc.
   apply Nat.ltb_lt in Hsc. pose proof (HL i Hsc) as H.
   cbn [eval_stage ord_add ord_tier stage_constant_bound base offset]. lia.
Qed.

Lemma ord_lt_tier_le v w : ord_lt v w -> ord_tier v <= ord_tier w.
Proof. destruct v,w; unfold ord_lt,ord_le,ord_add; simpl; lia. Qed.

Lemma free_lookup_key_below C x d :
 FreeStageOrder C -> lookup_free (free_decls (stages C)) x = Some d ->
 d_lt x (next_free (stages C)).
Proof.
 intros H E. pose proof (lookup_free_in_native _ _ _ E) as Hin.
 unfold FreeStageOrder in H. apply Forall_forall with (x:=(x,d)) in H; [|exact Hin].
 exact (proj1 H).
Qed.

Theorem wfctx_stage_tier_bound C : WfCtx C -> exists k, ContextTierBound C k.
Proof.
 intro H; induction H using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I.
 - exists 0. intros F B HV; split.
   + intros x d Hlt Hlookup; discriminate.
   + intros i Hi; inversion Hi.
 - destruct IHWfCtx as [k HC].
   pose proof (wfctx_free_order C H) as Horder.
   destruct d as [d|A].
   + exists (Nat.max k (stage_constant_bound (upper d))).
     intros F B HV. pose proof (valid_stage_free_old C (StageDomain d) rs rt F B e HV) as Hold.
     pose proof (valid_stage_zerodepth_irrel C F B (fun _=>ord_zero) e Hold) as Hold0.
     pose proof (checked_stage_inhabited C d s c) as [[Hup _] _].
     pose proof (stage_wf_eval_tier_bound _ _ _ _ _ HC Hup Hold0) as Hupbound.
     pose proof (valid_stage_free_new C d rs rt F B HV) as [_ [Hnew _]].
     destruct (HC F B Hold) as [HF HL].
     split.
     * intros x d' Hlt Hlook.
       change ((if d_eqb x (next_free (stages C)) then Some d else lookup_free (free_decls (stages C)) x) = Some d') in Hlook.
       destruct (d_eqb x (next_free (stages C))) eqn:E.
       -- apply d_eqb_true_native in E; subst x. apply ord_lt_tier_le in Hnew. lia.
       -- pose proof (free_lookup_key_below _ _ _ Horder Hlook) as Hkey.
          pose proof (HF x d' Hkey Hlook); lia.
     * intros i Hi. change (i < depth_stage C) in Hi; lia.
   + exists k. intros F B HV.
     pose proof (valid_stage_free_old C (TermDomain A) rs rt F B e HV) as Hold.
     destruct (HC F B Hold) as [HF HL]; split.
     * intros x d' Hlt Hlook. change (lookup_free (free_decls (stages C)) x = Some d') in Hlook.
       apply HF with (d:=d'); [eapply free_lookup_key_below; eauto|exact Hlook].
     * intros i Hi; apply HL; exact Hi.
 - destruct IHWfCtx as [k HC]. destruct d as [d|A].
   + exists (Nat.max k (stage_constant_bound (upper d))).
     intros F B HV.
     pose proof (valid_stage_local_tail C d F B HV) as Hold.
     pose proof (checked_stage_inhabited C d s c) as [[Hup _] _].
     pose proof (stage_wf_eval_tier_bound _ _ _ _ _ HC Hup Hold) as Hupbound.
     pose proof (valid_stage_local_new C d F B HV) as [_ [Hnew _]].
     destruct (HC F (fun i=>B (S i)) Hold) as [HF HL].
     split.
     * intros x d' Hlt Hlook.
       pose proof (HF x d' Hlt Hlook); lia.
     * intros [|i] Hi.
       -- apply ord_lt_tier_le in Hnew. lia.
       -- change (S i < S (depth_stage C)) in Hi. assert (E : i < depth_stage C) by lia.
          pose proof (HL i E); simpl in *; lia.
   + exists k. intros F B HV. exact (HC F B HV).
Qed.
Theorem stage_wf_uniform_tier C s :
 WfCtx C -> StageWf C s ->
 exists k, forall F B, ValidStageVal C F B -> ord_tier (eval_stage F B s) < k.
Proof.
 intros HW Hs. destruct (wfctx_stage_tier_bound C HW) as [k HC].
 exists (Nat.max k (stage_constant_bound s)). intros F B HV. eapply stage_wf_eval_tier_bound; eauto.
Qed.

Definition literal_limit k := mkStage (Ordinal k) 0.
Lemma literal_limit_wf C k : StageWf C (literal_limit k).
Proof. split; [reflexivity|exact I]. Qed.
Theorem stage_wf_uniform_limit C s :
 WfCtx C -> StageWf C s -> exists k, StageLt C s (literal_limit k).
Proof.
 intros HW Hs. destruct (stage_wf_uniform_tier C s HW Hs) as [k HK].
 exists k; split; [exact Hs|split; [apply literal_limit_wf|]].
 intros F B HV. specialize (HK F B HV). unfold ord_lt,ord_le,ord_add.
 left. cbn [literal_limit eval_stage ord_lim ord_add ord_tier base offset]. exact HK.
Qed.

