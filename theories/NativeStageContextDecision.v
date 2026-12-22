(** Decidability of context wellformedness for stage-only declarations. *)
From Stdlib Require Import List Arith Lia Bool ZArith.
From VTape Require Import AlgebraicKernel NativeStageDecision NativeStageValuation.
Import ListNotations Algebraic.
Local Open Scope nat_scope.

Definition stage_only_ctx F sf L tf : Context :=
 mkContext (mkLayer F sf L) (mkLayer [] tf []).
Fixpoint stage_free_ok (F : list (D*StageDecl)) (sf : D) : bool :=
 match F with
 | []=>true
 | (x,d)::rest => Z.ltb 0 (d_diff sf x) &&
      stage_free_ok rest x &&
      native_inhabitedb (stage_only_ctx rest x [] d0) d
 end.
Fixpoint stage_local_ok F sf (L : list StageDecl) : bool :=
 match L with
 | []=>stage_free_ok F sf
 | d::rest=>stage_local_ok F sf rest &&
              native_inhabitedb (stage_only_ctx F sf rest d0) d
 end.
Lemma stage_only_inhabited_irrel C C' d :
 stages C=stages C' -> (Inhabited C d <-> Inhabited C' d).
Proof.
 intros H. unfold Inhabited,StageDeclWf,StageWf,ValidStageVal,depth_stage; now rewrite H.
Qed.
Lemma stage_only_free_pad_amount x sf :
 d_lt x sf -> exists rs, d_shift (d_shift x 1%Z) (Z.of_nat rs)=sf.
Proof.
 destruct x as [x],sf as [sf]; unfold d_lt,d_diff,d_shift; simpl; intro H.
 exists (Z.to_nat (sf-x-1)); f_equal. rewrite Z2Nat.id; lia.
Qed.
Lemma stage_only_cursor_zero x : d_shift x 0%Z=x.
Proof. destruct x; unfold d_shift; simpl; f_equal; lia. Qed.
Lemma stage_free_ok_sound F : forall sf tf,
 stage_free_ok F sf=true -> WfCtx (stage_only_ctx F sf [] tf).
Proof.
 induction F as [|[x d] F IH]; intros sf tf H; [apply ctx_emp|].
 cbn [stage_free_ok] in H; rewrite !andb_true_iff in H; destruct H as [[Hlt HF] Hd].
 apply Z.ltb_lt in Hlt; change (d_lt x sf) in Hlt.
 destruct (stage_only_free_pad_amount _ _ Hlt) as [rs E].
 apply native_inhabitedb_spec in Hd.
 assert (HD : Inhabited (stage_only_ctx F x [] tf) d).
 { apply (proj1 (stage_only_inhabited_irrel _ _ _ eq_refl)); exact Hd. }
 assert (HC : Check (stage_only_ctx F x [] tf) (StageDomain d) (inl (upper d))) by
   (apply check_stg; [apply IH; exact HF|split; auto]).
 pose proof (ctx_free_pad (stage_only_ctx F x [] tf) (StageDomain d) (upper d) rs 0
    (IH x tf HF) eq_refl eq_refl HC) as HW.
 change (WfCtx (stage_only_ctx ((x,d)::F) (d_shift (d_shift x 1%Z) (Z.of_nat rs)) [] (d_shift tf 0%Z))) in HW.
 rewrite E,stage_only_cursor_zero in HW; exact HW.
Qed.
Lemma stage_local_ok_sound F sf L tf :
 stage_local_ok F sf L=true -> WfCtx (stage_only_ctx F sf L tf).
Proof.
 induction L as [|d L IH]; simpl; intro H.
 - now apply stage_free_ok_sound.
 - apply andb_true_iff in H as [HL HD].
   apply native_inhabitedb_spec in HD.
   assert (HD' : Inhabited (stage_only_ctx F sf L tf) d).
   { apply (proj1 (stage_only_inhabited_irrel _ _ _ eq_refl)); exact HD. }
   exact (ctx_local (stage_only_ctx F sf L tf) (StageDomain d) (upper d) (IH HL)
     (check_stg _ d (inl (upper d)) (IH HL) (conj eq_refl HD'))).
Qed.
Lemma stage_only_complete C :
 WfCtx C -> free_decls (terms C)=[] -> local_decls (terms C)=[] ->
 stage_local_ok (free_decls (stages C)) (next_free (stages C)) (local_decls (stages C))=true.
Proof.
 intro HW; induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True);
   try exact I; intros HF HL.
 - reflexivity.
 - destruct d as [d|A]; [|discriminate].
   assert (E : local_decls (stages C)=[]) by (unfold depth_stage in e; now apply length_zero_iff_nil in e).
   specialize (IHHW HF HL). rewrite E in IHHW; cbn [stage_local_ok] in IHHW.
   cbn [pad_ctx push_free pad_layer append_free stages free_decls next_free local_decls] in *.
   rewrite E; cbn [stage_local_ok stage_free_ok].
   rewrite !andb_true_iff; split; [split|].
   + apply Z.ltb_lt, d_lt_next_native.
   + exact IHHW.
   + apply native_inhabitedb_spec.
     assert (Es : stages C = stages (stage_only_ctx (free_decls (stages C)) (next_free (stages C)) [] d0)).
     { destruct C as [[sf sc sl] ts]; cbn in E; subst sl; reflexivity. }
     apply (proj1 (stage_only_inhabited_irrel C _ d Es)); eapply checked_stage_inhabited; exact c.
 - destruct d as [d|A]; [|discriminate].
   cbn [push_local append_local map_local stages free_decls next_free local_decls terms] in *.
   apply andb_true_iff; split.
   + apply IHHW; [exact HF|]. destruct (local_decls (terms C)); [reflexivity|discriminate].
   + apply native_inhabitedb_spec.
     assert (Es : stages C = stages (stage_only_ctx (free_decls (stages C)) (next_free (stages C)) (local_decls (stages C)) d0)).
     { destruct C as [[] ts]; reflexivity. }
     apply (proj1 (stage_only_inhabited_irrel C _ d Es)); eapply checked_stage_inhabited; exact c.
Qed.
Theorem stage_only_ctx_spec F sf L tf :
 stage_local_ok F sf L=true <-> WfCtx (stage_only_ctx F sf L tf).
Proof.
 split; [apply stage_local_ok_sound|].
 intro HW; exact (stage_only_complete _ HW eq_refl eq_refl).
Qed.
Definition native_stage_only_wf_dec F sf L tf :
 {WfCtx (stage_only_ctx F sf L tf)}+{~WfCtx (stage_only_ctx F sf L tf)} :=
 decide_bool _ _ (stage_only_ctx_spec F sf L tf).
Print Assumptions native_stage_only_wf_dec.

