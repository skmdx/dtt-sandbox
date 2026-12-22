From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import AlgebraicKernel NativeStageValuation NativeContextEmbedding NativeContextProjection
 NativeTermWeakening NativeTypingScope NativeSemanticEnvironmentPush NativeTypeValidity.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Lemma emb_free_pad C d rs rt : ContextEmbedding C (pad_ctx rs rt (push_free d C)).
Proof.
 destruct d as [D|A]; constructor; cbn [pad_ctx push_free pad_layer append_free stages terms local_decls free_decls next_free];
 try solve [intros; assumption|unfold depth_stage; simpl; lia].
 - intros x d Hlt Hlook. split.
   + apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 Hlt).
   + change ((if d_eqb x (next_free (stages C)) then Some D else lookup_free (free_decls (stages C)) x)=Some d).
     now rewrite (d_eqb_false_lt_native _ _ Hlt).
 - intros x A Hlt Hlook. split; [now apply d_lt_shift_native|exact Hlook].
 - intros x d Hlt Hlook. split; [now apply d_lt_shift_native|exact Hlook].
 - intros x T Hlt Hlook. split.
   + apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 Hlt).
   + change ((if d_eqb x (next_free (terms C)) then Some A else lookup_free (free_decls (terms C)) x)=Some T).
     now rewrite (d_eqb_false_lt_native _ _ Hlt).
Qed.

Lemma wfctx_term_free_keys C : WfCtx C ->
 forall x A, lookup_free (free_decls (terms C)) x=Some A -> d_lt x (next_free (terms C)).
Proof.
 intro HW. induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I;
 intros x T HL.
 - discriminate.
 - destruct d as [D|A].
   + change (lookup_free (free_decls (terms C)) x=Some T) in HL.
     change (d_lt x (d_shift (next_free (terms C)) (Z.of_nat rt))).
     apply d_lt_shift_native. eapply IHHW; exact HL.
   + change ((if d_eqb x (next_free (terms C)) then Some A else lookup_free (free_decls (terms C)) x)=Some T) in HL.
     destruct (d_eqb x (next_free (terms C))) eqn:E.
     * apply d_eqb_true_native in E; subst x. apply d_lt_next_native.
     * apply d_lt_shift_native. exact (d_lt_shift_native _ _ 1 (IHHW x T HL)).
 - destruct d; eapply IHHW; exact HL.
Qed.

Lemma check_term_inl_type C A s : Check C (TermDomain A) (inl s) -> HasType C A (univ s).
Proof. intro H; inversion H; subst; assumption. Qed.

Lemma free_lookup_validity_freectx C :
 WfCtx C -> depth_stage C=0 -> depth_term C=0 ->
 forall x A, lookup_free (free_decls (terms C)) x=Some A ->
 exists s, HasType C A (univ s).
Proof.
 intro HW. induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I;
 intros Hzs Hzt x T HL.
 - discriminate.
 - assert (HW' : WfCtx (pad_ctx rs rt (push_free d C))) by (eapply ctx_free_pad; eauto).
   pose proof (emb_free_pad C d rs rt) as HE.
   destruct d as [D|A].
   + change (lookup_free (free_decls (terms C)) x=Some T) in HL.
     destruct (IHHW e e0 x T HL) as [u HU].
     exists u; eapply native_embedding_typing; eauto.
   + change ((if d_eqb x (next_free (terms C)) then Some A else lookup_free (free_decls (terms C)) x)=Some T) in HL.
     destruct (d_eqb x (next_free (terms C))) eqn:E.
     * inversion HL; subst T. exists s. eapply native_embedding_typing; [eapply check_term_inl_type; exact c|exact HE|exact HW'].
     * destruct (IHHW e e0 x T HL) as [u HU]. exists u; eapply native_embedding_typing; eauto.
 - destruct d.
   + change (S (depth_stage C)=0) in Hzs; discriminate.
   + change (S (depth_term C)=0) in Hzt; discriminate.
Qed.

Theorem free_lookup_validity C x T :
 WfCtx C -> lookup_free (free_decls (terms C)) x=Some T ->
 exists s, HasType C T (univ s).
Proof.
 intros HW HL. set (mode:=Some (false,true)).
 pose proof (native_project_wf C HW mode) as HW'.
 assert (Hs : depth_stage (project_ctx (Seal mode) C)=0) by reflexivity.
 assert (Ht : depth_term (project_ctx (Seal mode) C)=0) by reflexivity.
 assert (HL' : lookup_free (free_decls (terms (project_ctx (Seal mode) C))) x=Some T) by exact HL.
 destruct (free_lookup_validity_freectx _ HW' Hs Ht x T HL') as [s HT].
 exists s; eapply native_embedding_typing; [exact HT|apply project_embedding|exact HW].
Qed.

Definition StageWeakeningHereLaw :=
 forall C M T d s, HasType C M T -> Check C (StageDomain d) (inl s) ->
 HasType (push_local (StageDomain d) C) (lift Stage 1 0 M) (lift Stage 1 0 T).
Theorem local_lookup_validity (stageweak : StageWeakeningHereLaw) C :
 WfCtx C -> forall i A, lookup_local (lift Term 1 0) (local_decls (terms C)) i=Some A ->
 exists s, HasType C A (univ s).
Proof.
 intro HW. induction HW using wfctx_ind with (P0:=fun _ _ _ _=>True) (P1:=fun _ _ _ _=>True); try exact I;
 intros i T HL.
 - destruct i; discriminate.
 - pose proof (lookup_local_bound _ _ _ _ HL) as Hlen.
   change (i < depth_term (pad_ctx rs rt (push_free d C))) in Hlen.
   destruct d; change (i < depth_term C) in Hlen; lia.
 - destruct d as [D|A].
   + change (lookup_local (lift Term 1 0) (map (lift Stage 1 0) (local_decls (terms C))) i=Some T) in HL.
     rewrite lookup_local_stage_lift in HL.
     destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [A|] eqn:E; [|discriminate].
     inversion HL; subst T. destruct (IHHW i A E) as [u HU].
     exists (lift_stage 1 0 u). change (HasType (push_local (StageDomain D) C) (lift Stage 1 0 A) (lift Stage 1 0 (univ u))).
     eapply stageweak; eauto.
   + destruct i as [|i].
     * change (Some (lift Term 1 0 A)=Some T) in HL. inversion HL; subst T.
       exists s. change (HasType (push_local (TermDomain A) C) (lift Term 1 0 A) (lift Term 1 0 (univ s))).
       apply native_term_weakening_here with (s:=s); [eapply check_term_inl_type; exact c|exact c].
     * change (option_map (lift Term 1 0) (lookup_local (lift Term 1 0) (local_decls (terms C)) i)=Some T) in HL.
       destruct (lookup_local (lift Term 1 0) (local_decls (terms C)) i) as [B|] eqn:E; [|discriminate].
       inversion HL; subst T. destruct (IHHW i B E) as [u HU].
       exists u. change (HasType (push_local (TermDomain A) C) (lift Term 1 0 B) (lift Term 1 0 (univ u))).
       eapply native_term_weakening_here; eauto.
Qed.
Theorem lookup_validity (stageweak : StageWeakeningHereLaw) : NativeLookupValidity.
Proof.
 intros C [x|i] T HW HH.
 - destruct HH as [_ HL]. eapply free_lookup_validity; eauto.
 - eapply local_lookup_validity; eauto.
Qed.

