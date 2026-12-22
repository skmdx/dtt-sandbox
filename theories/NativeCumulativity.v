From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeCanonicity NativeCanonicityShapes NativeTypingScopeTransfer
 NativeTypingInversion NativeSNInterpretation.
Import Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma ord_le_trans_stage a b c : ord_le a b -> ord_le b c -> ord_le a c.
Proof. destruct a,b,c; unfold ord_le; simpl; lia. Qed.
Lemma stage_le_trans_native C s t u : StageLe C s t -> StageLe C t u -> StageLe C s u.
Proof.
 intros [Hs [Ht H1]] [_ [Hu H2]]; split; [exact Hs|split; [exact Hu|]].
 intros F B HV. eapply ord_le_trans_stage; [apply H1|apply H2]; exact HV.
Qed.
Lemma conv_univ_inj_native s t : Conv (univ s) (univ t) -> s=t.
Proof.
 intros [_ [_ [W [_ [HS HT]]]]]. apply steps_universe in HS,HT.
 rewrite HS in HT. unfold univ in HT; congruence.
Qed.
Theorem cumul_trans_native C A B T : Cumul C A B -> Cumul C B T -> Cumul C A T.
Proof.
 intros [HC|[s [t [HA [Hle HB]]]]] [HD|[u [v [HB' [Hle' HT]]]]].
 - left; eapply sn_conv_trans; eauto.
 - right; exists u,v; split; [eapply sn_conv_trans; eauto|auto].
 - right; exists s,t; split; [exact HA|split; [exact Hle|eapply sn_conv_trans; eauto]].
 - assert (E : t=u).
   { apply conv_univ_inj_native. eapply sn_conv_trans; [|exact HB'].
     destruct HB as [Hu [HB [W [HW [H1 H2]]]]].
     repeat split; auto. exists W; auto. }
   subst u. right; exists s,v; split; [exact HA|split; [eapply stage_le_trans_native; eauto|exact HT]].
Qed.
Lemma cumul_pi_is_conv C d B T : Cumul C (domain_cell Pi d |>> B) T -> Conv (domain_cell Pi d |>> B) T.
Proof.
 intros [H|[s [t [H _]]]]; [exact H|].
 exfalso; eapply conv_pi_univ; [apply pi_axis_domain|exact H].
Qed.
Lemma lambda_intro_proven C d N T :
 HasType C (domain_cell Lambda d |>> N) T ->
 exists B sd sc, Check C d (inl sd) /\
 HasType (push_local d C) B (univ sc) /\ HasType (push_local d C) N B /\
 Conv (domain_cell Pi d |>> B) T.
Proof.
 intros H. eapply (typed_lambda_intro native_typing_raw_wf sn_conv_trans); [exact H|reflexivity].
Qed.

Definition Retype C A T := forall M, HasType C M A -> HasType C M T.
Lemma retype_cumul C A B s : Cumul C A B -> HasType C B (univ s) -> Retype C A B.
Proof. intros HC HT M HM; eapply ty_cumul; eauto. Qed.
Lemma retype_trans C A B T : Retype C A B -> Retype C B T -> Retype C A T.
Proof. firstorder. Qed.

Lemma typed_seal_inversion C M T :
 HasType C M T -> forall mode N, M=cell_seal mode |>> N ->
 exists A s, HasType (project_ctx (Seal mode) C) A (univ s) /\
 HasType (project_ctx (Seal mode) C) N A /\ Retype C A T.
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros mode' N Eseal.
 - destruct N; discriminate.
 - apply prepend_inj in Eseal as [Ec _]; destruct d; discriminate.
 - apply prepend_inj in Eseal as [Ec _]; destruct d; discriminate.
 - apply prepend_inj in Eseal as [Ec _]; discriminate.
 - apply prepend_inj in Eseal as [Ec Em]. inversion Ec; subst. exists T,s; split; [exact H|split; [exact H0|exact (fun M HM=>HM)]]. 
 - destruct (IHHasType1 mode' N Eseal) as [A0 [s0 [HA0 [HN HA]]]].
   exists A0,s0; split; [exact HA0|split; [exact HN|]].
   eapply retype_trans; [exact HA|eapply retype_cumul; eauto].
Qed.
Lemma seal_inversion C mode N T :
 HasType C (cell_seal mode |>> N) T ->
 exists A s, HasType (project_ctx (Seal mode) C) A (univ s) /\
 HasType (project_ctx (Seal mode) C) N A /\ Retype C A T.
Proof. intros H; eapply typed_seal_inversion; [exact H|reflexivity]. Qed.

Lemma typed_apply_inversion C M T :
 HasType C M T -> forall a P F, M=cell_apply a P |>> F ->
 exists d B B', domain_axis d=a /\ HasType C F (domain_cell Pi d |>> B) /\
 Check C d (inr P) /\ sub a P 0 B=Some B' /\ Retype C B' T.
Proof.
 intro H. induction H using hastype_ind with
 (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros a' Pnew Fnew Eapp.
 - destruct Fnew; discriminate.
 - apply prepend_inj in Eapp as [Ec _]; destruct d; discriminate.
 - apply prepend_inj in Eapp as [Ec _]; destruct d; discriminate.
 - apply prepend_inj in Eapp as [Ec Em]. inversion Ec; subst.
   exists d,B,B'. repeat split; auto. exact (fun M H => H).
 - apply prepend_inj in Eapp as [Ec _]; discriminate.
 - destruct (IHHasType1 a' Pnew Fnew Eapp) as [d [B0 [R [Ea [HF [HP [HE HR]]]]]]].
   exists d,B0,R; repeat split; auto.
   eapply retype_trans; [exact HR|eapply retype_cumul; eauto].
Qed.
Lemma apply_inversion C a P F T :
 HasType C (cell_apply a P |>> F) T ->
 exists d B B', domain_axis d=a /\ HasType C F (domain_cell Pi d |>> B) /\
 Check C d (inr P) /\ sub a P 0 B=Some B' /\ Retype C B' T.
Proof. intros H; eapply typed_apply_inversion; [exact H|reflexivity]. Qed.

