(** * Subject reduction for genuine contractions. The only explicit inputs
    are type validity, dependent typed substitution, and local context
    conversion. All beta/peel, annotation, argument and seal cases are handled. *)
From Stdlib Require Import List Arith Lia Bool.
From VTape Require Import AlgebraicKernel NativeStrictReduction NativeStrongNormalization NativeCanonicity NativeCanonicityShapes NativePiInversion NativeTypingScope NativeStageValuation NativeTypeValidity NativeCumulativity NativeContextConversion NativeCoherence NativeLocalInstantiation NativeOpenSubCongruence Canonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition NativeTypedSubstitution :=
 forall C d P M T M' T',
 Check C d (inr P) -> HasType (push_local d C) M T ->
 sub (domain_axis d) P 0 M=Some M' ->
 sub (domain_axis d) P 0 T=Some T' -> HasType C M' T'.
Definition NativeLocalContextConversion :=
 forall C C' M T, LocalChange C C' -> HasType C M T -> HasType C' M T.
Definition NativeContractSR :=
 forall C M T, HasType C M T -> forall N, Contract1 M N -> HasType C N T.

Lemma contract_stage_impossible s N : ~ Contract1 (stage s) N.
Proof.
 intros H; inversion H; subst; match goal with
 | E : ?c |>> ?m = stage _ |- _ => destruct m; discriminate
 | E : stage _ = ?c |>> ?m |- _ => destruct m; discriminate
 end.
Qed.
Lemma contract_leaf_impossible h N : ~ Contract1 (Node [] h) N.
Proof.
 intros H; inversion H; subst; match goal with
 | E : ?c |>> ?m = Node [] _ |- _ => destruct m; discriminate
 | E : Node [] _ = ?c |>> ?m |- _ => destruct m; discriminate
 end.
Qed.
Lemma stage_list_contract_impossible ss ys : ~ ListContract (map stage ss) ys.
Proof.
 revert ys; induction ss as [|s ss IH]; intros ys H; [inversion H|].
 apply list_contract_cons_inv in H as [[q [H _]]|[zs [H _]]].
 - eapply contract_stage_impossible; eauto.
 - eapply IH; eauto.
Qed.
Lemma singleton_list_contract A ys : ListContract [A] ys ->
 exists A', Contract1 A A' /\ ys=[A'].
Proof.
 intro H. apply list_contract_cons_inv in H as [[q [H ->]]|[zs [H _]]]; [eauto|inversion H].
Qed.

Lemma contract_domain_inv d r M N :
 Contract1 (domain_cell r d |>> M) N ->
 (exists M', Contract1 M M' /\ N=domain_cell r d |>> M') \/
 (exists A A', d=TermDomain A /\ Contract1 A A' /\ N=domain_cell r (TermDomain A') |>> M).
Proof.
 destruct d as [[lim up lows]|A]; cbn [domain_cell cell_stage cell_term].
 - intro H. apply positive_contract_inv in H.
   destruct H as [[M' [HM E]]|[ys [Hys _]]]; [left; eauto|].
   exfalso; eapply stage_list_contract_impossible; exact Hys.
 - intro H; apply positive_contract_inv in H.
   destruct H as [[M' [HM E]]|[ys [Hys E]]]; [left; eauto|].
   right. destruct (singleton_list_contract _ _ Hys) as [A' [HA ->]]. exists A,A'; auto.
Qed.
Lemma contract_raw_conv M N : raw_wf M -> Contract1 M N -> Conv M N.
Proof.
 intros HM HC. pose proof (contract1_raw_sound _ _ HM HC) as HS.
 pose proof (native_step_preserves_raw _ _ HS HM) as HN.
 split; [exact HM|split; [exact HN|]].
 exists N; split; [exact HN|split; [eapply steps_next; [exact HS|constructor]|constructor]].
Qed.
Lemma check_term_inl_typed C A s : Check C (TermDomain A) (inl s) -> HasType C A (univ s).
Proof. intro H; inversion H; subst; assumption. Qed.
Lemma check_term_inr_typed C A P : Check C (TermDomain A) (inr P) -> HasType C P A.
Proof. intro H; inversion H; subst; assumption. Qed.

Lemma check_scoped_image C d P : Check C d (inr P) -> ScopedImage (domain_axis d) P.
Proof.
 destruct d as [D|A]; intro H.
 - inversion H; subst. match goal with H : StageCheck _ _ _ |- _ => destruct H as [s [-> [[Hs _] _]]] end.
   exists (depth_stage C),0; exact Hs.
 - apply check_term_inr_typed in H. exact (proj1 (native_typing_raw_wf _ _ _ H)).
Qed.
Lemma checked_contract_step C d P Q : Check C d (inr P) -> Contract1 P Q -> Step P Q.
Proof.
 intros HD HS. destruct (check_scoped_image _ _ _ HD) as [m [n Hp]].
 apply (contract1_sound _ _ HS (domain_axis d) (depth4 1 m 1 n)); [intros []; apply Nat.le_refl|exact Hp].
Qed.

Lemma typed_lambda_shape C M T :
 HasType C M T -> forall b xs N, M=mkCell (Positive b Lambda) xs |>> N ->
 exists d, mkCell (Positive b Lambda) xs=domain_cell Lambda d.
Proof.
 intro HT. induction HT using hastype_ind with (P:=fun _ _=>True) (P0:=fun _ _ _ _=>True); try exact I;
 intros b' xs N Eshape.
 - destruct N; discriminate.
 - apply prepend_inj in Eshape as [E1 _]; exists d; now symmetry.
 - apply prepend_inj in Eshape as [E1 _]; destruct d; discriminate.
 - apply prepend_inj in Eshape as [E1 _]; discriminate.
 - apply prepend_inj in Eshape as [E1 _]; discriminate.
 - eauto.
Qed.
Lemma typed_peel_lambda C F T a B :
 HasType C F T -> peel a F=Some B ->
 exists d, domain_axis d=a /\ HasType C (domain_cell Lambda d |>> B) T.
Proof.
 revert a B T; induction F as [h|c F Hargs IH] using tape_ind; intros a B T HT Hpeel; [discriminate|].
 rewrite peel_prepend in Hpeel. destruct c as [sh xs]; destruct sh as [mode|bin r|axis]; cbn [shape] in Hpeel; try discriminate.
 - assert (Hst : structuralb (mkCell (Seal mode) xs |>> F)=true).
   { apply raw_wf_structural. exact (proj1 (native_typing_raw_wf _ _ _ HT)). }
   rewrite structuralb_prepend in Hst. apply andb_true_iff in Hst as [H _]. apply andb_true_iff in H as [Ha _].
   destruct xs; [|discriminate].
   destruct (seal_inversion C mode F T HT) as [A [s [HA [HF HR]]]].
   eapply IH; [|exact Hpeel]. apply HR. eapply native_seal_erasure_typing; [eapply typing_context_wf; exact HT|exact HF].
 - destruct r; try discriminate. destruct (axis_eqb a (binder_axis bin)) eqn:E; try discriminate.
   inversion Hpeel; subst B.
   destruct (typed_lambda_shape C _ _ HT bin xs F eq_refl) as [d Ed].
   exists d. split.
   + destruct d,bin,a; inversion Ed; try discriminate; reflexivity.
   + now rewrite <- Ed.
Qed.

Lemma check_argument_domain_conv C d e P sd :
 DomainConv d e -> Check C d (inl sd) -> Check C e (inr P) -> Check C d (inr P).
Proof.
 destruct d as [D|A],e as [D'|A']; cbn [DomainConv]; try contradiction.
 - intros -> HD HP; exact HP.
 - intros HC HD HP. apply check_tm. eapply ty_cumul.
   + exact (check_term_inr_typed _ _ _ HP).
   + left; now apply native_conv_sym.
   + exact (check_term_inl_typed _ _ _ HD).
Qed.

Lemma beta_result_typing (valid : NativeTypeValidity) (subst_typing : NativeTypedSubstitution)
 C d P M B B' N :
 HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
 sub (domain_axis d) P 0 B=Some B' ->
 (exists body, peel (domain_axis d) M=Some body /\ sub (domain_axis d) P 0 body=Some N) ->
 HasType C N B'.
Proof.
 intros HM HP Hsub [body [Hpeel Hbody]].
 destruct (typed_peel_lambda C M (domain_cell Pi d |>> B) _ _ HM Hpeel) as [e [Eaxis Hlam]].
 destruct (lambda_intro_proven C e body _ Hlam) as [A [sd [sc [HD [HA [Hbodyty Hconv]]]]]].
 destruct (pi_conv_injective _ _ _ _ Hconv) as [Hdom Hcod].
 pose proof (check_argument_domain_conv C e d P sd Hdom HD HP) as HP'.
 pose proof (check_scoped_image C d P HP) as HscopeP.
 destruct (native_sub_cutoff_total (domain_axis d) P 0 A (scoped_image_image _ _ HscopeP)
   (raw_wf_structural _ (proj1 Hcod))) as [A' [EA' _]].
 assert (HN : HasType C N A').
 { eapply subst_typing; [exact HP'|exact Hbodyty|now rewrite Eaxis|now rewrite Eaxis]. }
 assert (HC : Conv A' B') by (eapply open_sub_conv_general; eauto).
 destruct (valid _ _ _ (h_elim C d P M B B' HM HP Hsub)) as [s Htype].
 eapply ty_cumul; [exact HN|left; exact HC|exact Htype].
Qed.

Definition CheckContractSR C d q :=
 match q with
 | inl s => match d with
            | StageDomain _ => True
            | TermDomain A => forall A', Contract1 A A' -> Check C (TermDomain A') (inl s)
            end
 | inr P => forall P', Contract1 P P' -> Check C d (inr P')
 end.

Lemma check_domain_contract_conv C A A' s :
 Check C (TermDomain A) (inl s) -> Contract1 A A' -> Conv A A'.
Proof.
 intros HD HA. eapply contract_raw_conv; [exact (proj1 (native_typing_raw_wf _ _ _ (check_term_inl_typed _ _ _ HD)))|exact HA].
Qed.
Lemma pi_annotation_contract A A' B :
 Contract1 A A' ->
 Contract1 (domain_cell Pi (TermDomain A) |>> B) (domain_cell Pi (TermDomain A') |>> B).
Proof. exact (contract1_arg (Positive Trm Pi) [] [] A A' B). Qed.

Theorem native_contract_sr_mutual
 (valid : NativeTypeValidity)
 (subst_typing : NativeTypedSubstitution)
 (cconv : NativeLocalContextConversion) :
 (forall C, WfCtx C -> True) /\
 (forall C d q, Check C d q -> CheckContractSR C d q) /\
 NativeContractSR.
Proof.
 unfold NativeContractSR. apply (typing_ind (fun _ _=>True) (fun C d q _=>CheckContractSR C d q) (fun C M T _=>forall N, Contract1 M N -> HasType C N T)).
 - intros; exact I.
 - intros; exact I.
 - intros; exact I.
 - intros C D q HC IH Hs. destruct q as [s|P]; [exact I|].
   intros Q HC'. destruct Hs as [s [-> _]]. exfalso; eapply contract_stage_impossible; eauto.
 - intros C A q HT IH. destruct q as [s|P].
   + intros A' HC. apply check_tm. eapply IH; eauto.
   + intros P' HC. apply check_tm. eapply IH; eauto.
 - intros C hd T HC IH HH N HS. exfalso; eapply contract_leaf_impossible; eauto.
 - intros C d M B sd sc HD IHD HB IHB HM IHM N HC.
   destruct (contract_domain_inv d Lambda M N HC) as [[M' [HMstep ->]]|[A [A' [Ed [HAstep ->]]]]].
   + eapply h_lam; eauto.
   + subst d.
     assert (HD' : Check C (TermDomain A') (inl sd)) by (apply IHD; exact HAstep).
     pose proof (check_domain_contract_conv C A A' sd HD HAstep) as HConv.
     pose proof (change_base C A A' sd sd HD HD' HConv) as Hchange.
     assert (Hlam' : HasType C (domain_cell Lambda (TermDomain A') |>> M) (domain_cell Pi (TermDomain A') |>> B)).
     { eapply h_lam; [exact HD'|eapply cconv; eauto|eapply cconv; eauto]. }
     pose proof (h_lam C (TermDomain A) M B sd sc HD HB HM) as Hlam.
     destruct (valid _ _ _ Hlam) as [s Htype].
     assert (Hraw : raw_wf (domain_cell Pi (TermDomain A) |>> B)) by exact (proj2 (native_typing_raw_wf _ _ _ Hlam)).
     assert (HpiConv : Conv (domain_cell Pi (TermDomain A') |>> B) (domain_cell Pi (TermDomain A) |>> B)).
     { apply native_conv_sym. eapply contract_raw_conv; [exact Hraw|apply pi_annotation_contract; exact HAstep]. }
     eapply ty_cumul; [exact Hlam'|left; exact HpiConv|exact Htype].
 - intros C d B sd s HD IHD Hle HB IHB N HC.
   destruct (contract_domain_inv d Pi B N HC) as [[B' [HBstep ->]]|[A [A' [Ed [HAstep ->]]]]].
   + eapply h_pi; eauto.
   + subst d.
     assert (HD' : Check C (TermDomain A') (inl sd)) by (apply IHD; exact HAstep).
     pose proof (check_domain_contract_conv C A A' sd HD HAstep) as HConv.
     pose proof (change_base C A A' sd sd HD HD' HConv) as Hchange.
     eapply h_pi; [exact HD'|exact Hle|eapply cconv; eauto].
 - intros C d P M B B' HM IHM HD IHD Hsub N HC.
   destruct (app_contract_inv (domain_axis d) P M N HC) as [[body [Hpeel Hred]]|[[M' [HMstep ->]]|[P' [HPstep ->]]]].
   + eapply beta_result_typing; eauto.
   + eapply h_elim; eauto.
   + assert (HD' : Check C d (inr P')) by (apply IHD; exact HPstep).
     pose proof (check_scoped_image _ _ _ HD) as HscopeP.
     pose proof (check_scoped_image _ _ _ HD') as HscopeP'.
     pose proof (checked_contract_step _ _ _ _ HD HPstep) as Hstep.
     pose proof (proj1 (raw_pi_parts d B (proj2 (native_typing_raw_wf _ _ _ HM)))) as HRB.
     destruct (native_sub_cutoff_total (domain_axis d) P' 0 B (scoped_image_image _ _ HscopeP') (raw_wf_structural _ HRB)) as [B'' [Hsub' _]].
     assert (Happ' : HasType C (cell_apply (domain_axis d) P' |>> M) B'').
     { eapply h_elim; eauto. }
     pose proof (h_elim C d P M B B' HM HD Hsub) as Happ.
     destruct (valid _ _ _ Happ) as [s Htype].
     assert (HC' : Conv B'' B').
     { apply native_conv_sym. exact (open_sub_arg_step_conv (domain_axis d) P P' 0 B B' B'' HscopeP HscopeP' Hstep HRB Hsub Hsub'). }
     eapply ty_cumul; [exact Happ'|left; exact HC'|exact Htype].
 - intros C mode E T s HC IH HT IHT HE IHE N HS.
   destruct (seal_contract_inv mode E N HS) as [->|[E' [Hstep ->]]].
   + eapply native_seal_erasure_typing; eauto.
   + eapply h_seal; eauto.
 - intros C M A B s HM IHM HC HB IHB N Hstep.
   eapply ty_cumul; eauto.
Qed.

Theorem native_contract_subject_reduction
 (valid : NativeTypeValidity)
 (subst_typing : NativeTypedSubstitution)
 (cconv : NativeLocalContextConversion) : NativeContractSR.
Proof. exact (proj2 (proj2 (native_contract_sr_mutual valid subst_typing cconv))). Qed.
Theorem native_direct_subject_reduction
 (valid : NativeTypeValidity)
 (subst_typing : NativeTypedSubstitution)
 (cconv : NativeLocalContextConversion) C M T N :
 HasType C M T -> DirectContract M N -> HasType C N T.
Proof.
 intros HT HS. eapply native_contract_subject_reduction; [exact valid|exact subst_typing|exact cconv|exact HT|now apply direct_sound].
Qed.
Theorem native_parallel_subject_reduction
 (valid : NativeTypeValidity)
 (subst_typing : NativeTypedSubstitution)
 (cconv : NativeLocalContextConversion) C M T N :
 HasType C M T -> Step M N -> HasType C N T.
Proof.
 intros HT HS. apply parallel_sequentializes in HS. induction HS; [exact HT|].
 apply IHHS. eapply native_contract_subject_reduction; eauto.
Qed.
Theorem native_steps_subject_reduction
 (valid : NativeTypeValidity)
 (subst_typing : NativeTypedSubstitution)
 (cconv : NativeLocalContextConversion) C M T N :
 HasType C M T -> Steps M N -> HasType C N T.
Proof.
 intros HT HS. induction HS; [exact HT|].
 apply IHHS. eapply native_parallel_subject_reduction; eauto.
Qed.

From VTape Require Import NativeLookupValidity NativeTermWeakening NativeLocalInstantiation.
Lemma native_substitution_type_validity (subst_typing : NativeTypedSubstitution) : NativeTypeSubstValidity.
Proof.
 intros C d P B s B' HP HB Hsub. destruct d as [D|A].
 - assert (E : exists p, P=stage p).
   { inversion HP; subst. match goal with H : StageCheck _ _ _ |- _ => destruct H as [p [-> _]]; exists p; reflexivity end. }
   destruct E as [p ->]. exists (inst_stage p s).
   eapply subst_typing; [exact HP|exact HB|exact Hsub|apply sub_universe_inst].
 - exists s. eapply subst_typing; [exact HP|exact HB|exact Hsub|reflexivity].
Qed.
Theorem native_type_validity_from_substitution (subst_typing : NativeTypedSubstitution) : NativeTypeValidity.
Proof.
 apply native_type_validity.
 - exact (lookup_validity native_stage_weakening_here).
 - exact (native_substitution_type_validity subst_typing).
 - intros C mode T s HW HT. eapply native_seal_erasure_typing; eauto.
Qed.
Theorem native_contract_sr_from_substitution (subst_typing : NativeTypedSubstitution) : NativeContractSR.
Proof.
 apply native_contract_subject_reduction.
 - exact (native_type_validity_from_substitution subst_typing).
 - exact subst_typing.
 - exact native_context_conversion_proven.
Qed.
Theorem native_parallel_sr_from_substitution (subst_typing : NativeTypedSubstitution)
 C M T N : HasType C M T -> Step M N -> HasType C N T.
Proof.
 apply native_parallel_subject_reduction.
 - exact (native_type_validity_from_substitution subst_typing).
 - exact subst_typing.
 - exact native_context_conversion_proven.
Qed.
Theorem native_steps_sr_from_substitution (subst_typing : NativeTypedSubstitution)
 C M T N : HasType C M T -> Steps M N -> HasType C N T.
Proof.
 apply native_steps_subject_reduction.
 - exact (native_type_validity_from_substitution subst_typing).
 - exact subst_typing.
 - exact native_context_conversion_proven.
Qed.


(** The actual typed substitutions on both axes discharge the abstract
    substitution interface before any normalization/canonicity theorem. *)
From VTape Require Import NativeTermSubstitutionTyped NativeStageSubstitutionTyped.
Theorem native_typed_substitution_proven : NativeTypedSubstitution.
Proof.
 intros C d P M T U V HA HT EU EV; destruct d as [D|A].
 - inversion HA as [C' d q HW Hcheck|]; subst.
   cbn [StageCheck] in Hcheck. destruct Hcheck as [s [-> Hin]].
   exact (native_typed_stage_substitution C D s M T U V HW Hin HT EU EV).
 - inversion HA; subst. eapply native_typed_term_substitution_unconditional; eauto.
Qed.
