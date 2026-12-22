(** Conversion is constructively decidable for strongly normalizing well-scoped terms. *)
From Stdlib Require Import List Arith Bool ZArith.
From VTape Require Import AlgebraicKernel NativeSNFull NativeSNRules NativeSNInterpretation
  NativeStrictReduction NativeContractEnumeration NativeTypingScopeTransfer
  NativeCanonicityScope NativeSemanticElimination Canonicity.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Definition coord_eq_dec : forall a b : Coord, {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
Definition shape_eq_dec : forall a b : Shape, {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
Definition dec_bool {A} (d : {A} + {~ A}) := if d then true else false.
Lemma dec_bool_spec P (d : {P}+{~P}) : dec_bool d = true <-> P.
Proof. destruct d; simpl; intuition discriminate. Qed.
Fixpoint native_list_eqb {A} (f : A -> A -> bool) (xs ys : list A) : bool :=
  match xs,ys with
  | [],[] => true
  | x::xs,y::ys => f x y && native_list_eqb f xs ys
  | _,_ => false
  end.

Fixpoint native_tm_eqb (M N : tm) : bool :=
  match M,N with
  | Node cs h, Node ds k =>
    dec_bool (coord_eq_dec h k) &&
    (fix go_cells (cs ds : list (Cell tm)) : bool :=
      match cs,ds with
      | [],[] => true
      | mkCell sh xs::rest, mkCell th ys::tail =>
          dec_bool (shape_eq_dec sh th) &&
          (fix go_args (xs ys : list tm) : bool :=
            match xs,ys with
            | [],[] => true
            | p::ps,q::qs => native_tm_eqb p q && go_args ps qs
            | _,_ => false
            end) xs ys && go_cells rest tail
      | _,_ => false
      end) cs ds
  end.
Lemma native_tm_eqb_prepend c d M N :
  native_tm_eqb (c |>> M) (d |>> N) =
  (dec_bool (shape_eq_dec (shape c) (shape d)) &&
   native_list_eqb native_tm_eqb (args c) (args d) &&
   native_tm_eqb M N).
Proof.
  destruct c as [sh xs], d as [th ys], M as [cs h], N as [ds k].
  cbn [prepend native_tm_eqb shape args].
  assert (E : forall xs ys,
      (fix go_args (xs ys : list tm) : bool :=
            match xs,ys with
            | [],[] => true
            | p::ps,q::qs => native_tm_eqb p q && go_args ps qs
            | _,_ => false
            end) xs ys = native_list_eqb native_tm_eqb xs ys).
  { intros ps; induction ps as [|p ps IH]; intros qs; destruct qs; simpl; try reflexivity. now rewrite IH. }
  rewrite E; repeat rewrite andb_assoc.
  destruct (dec_bool (coord_eq_dec h k)), (dec_bool (shape_eq_dec sh th)),
    (native_list_eqb native_tm_eqb xs ys); reflexivity.
Qed.
Lemma native_list_eqb_spec xs :
  Forall (fun M => forall N, native_tm_eqb M N = true <-> M = N) xs ->
  forall ys, native_list_eqb native_tm_eqb xs ys = true <-> xs = ys.
Proof.
  intro H; induction H; intros ys; destruct ys; simpl; try solve [intuition discriminate].
  rewrite andb_true_iff, H, IHForall. split; [intros [-> ->]; reflexivity|intro E; inversion E; auto].
Qed.
Theorem native_tm_eqb_spec M : forall N, native_tm_eqb M N = true <-> M=N.
Proof.
  induction M as [h|c M IHargs IHM] using tape_ind; intros [ds k]; destruct ds as [|d ds].
  - cbn [native_tm_eqb]. rewrite andb_true_r, dec_bool_spec. split; [intro E; subst; reflexivity|intro E; now inversion E].
  - cbn [native_tm_eqb]. rewrite andb_false_r; intuition discriminate.
  - destruct c, M; cbn [native_tm_eqb prepend]. rewrite andb_false_r; intuition discriminate.
  - change (native_tm_eqb (c |>> M) (d |>> Node ds k) = true <-> c |>> M = d |>> Node ds k).
    rewrite native_tm_eqb_prepend, !andb_true_iff, dec_bool_spec,
      (native_list_eqb_spec _ IHargs), IHM.
    destruct c as [sh xs],d as [th ys],M as [cs h]; simpl.
    split.
    + intros [[-> ->] E]; inversion E; reflexivity.
    + intro E; inversion E; auto.
Qed.
Definition native_tm_eq_dec (M N : tm) : {M=N}+{M<>N}.
Proof.
  destruct (native_tm_eqb M N) eqn:E.
  - left; now apply native_tm_eqb_spec.
  - right; intro H; apply native_tm_eqb_spec in H; congruence.
Defined.

Fixpoint native_normalize_acc M (H : ContractSN M) {struct H} : {N : tm | ContractSteps M N /\ ContractNormal N}.
Proof.
  destruct H as [X H].
  destruct (contract_successors M) as [|U us] eqn:E.
  - exists M; split; [constructor|].
    intros u Hu; apply contract_successors_complete in Hu; rewrite E in Hu; contradiction.
  - assert (HC : Contract1 M U) by (apply contract_successors_sound; rewrite E; left; reflexivity).
    destruct (native_normalize_acc U (X U HC)) as [N [HS HN]].
    exists N; split; [eapply cs_next; eauto|exact HN].
Defined.

Lemma native_conv_normal_forms M N U V :
  raw_wf M -> raw_wf N ->
  ContractSteps M U -> ContractNormal U -> ContractSteps N V -> ContractNormal V ->
  (Conv M N <-> U=V).
Proof.
  intros HM HN HMU HU HNV HV.
  pose proof (contract_steps_parallel _ _ HM HMU) as HS1.
  pose proof (contract_steps_parallel _ _ HN HNV) as HS2.
  split.
  - intros [_ [_ [w [Hw [HMw HNw]]]]].
    destruct (raw_confluence _ _ _ HM HS1 HMw) as [a [HUa Hwa]].
    apply (contract_normal_steps_identity _ _ HU) in HUa; subst a.
    destruct (raw_confluence _ _ _ HN HS2 HNw) as [a [HVa Hwa']].
    apply (contract_normal_steps_identity _ _ HV) in HVa; subst a.
    destruct (raw_confluence _ _ _ Hw Hwa Hwa') as [a [HUa HVa]].
    apply (contract_normal_steps_identity _ _ HU) in HUa.
    apply (contract_normal_steps_identity _ _ HV) in HVa; congruence.
  - intro E; subst V. repeat split; auto. exists U.
    repeat split; auto. eapply native_raw_steps; eauto.
Qed.
Definition native_conv_dec_sn M N (HM : raw_wf M) (HN : raw_wf N)
    (SM : ContractSN M) (SN : ContractSN N) : {Conv M N}+{~Conv M N}.
Proof.
  destruct (native_normalize_acc M SM) as [U [HMU HU]].
  destruct (native_normalize_acc N SN) as [V [HNV HV]].
  destruct (native_tm_eq_dec U V) as [E|E].
  - left; apply (proj2 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)); exact E.
  - right; intro H; apply E; apply (proj1 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)); exact H.
Defined.
Definition native_typed_conv_dec C D M N A B
    (HM : HasType C M A) (HN : HasType D N B) : {Conv M N}+{~Conv M N}.
Proof.
  apply native_conv_dec_sn.
  - exact (proj1 (native_typing_raw_wf _ _ _ HM)).
  - exact (proj1 (native_typing_raw_wf _ _ _ HN)).
  - exact (native_strong_normalization _ _ _ HM).
  - exact (native_strong_normalization _ _ _ HN).
Defined.
Print Assumptions native_typed_conv_dec.

(** Cumulative comparison needs only a stage-order oracle, rather than a
    type-checking oracle. Stage ordering is independent of term reduction. *)
Lemma native_dec_conv_sym M N : Conv M N -> Conv N M.
Proof. intros [HM [HN [W [HW [H1 H2]]]]]; repeat split; auto; exists W; auto. Qed.
Definition native_as_universe M : option StageExpr :=
  match M with Node [] (StageCoord Universe s) => Some s | _ => None end.
Lemma native_as_universe_exact M s : native_as_universe M = Some s <-> M = univ s.
Proof.
  destruct M as [[|c cs] [[|] t|v]]; simpl; split; try discriminate;
    intro H; inversion H; reflexivity.
Qed.
Lemma native_normalize_univ M U s :
  raw_wf M -> ContractSteps M U -> ContractNormal U ->
  (Conv M (univ s) <-> U = univ s).
Proof.
  intros HM HS HN.
  apply (native_conv_normal_forms M (univ s) U (univ s));
    [exact HM| |exact HS|exact HN|constructor|].
  - destruct s as [[k|[x|i]] off]; try (exists 0,0; reflexivity).
    exists (S i),0; cbn [univ scoped tape_para coord_scoped stage_scoped ref_scoped depth4 base]; apply Nat.ltb_lt; auto.
  - exact (universe_contract_normal s).
Qed.
Definition native_cumul_dec_sn C M N
   (stage_le_dec : forall s t, {StageLe C s t}+{~StageLe C s t})
   (HM : raw_wf M) (HN : raw_wf N)
   (SM : ContractSN M) (SN : ContractSN N) : {Cumul C M N}+{~Cumul C M N}.
Proof.
  destruct (native_normalize_acc M SM) as [U [HMU HU]].
  destruct (native_normalize_acc N SN) as [V [HNV HV]].
  destruct (native_tm_eq_dec U V) as [E|E].
  - left; left; now apply (proj2 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)).
  - destruct (native_as_universe U) as [s|] eqn:EU;
      destruct (native_as_universe V) as [t|] eqn:EV.
    + destruct (stage_le_dec s t) as [HL|HL].
      * left; right; exists s,t; split.
        -- apply (proj2 (native_normalize_univ _ _ _ HM HMU HU)).
           now apply native_as_universe_exact.
        -- split; [exact HL|].
           apply native_dec_conv_sym.
           apply (proj2 (native_normalize_univ _ _ _ HN HNV HV)).
           now apply native_as_universe_exact.
      * right; intros [HC|[s' [t' [HM' [HL' HN']]]]].
        -- apply E; now apply (proj1 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)).
        -- apply HL.
           apply (proj1 (native_normalize_univ _ _ _ HM HMU HU)) in HM'.
           apply native_dec_conv_sym in HN'.
           apply (proj1 (native_normalize_univ _ _ _ HN HNV HV)) in HN'.
           rewrite HM' in EU; rewrite HN' in EV; inversion EU; inversion EV; subst; exact HL'.
    + right; intros [HC|[s' [t' [HM' [HL' HN']]]]].
      * apply E; now apply (proj1 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)).
      * apply native_dec_conv_sym in HN'.
        apply (proj1 (native_normalize_univ _ _ _ HN HNV HV)) in HN'.
        rewrite HN' in EV; discriminate.
    + right; intros [HC|[s' [t' [HM' [HL' HN']]]]].
      * apply E; now apply (proj1 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)).
      * apply (proj1 (native_normalize_univ _ _ _ HM HMU HU)) in HM'.
        rewrite HM' in EU; discriminate.
    + right; intros [HC|[s' [t' [HM' [HL' HN']]]]].
      * apply E; now apply (proj1 (native_conv_normal_forms _ _ _ _ HM HN HMU HU HNV HV)).
      * apply (proj1 (native_normalize_univ _ _ _ HM HMU HU)) in HM'.
        rewrite HM' in EU; discriminate.
Defined.
Definition native_typed_cumul_dec C M N A B
   (stage_le_dec : forall s t, {StageLe C s t}+{~StageLe C s t})
   (HM : HasType C M A) (HN : HasType C N B) : {Cumul C M N}+{~Cumul C M N}.
Proof.
  apply (native_cumul_dec_sn _ _ _ stage_le_dec).
  - exact (proj1 (native_typing_raw_wf _ _ _ HM)).
  - exact (proj1 (native_typing_raw_wf _ _ _ HN)).
  - exact (native_strong_normalization _ _ _ HM).
  - exact (native_strong_normalization _ _ _ HN).
Defined.
Print Assumptions native_typed_cumul_dec.

