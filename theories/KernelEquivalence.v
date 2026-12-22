(** Regression oracle: the pre-minimization judgments from c5ae662.
    This module is not imported by the kernel or confluence development.
    All equivalences are on exactly the same raw terms, contexts and coordinates,
    without well-formedness assumptions on the outer arguments. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Confluence.
Import ListNotations.

Module Legacy.
Inductive pstep : tm -> tm -> Prop :=
| ps_head hd :
    H_coord hd = 0 ->
    pstep (Node [] hd) (Node [] hd)
| ps_cell c c' m m' :
    H_cell c = 0 ->
    cell_subsort_ok c m ->
    same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') ->
    pstep m m' ->
    pstep (c |> m) (c' |> m')
| ps_seal_out c m m' :
    H_cell c = 0 ->
    is_seal_b c = true ->
    cell_subsort_ok c m ->
    pstep m m' ->
    pstep (c |> m) m'
| ps_beta c p p' m m' b' :
    H_cell c = 0 ->
    is_neg_b c = true ->
    cell_subsort_ok c m ->
    c_args c = [p] ->
    pstep p p' ->
    pstep m m' ->
    peel_pos (neg_axis c) m <> None ->
    peel_pos (neg_axis c) m' = Some b' ->
    pstep (c |> m) (sub (neg_axis c) p' 0 b').

Section PstepInd.
  Variable P : tm -> tm -> Prop.
  Hypothesis Hhead : forall hd, H_coord hd = 0 -> P (Node [] hd) (Node [] hd).
  Hypothesis Hcell : forall c c' m m',
    H_cell c = 0 ->
    cell_subsort_ok c m ->
    same_header c c' ->
    Forall2 pstep (c_args c) (c_args c') ->
    Forall2 P (c_args c) (c_args c') ->
    pstep m m' -> P m m' ->
    P (c |> m) (c' |> m').
  Hypothesis Hseal : forall c m m',
    H_cell c = 0 ->
    is_seal_b c = true ->
    cell_subsort_ok c m ->
    pstep m m' -> P m m' ->
    P (c |> m) m'.
  Hypothesis Hbeta : forall c p p' m m' b',
    H_cell c = 0 ->
    is_neg_b c = true ->
    cell_subsort_ok c m ->
    c_args c = [p] ->
    pstep p p' -> P p p' ->
    pstep m m' -> P m m' ->
    peel_pos (neg_axis c) m <> None ->
    peel_pos (neg_axis c) m' = Some b' ->
    P (c |> m) (sub (neg_axis c) p' 0 b').

  Fixpoint pstep_ind_full (t u : tm) (H : pstep t u) {struct H} : P t u :=
    let fix go_list (xs ys : list tm) (Hlist : Forall2 pstep xs ys) {struct Hlist}
        : Forall2 P xs ys :=
      match Hlist with
      | @Forall2_nil _ _ _ => @Forall2_nil tm tm P
      | @Forall2_cons _ _ _ x y xs' ys' Hxy Hrest =>
          @Forall2_cons tm tm P x y xs' ys'
            (pstep_ind_full x y Hxy) (go_list xs' ys' Hrest)
      end
    in
    match H with
    | ps_head hd Hc => Hhead hd Hc
    | ps_cell c c' m m' Hc Hsub Hhdr Hargs Hm =>
        Hcell c c' m m' Hc Hsub Hhdr Hargs
              (go_list (c_args c) (c_args c') Hargs)
              Hm (pstep_ind_full m m' Hm)
    | ps_seal_out c m m' Hc Hs Hsub Hm =>
        Hseal c m m' Hc Hs Hsub Hm (pstep_ind_full m m' Hm)
    | ps_beta c p p' m m' b' Hc Hneg Hsub Hargs Hp Hm Hp1 Hp2 =>
        Hbeta c p p' m m' b' Hc Hneg Hsub Hargs
              Hp (pstep_ind_full p p' Hp)
              Hm (pstep_ind_full m m' Hm) Hp1 Hp2
    end.
End PstepInd.

Inductive msteps : tm -> tm -> Prop :=
| ms_refl t : msteps t t
| ms_step t u v : pstep t u -> msteps u v -> msteps t v.

Definition Conv (t1 t2 : tm) : Prop :=
  wf_raw t1 /\ wf_raw t2 /\ exists w, wf_raw w /\ msteps t1 w /\ msteps t2 w.

Inductive Cumul (C : Ctx) : tm -> tm -> Prop :=
| cum_conv A B :
    Conv A B ->
    Cumul C A B
| cum_u A B s1 s2 :
    Conv A (tm_univ s1) ->
    StageLe C s1 s2 ->
    Conv (tm_univ s2) B ->
    Cumul C A B.

Inductive WfCtx : Ctx -> Prop :=
| ctx_emp is_b it_b :
    WfCtx (emp_ctx is_b it_b)
| ctx_pad rs rt C :
    ctx_m C = 0 ->
    ctx_n C = 0 ->
    WfCtx C ->
    WfCtx (pad_ctx rs rt C)
| ctx_free C c s :
    WfCtx C ->
    ctx_m C = 0 ->
    ctx_n C = 0 ->
    WfDom C c s ->
    WfCtx (push_free c C)
| ctx_local C c s :
    WfCtx C ->
    WfDom C c s ->
    WfCtx (push_local c C)

with WfDom : Ctx -> Cell tm -> Coord -> Prop :=
| dom_stg C d :
    WfCtx C ->
    Inhabited C d ->
    WfDom C (stage_cell 2 d) (sd_up d)
| dom_tm C A s :
    HasType C A (tm_univ s) ->
    WfDom C (cell_decl 2 A) s

with WfArg : Ctx -> tm -> Cell tm -> Prop :=
| arg_stg C s d :
    WfCtx C ->
    StageIn C s d ->
    WfArg C (tm_stage s) (stage_cell 2 d)
| arg_tm C P A :
    HasType C P A ->
    WfArg C P (cell_decl 2 A)

with HasType : Ctx -> tm -> tm -> Prop :=
| h_head C hd T :
    WfCtx C ->
    H_coord hd = 0 ->
    HeadType C hd T ->
    HasType C (Node [] hd) T
| h_lam C c M B s_dom s_cod :
    WfDom C c s_dom ->
    HasType (push_local c C) B (tm_univ s_cod) ->
    HasType (push_local c C) M B ->
    HasType C (with_role 1 c |> M) (c |> B)
| h_pi C c B s_dom s :
    WfDom C c s_dom ->
    StageLe C s_dom s ->
    HasType (push_local c C) B (lift 2 (Z.to_nat (c_ds c)) 0 (tm_univ s)) ->
    HasType C (c |> B) (tm_univ s)
| h_elim C c P M B :
    HasType C M (c |> B) ->
    WfArg C P c ->
    HasType C (dual_elim c P |> M) (sub (pos_axis c) P 0 B)
| h_seal C c E T s :
    WfCtx C ->
    H_cell c = 0 ->
    is_seal_b c = true ->
    HasType (project_ctx c C) T (tm_univ s) ->
    HasType (project_ctx c C) E T ->
    HasType C (c |> E) T
| ty_cumul C M A B s :
    HasType C M A ->
    Cumul C A B ->
    HasType C B (tm_univ s) ->
    HasType C M B.

Scheme ctx_ind := Induction for WfCtx Sort Prop
    with dom_ind := Induction for WfDom Sort Prop
    with arg_ind := Induction for WfArg Sort Prop
    with type_ind := Induction for HasType Sort Prop.
Combined Scheme judgments_ind from ctx_ind, dom_ind, arg_ind, type_ind.

Inductive DefEq : Ctx -> tm -> tm -> tm -> Prop :=
| eq_conv C M N T :
    HasType C M T ->
    HasType C N T ->
    Conv M N ->
    DefEq C M N T
| eq_sym C M N T :
    DefEq C M N T ->
    DefEq C N M T
| eq_trans C M N P T :
    DefEq C M N T ->
    DefEq C N P T ->
    DefEq C M P T
| eq_cumul C M N A B s :
    DefEq C M N A ->
    Cumul C A B ->
    HasType C B (tm_univ s) ->
    DefEq C M N B
| eq_eta C c M B :
    H_cell c = 0 ->
    c_role c = 2 ->
    HasType C M (c |> B) ->
    DefEq C (eta_expand c M) M (c |> B)
| eq_body C c M M' T U :
    HasType C (c |> M) T ->
    HasType C (c |> M') T ->
    DefEq (step_ctx c C) M M' U ->
    DefEq C (c |> M) (c |> M') T
| eq_arg C c a a' M T U :
    c_ds c = 0%Z ->
    c_args c = [a] ->
    HasType C (c |> M) T ->
    HasType C (with_args [a'] c |> M) T ->
    DefEq C a a' U ->
    DefEq C (c |> M) (with_args [a'] c |> M) T.

Inductive WfSpine : Ctx -> list (Cell tm) -> Coord -> Prop :=
| sp_nil C s :
    WfCtx C ->
    StageWf C s ->
    WfSpine C [] s
| sp_cons C c cs s_dom s :
    WfDom C c s_dom ->
    StageLe C s_dom s ->
    WfSpine (push_local c C) cs (lift_coord_stg (Z.to_nat (c_ds c)) 0 s) ->
    WfSpine C (c :: cs) s.

End Legacy.

Theorem pstep_equiv t u : Legacy.pstep t u <-> pstep t u.
Proof.
  split.
  - apply Legacy.pstep_ind_full; intros; eauto using ps_head, ps_cell, ps_seal_out, ps_beta.
  - apply pstep_ind_full; intros; eauto using Legacy.ps_head, Legacy.ps_cell,
      Legacy.ps_seal_out, Legacy.ps_beta.
Qed.

Lemma pstep_to_minimal t u : Legacy.pstep t u -> pstep t u.
Proof. apply pstep_equiv. Qed.
Lemma pstep_to_legacy t u : pstep t u -> Legacy.pstep t u.
Proof. apply pstep_equiv. Qed.

Theorem msteps_equiv t u : Legacy.msteps t u <-> msteps t u.
Proof.
  split; induction 1; eauto using ms_refl, ms_step, Legacy.ms_refl,
    Legacy.ms_step, pstep_to_minimal, pstep_to_legacy.
Qed.

Lemma msteps_to_minimal t u : Legacy.msteps t u -> msteps t u.
Proof. apply msteps_equiv. Qed.
Lemma msteps_to_legacy t u : msteps t u -> Legacy.msteps t u.
Proof. apply msteps_equiv. Qed.

Theorem conv_equiv t u : Legacy.Conv t u <-> Conv t u.
Proof.
  unfold Legacy.Conv, Conv; split; intros [Ht [Hu [w [Hw [Htw Huw]]]]];
    repeat split; auto; exists w; eauto using msteps_to_minimal, msteps_to_legacy.
Qed.

Lemma conv_to_minimal t u : Legacy.Conv t u -> Conv t u.
Proof. apply conv_equiv. Qed.
Lemma conv_to_legacy t u : Conv t u -> Legacy.Conv t u.
Proof. apply conv_equiv. Qed.

Theorem cumul_equiv C A B : Legacy.Cumul C A B <-> Cumul C A B.
Proof.
  split; [destruct 1; eauto using cum_conv, cum_u, conv_to_minimal |
          intros [H | [s1 [s2 [HA [Hle HB]]]]]; eauto using Legacy.cum_conv, Legacy.cum_u, conv_to_legacy].
Qed.

Lemma cumul_to_minimal C A B : Legacy.Cumul C A B -> Cumul C A B.
Proof. apply cumul_equiv. Qed.
Lemma cumul_to_legacy C A B : Cumul C A B -> Legacy.Cumul C A B.
Proof. apply cumul_equiv. Qed.

Lemma legacy_to_minimal :
  (forall C, Legacy.WfCtx C -> WfCtx C) /\
  (forall C c s, Legacy.WfDom C c s -> WfDom C c s) /\
  (forall C P c, Legacy.WfArg C P c -> WfArg C P c) /\
  (forall C M T, Legacy.HasType C M T -> HasType C M T).
Proof.
  apply Legacy.judgments_ind; intros;
    eauto using ctx_emp, ctx_pad, ctx_free, ctx_local, dom_stg, dom_tm,
      arg_stg, arg_tm, h_head, h_lam, h_pi, h_elim, h_seal, ty_cumul,
      cumul_to_minimal.
Qed.

Definition LegacyCheck C c (q : CheckQuery) : Prop :=
  match q with inl s => Legacy.WfDom C c s | inr P => Legacy.WfArg C P c end.

Lemma minimal_to_legacy :
  (forall C, WfCtx C -> Legacy.WfCtx C) /\
  (forall C c q, Check C c q -> LegacyCheck C c q) /\
  (forall C M T, HasType C M T -> Legacy.HasType C M T).
Proof.
  apply kernel_ind; intros.
  - apply Legacy.ctx_emp.
  - apply Legacy.ctx_pad; [| | eapply Legacy.ctx_free; eauto].
    + inversion c0; subst; assumption.
    + inversion c0; subst; assumption.
  - eapply Legacy.ctx_local; eauto.
  - destruct q as [level|P]; simpl in *.
    + destruct s as [-> Hinh]; eauto using Legacy.dom_stg.
    + destruct s as [level [-> Hs]]; eauto using Legacy.arg_stg.
  - destruct q; simpl in *; eauto using Legacy.dom_tm, Legacy.arg_tm.
  - eauto using Legacy.h_head.
  - eauto using Legacy.h_lam.
  - eauto using Legacy.h_pi.
  - eauto using Legacy.h_elim.
  - eauto using Legacy.h_seal.
  - eauto using Legacy.ty_cumul, cumul_to_legacy.
Qed.

Theorem wfctx_equiv C : Legacy.WfCtx C <-> WfCtx C.
Proof. split; [apply (proj1 legacy_to_minimal) | apply (proj1 minimal_to_legacy)]. Qed.
Theorem wfdom_equiv C c s : Legacy.WfDom C c s <-> WfDom C c s.
Proof. split; [apply (proj1 (proj2 legacy_to_minimal)) |
               exact (proj1 (proj2 minimal_to_legacy) C c (inl s))]. Qed.
Theorem wfarg_equiv C P c : Legacy.WfArg C P c <-> WfArg C P c.
Proof. split; [apply (proj1 (proj2 (proj2 legacy_to_minimal))) |
               exact (proj1 (proj2 minimal_to_legacy) C c (inr P))]. Qed.
Theorem hastype_equiv C M T : Legacy.HasType C M T <-> HasType C M T.
Proof. split; [apply (proj2 (proj2 (proj2 legacy_to_minimal))) |
               apply (proj2 (proj2 minimal_to_legacy))]. Qed.

Lemma hastype_to_minimal C M T : Legacy.HasType C M T -> HasType C M T.
Proof. apply hastype_equiv. Qed.
Lemma hastype_to_legacy C M T : HasType C M T -> Legacy.HasType C M T.
Proof. apply hastype_equiv. Qed.

Theorem defeq_equiv C M N T : Legacy.DefEq C M N T <-> DefEq C M N T.
Proof.
  split.
  - induction 1; eauto using eq_conv, eq_sym, eq_trans, eq_cumul,
      eq_eta, eq_body, eq_arg, hastype_to_minimal, cumul_to_minimal, conv_to_minimal.
  - induction 1.
    + eauto using Legacy.eq_conv, hastype_to_legacy, conv_to_legacy.
    + eauto using Legacy.eq_trans.
    + eauto using Legacy.eq_cumul, hastype_to_legacy, cumul_to_legacy.
    + destruct forward; simpl; eauto using Legacy.eq_sym, Legacy.eq_eta,
        hastype_to_legacy.
    + destruct f as [c [m|]].
      * simpl in *.
        eapply (Legacy.eq_arg C (with_args [M] c) M N m T U); simpl in *;
          eauto using hastype_to_legacy.
        all: destruct c; simpl in *; assumption.
      * cbn [frame_fill frame_ctx fst snd] in *.
        eapply Legacy.eq_body; eauto using hastype_to_legacy.
Qed.

Lemma wfctx_to_minimal C : Legacy.WfCtx C -> WfCtx C.
Proof. apply wfctx_equiv. Qed.
Lemma wfctx_to_legacy C : WfCtx C -> Legacy.WfCtx C.
Proof. apply wfctx_equiv. Qed.
Lemma wfdom_to_minimal C c s : Legacy.WfDom C c s -> WfDom C c s.
Proof. apply wfdom_equiv. Qed.
Lemma wfdom_to_legacy C c s : WfDom C c s -> Legacy.WfDom C c s.
Proof. apply wfdom_equiv. Qed.

Theorem wfspine_equiv C cs s : Legacy.WfSpine C cs s <-> WfSpine C cs s.
Proof.
  split.
  - induction 1; simpl; eauto using wfctx_to_minimal, wfdom_to_minimal.
  - revert C s; induction cs as [|c cs IH]; simpl; intros C s H.
    + destruct H; eauto using Legacy.sp_nil, wfctx_to_legacy.
    + destruct H as [sd [HD [HL HS]]]; eauto using Legacy.sp_cons, wfdom_to_legacy.
Qed.
