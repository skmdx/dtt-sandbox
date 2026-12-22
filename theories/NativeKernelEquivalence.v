(** * Transfer of verified metatheory to the genuinely independent kernel. *)
From Stdlib Require Import List Arith Lia ZArith Bool.
From VTape Require Import Confluence AlgebraicKernel AlgebraicEncoding AlgebraicEquivalence NativeOperationsEquivalence.
From VTape Require AlgebraicBridge.
Import ListNotations Algebraic Encoding.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).
Module N := AlgebraicKernel.
Module B := AlgebraicBridge.

Theorem native_scoped_equiv t a x :
  N.scoped a x t = true <->
  O.H_scoped (N.sort_num a) (x (Free Stage)) (x (Local Stage))
    (x (Free Term)) (x (Local Term)) (erase t) = 0.
Proof. exact (B.scoped_equiv t a x). Qed.
Theorem native_lift_erase t a amount cutoff :
  erase (N.lift a amount cutoff t) = O.lift (N.axis_num a) amount cutoff (erase t).
Proof. exact (B.lift_erase t a amount cutoff). Qed.

Lemma result_equiv sh xs ys m m' out :
  N.Result sh xs ys m m' out <-> B.Result sh xs ys m m' out.
Proof.
  unfold N.Result,B.Result.
  split; intros H; destruct H as [H|[H|[a [p [q [b [E [Ex [Ey [H1 [H2 H3]]]]]]]]]]]; auto.
  - right; right; exists a,p,q,b; repeat split; auto; rewrite <- sub_reference; exact H3.
  - right; right; exists a,p,q,b; repeat split; auto; rewrite sub_reference; exact H3.
Qed.
Lemma step_to_bridge t u : N.Step t u -> B.Step t u.
Proof.
  induction 1 as [hd|sh xs ys m m' out Ha Hs Hxy IHxy Hm IHm Hr] using N.Step_ind_full.
  - apply B.step_leaf.
  - eapply B.step_cell; eauto. now apply result_equiv.
Qed.
Lemma step_from_bridge t u : B.Step t u -> N.Step t u.
Proof.
  induction 1 as [hd|sh xs ys m m' out Ha Hs Hxy IHxy Hm IHm Hr] using B.Step_ind_full.
  - apply N.step_leaf.
  - eapply N.step_cell; eauto. now apply result_equiv.
Qed.
Theorem native_step_equiv t u : N.Step t u <-> O.pstep (erase t) (erase u).
Proof. rewrite <- B.step_equiv; split; [apply step_to_bridge|apply step_from_bridge]. Qed.
Lemma steps_to_bridge t u : N.Steps t u -> B.Steps t u.
Proof. induction 1; eauto using B.steps_refl, B.steps_next, step_to_bridge. Qed.
Lemma steps_from_bridge t u : B.Steps t u -> N.Steps t u.
Proof. induction 1; eauto using N.steps_refl, N.steps_next, step_from_bridge. Qed.
Theorem native_steps_equiv t u : N.Steps t u <-> O.msteps (erase t) (erase u).
Proof. rewrite <- B.steps_equiv; split; [apply steps_to_bridge|apply steps_from_bridge]. Qed.
Theorem native_confluence t u v :
  N.Steps t u -> N.Steps t v -> structuralb t = true ->
  exists w, N.Steps u w /\ N.Steps v w /\ structuralb w = true.
Proof.
  intros Hu Hv Ht; apply steps_to_bridge in Hu,Hv.
  destruct (B.algebraic_confluence _ _ _ Hu Hv Ht) as [w [Huw [Hvw Hwf]]].
  exists w; eauto using steps_from_bridge.
Qed.
Theorem native_conv_equiv t u : N.Conv t u <-> O.Conv (erase t) (erase u).
Proof.
  change (N.Conv t u <-> B.Conv t u). rewrite <- B.algebraic_conv_equiv. unfold N.Conv,B.AlgebraicConv; split;
    intros [Ht [Hu [w [Hw [Htw Huw]]]]]; repeat split; auto;
    exists w; eauto using steps_to_bridge, steps_from_bridge.
Qed.

(** All valuation relations are pointwise; no extensionality axiom is used. *)
Definition erase_ord (a : N.ord_w2) : O.ord_w2 := O.Ord (N.ord_tier a) (N.ord_fin a).
Definition read_ord (a : O.ord_w2) : N.ord_w2 := N.Ord (O.ord_tier a) (O.ord_fin a).
Lemma erase_read_ord a : erase_ord (read_ord a) = a.
Proof. destruct a; reflexivity. Qed.
Lemma read_erase_ord a : read_ord (erase_ord a) = a.
Proof. destruct a; reflexivity. Qed.
Definition ValRel (F : D -> N.ord_w2) (L : nat -> N.ord_w2)
    (F' : O.D -> O.ord_w2) (L' : nat -> O.ord_w2) : Prop :=
  (forall x, F' (erase_D x) = erase_ord (F x)) /\
  (forall i, L' i = erase_ord (L i)).
Definition eF F := fun x => erase_ord (F (read_D x)).
Definition eL (L : nat -> N.ord_w2) := fun i => erase_ord (L i).
Definition rF F := fun x => read_ord (F (erase_D x)).
Definition rL (L : nat -> O.ord_w2) := fun i => read_ord (L i).
Lemma valrel_erase F L : ValRel F L (eF F) (eL L).
Proof. split; intros; unfold eF,eL; now rewrite ?read_erase_D. Qed.
Lemma valrel_read F' L' : ValRel (rF F') (rL L') F' L'.
Proof. split; intros; unfold rF,rL; now rewrite erase_read_ord. Qed.

Lemma lookup_free_erase {T U} (f : T -> U) G x :
  O.lookup_free (B.erase_free f G) (erase_D x) =
  option_map f (N.lookup_free G x).
Proof.
  induction G as [|[y v] rest IH]; [reflexivity|].
  unfold B.erase_free in *; simpl.
  change (O.d_eqb (erase_D x) (erase_D y)) with (d_eqb x y).
  destruct (d_eqb x y); auto.
Qed.
Lemma lookup_local_erase {T U} (f : T -> U) (h : T -> T) (h' : U -> U) :
  (forall x, h' (f x) = f (h x)) -> forall G i,
  O.lookup_local h' (map f G) i = option_map f (N.lookup_local h G i).
Proof.
  intros H G; induction G as [|x G IH]; intros [|i]; simpl; try reflexivity.
  - now rewrite H.
  - rewrite IH; destruct (N.lookup_local h G i); simpl; auto; now rewrite H.
Qed.
Lemma lift_stage_erase k c s :
  O.lift_coord_stg k c (stage_atom s) = stage_atom (N.lift_stage k c s).
Proof.
  destruct s as [[n|[x|i]] off]; unfold O.lift_coord_stg, N.lift_stage, N.lift_ref, stage_atom,
    O.c_ord,O.c_fstg,O.c_bstg; simpl; try reflexivity.
  rewrite nat_Z_leb; destruct (Nat.leb c i); simpl; try rewrite Nat2Z.inj_add; reflexivity.
Qed.
Lemma lift_decl_erase d k c :
  O.lift_sdecl k c (B.erase_decl d) = B.erase_decl (N.lift_decl k c d).
Proof.
  destruct d as [l up lows]; unfold O.lift_sdecl,B.erase_decl,N.lift_decl; simpl.
  rewrite lift_stage_erase, !map_map; f_equal; apply map_ext; apply lift_stage_erase.
Qed.

Lemma eval_stage_erase F L F' L' s :
  ValRel F L F' L' ->
  O.eval_stage F' L' (stage_atom s) = erase_ord (N.eval_stage F L s).
Proof.
  intros [HF HL]; destruct s as [[n|[x|i]] off].
  - change (O.ord_add (O.ord_lim (Z.to_nat (Z.of_nat n))) off = erase_ord (N.ord_add (N.ord_lim n) off)); rewrite Nat2Z.id; reflexivity.
  - change (O.ord_add (F' (erase_D x)) off = erase_ord (N.ord_add (F x) off)).
    rewrite HF; reflexivity.
  - change (O.ord_add (L' (Z.to_nat (Z.of_nat i))) off = erase_ord (N.ord_add (L i) off)).
    rewrite Nat2Z.id, HL; reflexivity.
Qed.

Lemma sat_decl_erase F L F' L' val d :
  ValRel F L F' L' ->
  N.sat_decl F L val d <-> O.sat_decl F' L' (erase_ord val) (B.erase_decl d).
Proof.
  intro Hrel; unfold N.sat_decl,O.sat_decl; destruct d as [l up lows].
  cbn [B.erase_decl O.sd_lim O.sd_up O.sd_lows limiting upper lowers].
  rewrite (eval_stage_erase F L F' L' up Hrel).
  assert (El : Forall (fun low => N.ord_lt (N.eval_stage F L low) val) lows <->
    Forall (fun low => O.ord_lt (O.eval_stage F' L' low) (erase_ord val)) (map stage_atom lows)).
  { rewrite !Forall_forall; split; intros H s Hs.
    - apply in_map_iff in Hs as [v [<- Hv]]; rewrite (eval_stage_erase F L F' L' v Hrel).
      exact (H v Hv).
    - specialize (H (stage_atom s) (in_map _ _ _ Hs)); rewrite (eval_stage_erase F L F' L' s Hrel) in H; exact H. }
  rewrite El.
  destruct l; unfold bit, erase_ord, N.is_limit_ord, O.is_limit_ord, N.ord_lt, O.ord_lt, N.ord_le, O.ord_le, N.ord_add, O.ord_add; simpl; intuition congruence.
Qed.

Lemma stage_wf_erase C s :
  N.StageWf C s <-> O.StageWf (B.erase_ctx C) (stage_atom s).
Proof.
  unfold N.StageWf, O.StageWf.
  pose proof (B.scope_coord_compat Stage (N.depth4 1 (N.depth_stage C) 1 0)
    (StageCoord Atom s)) as Hscope.
  cbn [B.sort_num B.coord_scoped B.depth4 erase_coord] in Hscope.
  change (N.stage_scoped (N.depth4 1 (N.depth_stage C) 1 0) s = true <->
      O.H_scoped 1 1 (N.depth_stage C) 1 0 (O.Node [] (stage_atom s)) = 0) in Hscope.
  rewrite Hscope.
  destruct s as [[n|[x|i]] off]; simpl.
  - intuition congruence.
  - assert (E : (exists d, d_lt x (next_free (stages C)) /\
                   N.lookup_free (free_decls (stages C)) x = Some d) <->
                (exists d, O.d_lt (erase_D x) (erase_D (next_free (stages C))) /\
                   O.lookup_free (B.erase_free B.erase_decl (free_decls (stages C))) (erase_D x) = Some d)).
    { rewrite lookup_free_erase.
      destruct (N.lookup_free (free_decls (stages C)) x) as [d|] eqn:Hd; simpl.
      - split; intros [d' [H _]]; [exists (B.erase_decl d)|exists d]; auto.
      - split; intros [? [_ H]]; discriminate. }
    rewrite E. unfold O.d_lt,d_lt,O.d_diff,d_diff in *; simpl in *.
    cbn [stage_atom base offset O.c_fstg O.co_axis O.co_index O.d_val] in *.
    split; intros [A G]; split; try exact A.
    + intros _; exact G.
    + apply G; reflexivity.
  - intuition congruence.
Qed.

Lemma stage_decl_wf_erase C d :
  N.StageDeclWf C d <-> O.StageDeclWf (B.erase_ctx C) (B.erase_decl d).
Proof.
  unfold N.StageDeclWf,O.StageDeclWf; destruct d as [l up lows]; simpl.
  rewrite <- stage_wf_erase.
  assert (E : Forall (N.StageWf C) lows <->
    Forall (O.StageWf (B.erase_ctx C)) (map stage_atom lows)).
  { rewrite !Forall_forall; split; intros H s Hs.
    - apply in_map_iff in Hs as [v [<- Hv]]; apply stage_wf_erase, H, Hv.
    - apply stage_wf_erase, H, in_map, Hs. }
  rewrite E; destruct l; unfold bit; simpl; tauto.
Qed.

Lemma valid_val_erase C F L F' L' :
  ValRel F L F' L' ->
  N.ValidStageVal C F L <-> O.ValidStageVal (B.erase_ctx C) F' L'.
Proof.
  intros Hrel; destruct Hrel as [HF HL].
  assert (Hrel : ValRel F L F' L') by (split; assumption).
  assert (Hzero : ValRel F (fun _ => N.ord_zero) F' (fun _ => O.ord_zero)).
  { split; auto. }
  unfold N.ValidStageVal, O.ValidStageVal.
  split; intros [Hfree Hlocal]; split.
  - intros x d Hx Hd.
    rewrite <- (erase_read_D x) in Hx,Hd |- *.
    change (O.lookup_free (B.erase_free B.erase_decl (free_decls (stages C))) (erase_D (read_D x)) = Some d) in Hd.
    rewrite lookup_free_erase in Hd.
    destruct (N.lookup_free (free_decls (stages C)) (read_D x)) as [e|] eqn:He; [|discriminate].
    inversion Hd; subst d; rewrite HF.
    apply (proj1 (sat_decl_erase F _ F' _ (F (read_D x)) e Hzero)).
    eapply Hfree; [exact Hx|exact He].
  - intros i d Hi Hd.
    change (O.lookup_local (O.lift_sdecl 1 0) (map B.erase_decl (local_decls (stages C))) i = Some d) in Hd.
    rewrite (lookup_local_erase B.erase_decl (N.lift_decl 1 0) (O.lift_sdecl 1 0)) in Hd by (intros; apply lift_decl_erase).
    destruct (N.lookup_local (N.lift_decl 1 0) (local_decls (stages C)) i) as [e|] eqn:He; [|discriminate].
    inversion Hd; subst d; rewrite HL; apply (proj1 (sat_decl_erase F L F' L' (L i) e Hrel)); eauto.
  - intros x d Hx Hd. apply (proj2 (sat_decl_erase F _ F' _ (F x) d Hzero)).
    rewrite <- HF; eapply Hfree; [exact Hx|].
    change (O.lookup_free (B.erase_free B.erase_decl (free_decls (stages C))) (erase_D x) = Some (B.erase_decl d)).
    now rewrite lookup_free_erase,Hd.
  - intros i d Hi Hd. apply (proj2 (sat_decl_erase F L F' L' (L i) d Hrel)).
    rewrite <- HL; eapply Hlocal; [exact Hi|].
    change (O.lookup_local (O.lift_sdecl 1 0) (map B.erase_decl (local_decls (stages C))) i = Some (B.erase_decl d)).
    rewrite (lookup_local_erase B.erase_decl (N.lift_decl 1 0) (O.lift_sdecl 1 0)) by (intros; apply lift_decl_erase).
    now rewrite Hd.
Qed.

Theorem inhabited_erase C d :
  N.Inhabited C d <-> O.Inhabited (B.erase_ctx C) (B.erase_decl d).
Proof.
  unfold N.Inhabited,O.Inhabited; rewrite stage_decl_wf_erase; split; intros [Hw H]; split; auto.
  - intros F' L' Hv.
    pose proof (valrel_read F' L') as HR.
    pose proof (proj2 (valid_val_erase C _ _ _ _ HR) Hv) as HV.
    destruct (H _ _ HV) as [v Hs]; exists (erase_ord v).
    exact (proj1 (sat_decl_erase _ _ _ _ v d HR) Hs).
  - intros F L Hv.
    pose proof (valrel_erase F L) as HR.
    pose proof (proj1 (valid_val_erase C _ _ _ _ HR) Hv) as HV.
    destruct (H _ _ HV) as [v Hs]; exists (read_ord v).
    apply (proj2 (sat_decl_erase _ _ _ _ (read_ord v) d HR)).
    now rewrite erase_read_ord.
Qed.

Theorem stage_in_erase C s d :
  N.StageIn C s d <-> O.StageIn (B.erase_ctx C) (stage_atom s) (B.erase_decl d).
Proof.
  unfold N.StageIn,O.StageIn; rewrite stage_wf_erase,stage_decl_wf_erase.
  split; intros [Hs [Hd H]]; split; [exact Hs|split; [exact Hd|] | exact Hs|split; [exact Hd|]].
  - intros F' L' Hv.
    pose proof (valrel_read F' L') as HR.
    rewrite (eval_stage_erase _ _ _ _ s HR).
    apply (proj1 (sat_decl_erase _ _ _ _ _ d HR)); apply H.
    exact (proj2 (valid_val_erase C _ _ _ _ HR) Hv).
  - intros F L Hv.
    pose proof (valrel_erase F L) as HR.
    apply (proj2 (sat_decl_erase _ _ _ _ _ d HR)).
    rewrite <- (eval_stage_erase _ _ _ _ s HR). apply H.
    exact (proj1 (valid_val_erase C _ _ _ _ HR) Hv).
Qed.
Theorem stage_le_erase C s t :
  N.StageLe C s t <-> O.StageLe (B.erase_ctx C) (stage_atom s) (stage_atom t).
Proof.
  unfold N.StageLe,O.StageLe; rewrite !stage_wf_erase.
  split; intros [Hs [Ht H]]; split; [exact Hs|split; [exact Ht|] | exact Hs|split; [exact Ht|]].
  - intros F' L' Hv; pose proof (valrel_read F' L') as HR.
    rewrite (eval_stage_erase _ _ _ _ s HR), (eval_stage_erase _ _ _ _ t HR).
    exact (H _ _ (proj2 (valid_val_erase C _ _ _ _ HR) Hv)).
  - intros F L Hv; pose proof (valrel_erase F L) as HR.
    specialize (H _ _ (proj1 (valid_val_erase C _ _ _ _ HR) Hv)).
    rewrite (eval_stage_erase _ _ _ _ s HR), (eval_stage_erase _ _ _ _ t HR) in H; exact H.
Qed.
Theorem stage_lt_erase C s t :
  N.StageLt C s t <-> O.StageLt (B.erase_ctx C) (stage_atom s) (stage_atom t).
Proof.
  unfold N.StageLt,O.StageLt; rewrite !stage_wf_erase.
  split; intros [Hs [Ht H]]; split; [exact Hs|split; [exact Ht|] | exact Hs|split; [exact Ht|]].
  - intros F' L' Hv; pose proof (valrel_read F' L') as HR.
    rewrite (eval_stage_erase _ _ _ _ s HR), (eval_stage_erase _ _ _ _ t HR).
    exact (H _ _ (proj2 (valid_val_erase C _ _ _ _ HR) Hv)).
  - intros F L Hv; pose proof (valrel_erase F L) as HR.
    specialize (H _ _ (proj1 (valid_val_erase C _ _ _ _ HR) Hv)).
    rewrite (eval_stage_erase _ _ _ _ s HR), (eval_stage_erase _ _ _ _ t HR) in H; exact H.
Qed.

Lemma head_sound C hd T : N.HeadType C hd T ->
  O.HeadType (B.erase_ctx C) (erase_coord hd) (erase T).
Proof.
  destruct hd as [[] s|[x|i]]; cbn [N.HeadType].
  - contradiction.
  - intros [t [H E]]; subst T.
    unfold O.HeadType. assert (Es : O.co_sort (erase_coord (StageCoord Universe s)) = 1) by (destruct s as [[n|[x|j]] off]; reflexivity).
    rewrite Es; exists (stage_atom t); split; [|reflexivity].
    assert (E : O.c_to_stage (erase_coord (StageCoord Universe s)) = stage_atom s)
      by (destruct s as [[n|[x|j]] off]; reflexivity).
    rewrite E; now apply stage_lt_erase.
  - intros [Hx Hd]. change (O.d_lt (erase_D x) (erase_D (next_free (terms C))) /\
      O.lookup_free (B.erase_free erase (free_decls (terms C))) (erase_D x) = Some (erase T)).
    split; [exact Hx|now rewrite lookup_free_erase,Hd].
  - intro H. change (O.lookup_local (O.lift 4 1 0) (map erase (local_decls (terms C))) (Z.to_nat (Z.of_nat i)) = Some (erase T)).
    rewrite Nat2Z.id, (lookup_local_erase erase (N.lift Term 1 0) (O.lift 4 1 0)).
    + now rewrite H.
    + intro u; symmetry; apply native_lift_erase.
Qed.
Lemma cumul_sound C A T : N.Cumul C A T -> B.Cumul C A T.
Proof.
  intros [H|[s [t [HA [Hle HT]]]]]; unfold B.Cumul, O.Cumul.
  - left; now apply native_conv_equiv.
  - right; exists (stage_atom s), (stage_atom t); split; [|split].
    + apply native_conv_equiv in HA; exact HA.
    + now apply stage_le_erase.
    + apply native_conv_equiv in HT; exact HT.
Qed.

Definition BridgeCheck C d (q : N.Query) : Prop :=
  match q with inl s => B.DomainCheck C d s | inr P => B.ArgumentCheck C P d end.
Lemma typing_sound_mut :
  (forall C, N.WfCtx C -> B.WfCtx C) /\
  (forall C d q, N.Check C d q -> BridgeCheck C d q) /\
  (forall C M T, N.HasType C M T -> B.HasType C M T).
Proof.
  apply N.typing_ind.
  - apply B.ctx_empty.
  - intros C d s rs rt Hw IH Hm Hn Hd IHD.
    unfold B.WfCtx, BridgeCheck, B.DomainCheck in *.
    rewrite B.erase_pad, B.push_free_erase; eapply O.ctx_free_pad; eauto.
  - intros C d s Hw IH Hd IHD; eapply B.ctx_extend_local; eauto.
  - intros C d q Hw IH Hs; destruct q as [s|p]; simpl in *.
    + destruct Hs as [-> Hinh]. unfold B.DomainCheck; rewrite B.erase_stage_domain.
      eapply O.dom_stg; [exact IH|now apply inhabited_erase].
    + destruct Hs as [s [-> Hs]]. unfold B.ArgumentCheck; rewrite B.erase_stage_domain.
      rewrite B.erase_stage; apply O.arg_stg; [exact IH|now apply stage_in_erase].
  - intros C A [s|p] H IH; simpl in *.
    + unfold B.DomainCheck; rewrite B.erase_term_domain; apply O.dom_tm; exact IH.
    + unfold B.ArgumentCheck; rewrite B.erase_term_domain; apply O.arg_tm; exact IH.
  - intros C hd T Hw IH H; apply B.type_head; [exact IH|now apply head_sound].
  - intros; eapply B.type_lambda; eauto.
  - intros C d B0 sd s HD IHD Hle HB IHB.
    eapply B.type_pi; [exact IHD|apply stage_le_erase; exact Hle|exact IHB].
  - intros C d P M B0 B' HM IHM HP IHP Hsub.
    eapply B.type_apply; eauto. now rewrite <- sub_reference.
  - intros; eapply B.type_seal; eauto.
  - intros; eapply B.type_cumul; eauto using cumul_sound.
Qed.
Theorem native_typing_sound C M T :
  N.HasType C M T -> O.HasType (B.erase_ctx C) (erase M) (erase T).
Proof. exact (proj2 (proj2 typing_sound_mut) C M T). Qed.

Lemma as_stage_sound t s : N.as_stage t = Some s -> t = stage s.
Proof. destruct t as [[|c cs] [[] h|v]]; simpl; intros H; try discriminate; inversion H; reflexivity. Qed.
Lemma stage_list_sound xs ss :
  N.map_opt N.as_stage xs = Some ss -> map stage ss = xs.
Proof.
  revert ss; induction xs as [|x xs IH]; intros ss H; simpl in H.
  - inversion H; reflexivity.
  - destruct (N.as_stage x) as [s|] eqn:E; [|discriminate].
    simpl in H; destruct (N.map_opt N.as_stage xs) as [ls|] eqn:El; [|discriminate].
    inversion H; subst ss; simpl; rewrite (IH ls eq_refl), <- (as_stage_sound x s E); reflexivity.
Qed.
Lemma as_domain_sound c d : N.as_domain c = Some d ->
  c = N.domain_cell (role (shape c)) d.
Proof.
  destruct c as [[m|b r|a] xs]; unfold N.as_domain; cbn [shape args]; try discriminate.
  destruct b as [lim|].
  - destruct xs as [|u ls]; [discriminate|].
    cbn [N.bind_opt]; destruct (N.as_stage u) as [s|] eqn:E; [|discriminate].
    cbn [N.bind_opt]; destruct (N.map_opt N.as_stage ls) as [ss|] eqn:El; [|discriminate].
    intro H; inversion H; subst d; unfold N.domain_cell,cell_stage; simpl.
    rewrite (stage_list_sound ls ss El), <- (as_stage_sound u s E); reflexivity.
  - destruct xs as [|u [|v vs]]; try discriminate.
    intro H; inversion H; reflexivity.
Qed.

Lemma step_ctx_erase c C C' : N.step_ctx c C = Some C' ->
  B.erase_ctx C' = O.step_ctx (B.erase_cell c) (B.erase_ctx C).
Proof.
  intros H; unfold N.step_ctx in H; destruct (shape c) eqn:Es.
  - inversion H; subst C'; unfold O.step_ctx,B.erase_cell; rewrite Es.
    rewrite <- (B.project_ctx_erase (Seal mode) (map erase (args c)) C).
    destruct mode as [[s t]|]; reflexivity.
  - destruct (N.as_domain c) as [d|] eqn:Ed; [|discriminate].
    inversion H; subst C'; rewrite B.push_local_erase.
    pose proof (as_domain_sound c d Ed) as E; rewrite Es in E; simpl in E; subst c.
    unfold O.step_ctx. destruct d,r; reflexivity.
  - inversion H; subst C'; unfold O.step_ctx,B.erase_cell; rewrite Es; destruct a; reflexivity.
Qed.

Definition erase_frame (f : N.EqFrame) : O.EqFrame :=
  (B.erase_cell (fst f), option_map erase (snd f)).
Lemma frame_fill_erase f x : erase (N.frame_fill f x) = O.frame_fill (erase_frame f) (erase x).
Proof.
  destruct f as [c [m|]]; unfold N.frame_fill, O.frame_fill,erase_frame; simpl;
    rewrite erase_prepend; destruct c; reflexivity.
Qed.
Lemma frame_ok_erase f : N.frame_ok f -> O.frame_ok (erase_frame f).
Proof.
  destruct f as [c [m|]]; [|simpl; auto].
  destruct c as [sh xs]; destruct sh as [mode|b r|a]; try destruct b; try destruct a;
    unfold N.frame_ok,O.frame_ok,erase_frame; simpl; intros H; try discriminate; reflexivity.
Qed.
Lemma frame_ctx_erase f C C' : N.frame_ctx f C = Some C' ->
  B.erase_ctx C' = O.frame_ctx (erase_frame f) (B.erase_ctx C).
Proof.
  destruct f as [c [m|]]; unfold N.frame_ctx, O.frame_ctx,erase_frame; simpl.
  - intros H; inversion H; reflexivity.
  - apply step_ctx_erase.
Qed.

Lemma domain_header_valid d : O.H_cell (B.erase_cell (N.domain_cell Pi d)) = 0.
Proof.
  unfold B.erase_cell.
  apply erased_header_valid. rewrite length_map.
  destruct d; reflexivity.
Qed.
Lemma eta_erase d M :
  erase (N.eta_expand d M) = O.eta_expand (B.erase_cell (N.domain_cell Pi d)) (erase M).
Proof.
  unfold N.eta_expand,O.eta_expand. rewrite !erase_prepend.
  change (O.prepend_cell (B.erase_cell (N.domain_cell Lambda d))
    (O.prepend_cell (B.erase_cell (cell_apply (N.domain_axis d) (N.var0 (N.domain_axis d))))
      (erase (N.lift (N.domain_axis d) 1 0 M))) = O.prepend_cell (O.with_role 1 (B.erase_cell (N.domain_cell Pi d))) (O.prepend_cell (O.dual_elim (B.erase_cell (N.domain_cell Pi d)) (O.var0_for (B.erase_cell (N.domain_cell Pi d)))) (O.lift (O.pos_axis (B.erase_cell (N.domain_cell Pi d))) 1 0 (erase M)))).
  rewrite B.erase_domain_lambda, B.erase_domain_dual, native_lift_erase.
  rewrite <- B.domain_axis_erase; destruct d; reflexivity.
Qed.

Theorem native_defeq_sound C M N0 T :
  N.DefEq C M N0 T -> O.DefEq (B.erase_ctx C) (erase M) (erase N0) (erase T).
Proof.
  induction 1.
  - eapply O.eq_conv; eauto using native_typing_sound. now apply native_conv_equiv.
  - eauto using O.eq_trans.
  - eapply O.eq_cumul with (s := stage_atom s); [exact IHDefEq|apply cumul_sound; exact H0|].
    exact (native_typing_sound _ _ _ H1).
  - destruct forward.
    + change (O.DefEq (B.erase_ctx C) (erase (N.eta_expand d M)) (erase M) (erase (N.domain_cell Pi d |>> B))).
      rewrite eta_erase, erase_prepend.
      apply O.eq_eta; [apply domain_header_valid|destruct d; reflexivity|].
      pose proof (native_typing_sound _ _ _ H) as E; now rewrite erase_prepend in E.
    + apply O.eq_sym. change (O.DefEq (B.erase_ctx C) (erase (N.eta_expand d M)) (erase M) (erase (N.domain_cell Pi d |>> B))).
      rewrite eta_erase, erase_prepend.
      apply O.eq_eta; [apply domain_header_valid|destruct d; reflexivity|].
      pose proof (native_typing_sound _ _ _ H) as E; now rewrite erase_prepend in E.
  - rewrite !frame_fill_erase.
    eapply O.eq_frame.
    + now apply frame_ok_erase.
    + pose proof (native_typing_sound _ _ _ H1) as E; now rewrite frame_fill_erase in E.
    + pose proof (native_typing_sound _ _ _ H2) as E; now rewrite frame_fill_erase in E.
    + rewrite <- (frame_ctx_erase f C C' H0); exact IHDefEq.
Qed.
