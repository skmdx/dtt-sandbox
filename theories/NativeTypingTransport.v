(** Common rule-by-rule transport of native typing and checking.

    The action is total, but its equations need only hold at source
    judgments using the relevant rule. The relation records when a state
    can transport between two contexts; binder descent may change the state.
    Seal descent either uses a projected relation (and its induction
    hypotheses), or leaves the projected context and sealed payload
    unchanged. No general typing transport is assumed in the law record. *)
From VTape Require Import AlgebraicKernel.
Import Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60,right associativity).

Definition transport_domain {S : Type} (f : S -> tm -> tm)
    (h : S -> StageDecl -> StageDecl) (s:S) (d:Domain) : Domain :=
  match d with StageDomain e => StageDomain (h s e) | TermDomain A => TermDomain (f s A) end.
Definition transport_query {S : Type} (f : S -> tm -> tm)
    (g : S -> StageExpr -> StageExpr) (s:S) (q:Query) : Query :=
  match q with inl r => inl (g s r) | inr P => inr (f s P) end.

Section SharedTransport.
  Context {S : Type}.
  Variable f : S -> tm -> tm.
  Variable g : S -> StageExpr -> StageExpr.
  Variable h : S -> StageDecl -> StageDecl.
  Variable under : S -> Domain -> S.
  Variable R : S -> Context -> Context -> Prop.

  Record TypingTransportLaws : Prop := {
    ttl_wf : forall s C C', R s C C' -> WfCtx C';
    ttl_push : forall s C C' d r,
      R s C C' -> Check C d (inl r) ->
      Check C' (transport_domain f h s d) (inl (g s r)) ->
      R (under s d) (push_local d C) (push_local (transport_domain f h s d) C');
    ttl_stage_check : forall s C C' d q,
      R s C C' -> WfCtx C -> StageCheck C d q ->
      StageCheck C' (h s d) (transport_query f g s q);
    ttl_head : forall s C C' hd T,
      R s C C' -> WfCtx C -> HeadType C hd T ->
      HasType C' (f s (Node nil hd)) (f s T);
    ttl_universe : forall s r, f s (univ r)=univ (g s r);
    ttl_binder : forall s C C' d role M T r,
      R s C C' -> Check C d (inl r) -> HasType (push_local d C) M T ->
      f s (domain_cell role d |>> M)=domain_cell role (transport_domain f h s d) |>> f (under s d) M;
    ttl_pi_type : forall s C C' d M B,
      R s C C' -> HasType C M (domain_cell Pi d |>> B) ->
      f s (domain_cell Pi d |>> B)=domain_cell Pi (transport_domain f h s d) |>> f (under s d) B;
    ttl_app : forall s C C' d P M B,
      R s C C' -> HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
      f s (cell_apply (domain_axis d) P |>> M)=
      cell_apply (domain_axis (transport_domain f h s d)) (f s P) |>> f s M;
    ttl_stage_le : forall s C C' p q,
      R s C C' -> StageLe C p q -> StageLe C' (g s p) (g s q);
    ttl_pi_rank : forall s d r,
      f (under s d) (lift Stage (domain_delta d) 0 (univ r)) =
      lift Stage (domain_delta (transport_domain f h s d)) 0 (univ (g s r));
    ttl_sub : forall s C C' d P M B B',
      R s C C' -> HasType C M (domain_cell Pi d |>> B) -> Check C d (inr P) ->
      sub (domain_axis d) P 0 B=Some B' ->
      sub (domain_axis (transport_domain f h s d)) (f s P) 0 (f (under s d) B)=Some (f s B');
    ttl_cumul : forall s C C' M A B r,
      R s C C' -> HasType C M A -> Cumul C A B -> HasType C B (univ r) ->
      Cumul C' (f s A) (f s B);
    ttl_seal : forall s C C' mode E T r,
      R s C C' -> WfCtx C ->
      HasType (project_ctx (Seal mode) C) T (univ r) ->
      HasType (project_ctx (Seal mode) C) E T ->
      (exists sp, R sp (project_ctx (Seal mode) C) (project_ctx (Seal mode) C') /\
        f s (cell_seal mode |>> E)=cell_seal mode |>> f sp E /\ f s T=f sp T) \/
      (project_ctx (Seal mode) C = project_ctx (Seal mode) C' /\
        f s (cell_seal mode |>> E)=cell_seal mode |>> E /\ f s T=T)
  }.

  Theorem transport_typing_mutual (L : TypingTransportLaws) :
    (forall C d q, Check C d q -> forall s C', R s C C' ->
      Check C' (transport_domain f h s d) (transport_query f g s q)) /\
    (forall C M T, HasType C M T -> forall s C', R s C C' ->
      HasType C' (f s M) (f s T)).
  Proof.
    assert (H : (forall C, WfCtx C -> True) /\
      (forall C d q, Check C d q -> forall s C', R s C C' ->
        Check C' (transport_domain f h s d) (transport_query f g s q)) /\
      (forall C M T, HasType C M T -> forall s C', R s C C' ->
        HasType C' (f s M) (f s T))).
    {
      apply typing_ind; try solve [intros; exact I].
      - intros C d q HW _ HS s C' HR. cbn [transport_domain].
        apply check_stg; [eapply (ttl_wf L); exact HR|eapply (ttl_stage_check L); eauto].
      - intros C A q HT IH s C' HR. destruct q as [r|P].
        + cbn [transport_domain transport_query]. apply check_tm.
          specialize (IH s C' HR). cbn [query_subject query_type] in IH |- *.
          now rewrite (ttl_universe L) in IH.
        + cbn [transport_domain transport_query]. apply check_tm.
          exact (IH s C' HR).
      - intros C hd T HW _ HH s C' HR. eapply (ttl_head L); eauto.
      - intros C d M B sd sb HD IHD HB IHB HM IHM s C' HR.
        specialize (IHD s C' HR).
        pose proof (ttl_push L s C C' d sd HR HD IHD) as HP.
        specialize (IHB _ _ HP). specialize (IHM _ _ HP).
        rewrite (ttl_universe L) in IHB.
        rewrite (ttl_binder L s C C' d Lambda M B sd HR HD HM).
        rewrite (ttl_binder L s C C' d Pi B (univ sb) sd HR HD HB).
        eapply h_lam; eauto.
      - intros C d B sd r HD IHD Hle HB IHB s C' HR.
        specialize (IHD s C' HR).
        pose proof (ttl_push L s C C' d sd HR HD IHD) as HP.
        specialize (IHB _ _ HP). rewrite (ttl_pi_rank L) in IHB.
        rewrite (ttl_binder L s C C' d Pi B _ sd HR HD HB), (ttl_universe L).
        eapply h_pi; [exact IHD|eapply (ttl_stage_le L); eauto|exact IHB].
      - intros C d P M B B' HM IHM HP IHP HS s C' HR.
        specialize (IHM s C' HR). specialize (IHP s C' HR).
        rewrite (ttl_pi_type L s C C' d M B HR HM) in IHM.
        rewrite (ttl_app L s C C' d P M B HR HM HP).
        eapply h_elim; [exact IHM|exact IHP|eapply (ttl_sub L); eauto].
      - intros C mode E T r HW _ HT IHT HE IHE s C' HR.
        destruct (ttl_seal L s C C' mode E T r HR HW HT HE)
          as [[sp [HP [EM ET]]]|[HP [EM ET]]].
        + specialize (IHT _ _ HP). specialize (IHE _ _ HP).
          rewrite (ttl_universe L) in IHT. rewrite EM,ET.
          eapply h_seal; [eapply (ttl_wf L); exact HR|exact IHT|exact IHE].
        + rewrite EM,ET.
          eapply h_seal; [eapply (ttl_wf L); exact HR|rewrite <- HP; exact HT|rewrite <- HP; exact HE].
      - intros C M A B r HM IHM HC HB IHB s C' HR.
        specialize (IHB s C' HR). rewrite (ttl_universe L) in IHB.
        eapply ty_cumul; [exact (IHM s C' HR)|eapply (ttl_cumul L); eauto|exact IHB].
    }
    exact (proj2 H).
  Qed.

  Corollary transport_check (L:TypingTransportLaws) C d q :
    Check C d q -> forall s C', R s C C' ->
      Check C' (transport_domain f h s d) (transport_query f g s q).
  Proof. exact (proj1 (transport_typing_mutual L) C d q). Qed.

  Corollary transport_typing (L:TypingTransportLaws) C M T :
    HasType C M T -> forall s C', R s C C' -> HasType C' (f s M) (f s T).
  Proof. exact (proj2 (transport_typing_mutual L) C M T). Qed.
End SharedTransport.


(** A relation on contexts which keeps syntax unchanged is a particularly
    small instance. Embedding and context conversion share this adapter. *)
Record IdentityTransportLaws (R : Context -> Context -> Prop) : Prop := {
  itl_wf : forall C C', R C C' -> WfCtx C';
  itl_push : forall C C' d r, R C C' -> Check C d (inl r) ->
    Check C' d (inl r) -> R (push_local d C) (push_local d C');
  itl_stage_check : forall C C' d q, R C C' -> WfCtx C -> StageCheck C d q -> StageCheck C' d q;
  itl_head : forall C C' hd T, R C C' -> WfCtx C -> HeadType C hd T ->
    HasType C' (Node nil hd) T;
  itl_stage_le : forall C C' s t, R C C' -> StageLe C s t -> StageLe C' s t;
  itl_cumul : forall C C' A B r, R C C' -> Cumul C A B ->
    HasType C B (univ r) -> Cumul C' A B;
  itl_seal : forall C C' mode, R C C' ->
    R (project_ctx (Seal mode) C) (project_ctx (Seal mode) C') \/
    project_ctx (Seal mode) C=project_ctx (Seal mode) C'
}.

Lemma identity_transport_domain s d :
  transport_domain (fun (_:unit) t=>t) (fun _ d=>d) s d=d.
Proof. destruct d; reflexivity. Qed.
Lemma identity_transport_query s q :
  transport_query (fun (_:unit) t=>t) (fun _ r=>r) s q=q.
Proof. destruct q; reflexivity. Qed.

Theorem identity_transport_laws R (L:IdentityTransportLaws R) :
  @TypingTransportLaws unit (fun _ t=>t) (fun _ r=>r) (fun _ d=>d)
     (fun _ _=>tt) (fun _ C C'=>R C C').
Proof.
  constructor; cbn beta.
  - intros; eapply itl_wf; eauto.
  - intros s C C' d r HR H H'. rewrite identity_transport_domain in *.
    eapply itl_push; eauto.
  - intros s C C' d q HR HC HS. rewrite identity_transport_query.
    eapply itl_stage_check; eauto.
  - intros; eapply itl_head; eauto.
  - reflexivity.
  - intros; now rewrite identity_transport_domain.
  - intros; now rewrite identity_transport_domain.
  - intros; now rewrite identity_transport_domain.
  - intros; eapply itl_stage_le; eauto.
  - intros; now rewrite identity_transport_domain.
  - intros; now rewrite identity_transport_domain.
  - intros; eapply itl_cumul; eauto.
  - intros s C C' mode E T r HR HC HT HE.
    destruct (itl_seal _ L C C' mode HR) as [H|H]; [left; exists tt|right]; auto.
Qed.
Theorem identity_typing_transport R (L:IdentityTransportLaws R) :
  (forall C d q, Check C d q -> forall C', R C C' -> Check C' d q) /\
  (forall C M T, HasType C M T -> forall C', R C C' -> HasType C' M T).
Proof.
  split.
  - intros C d q HD C' HR.
    pose proof (@transport_check unit (fun _ t=>t) (fun _ r=>r) (fun _ d=>d)
      (fun _ _=>tt) (fun _ C C'=>R C C') (identity_transport_laws R L)
      C d q HD tt C' HR) as H.
    now rewrite identity_transport_domain,identity_transport_query in H.
  - intros C M T HT C' HR.
    exact (@transport_typing unit (fun _ t=>t) (fun _ r=>r) (fun _ d=>d)
      (fun _ _=>tt) (fun _ C C'=>R C C') (identity_transport_laws R L)
      C M T HT tt C' HR).
Qed.
