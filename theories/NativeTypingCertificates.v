(** Decidable checking of finite proof certificates for the full native
    typing judgment. Conversion certificates contain explicit finite
    contraction paths, so checking does not normalize ill-typed input. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From VTape Require Import AlgebraicKernel NativeConversionDecision NativeStageDecision
 NativeContractEnumeration NativeStrictReduction NativeStrictReductionRegression NativeSNRules.
Import ListNotations Algebraic.
Local Infix "|>>" := prepend (at level 60,right associativity).

Definition stage_expr_dec : forall s t:StageExpr, {s=t}+{s<>t}.
Proof. repeat decide equality. Defined.
Definition stage_decl_dec : forall s t:StageDecl, {s=t}+{s<>t}.
Proof. decide equality; [apply list_eq_dec,stage_expr_dec|apply stage_expr_dec|apply bool_dec]. Defined.
Definition d_dec : forall s t:D, {s=t}+{s<>t}.
Proof. decide equality; apply Z.eq_dec. Defined.
Definition pair_dec {A B} (da:forall a a':A,{a=a'}+{a<>a'}) (db:forall b b':B,{b=b'}+{b<>b'}) :
 forall p q:A*B,{p=q}+{p<>q}.
Proof. decide equality. Defined.
Definition layer_dec {A} (da:forall a a':A,{a=a'}+{a<>a'}) :
 forall l l':Layer A,{l=l'}+{l<>l'}.
Proof. decide equality; [apply list_eq_dec; exact da|apply d_dec|apply list_eq_dec; apply pair_dec; auto using d_dec]. Defined.
Definition context_dec : forall C C':Context,{C=C'}+{C<>C'}.
Proof. decide equality; apply layer_dec; [apply native_tm_eq_dec|apply stage_decl_dec]. Defined.
Definition domain_dec : forall d d':Domain,{d=d'}+{d<>d'}.
Proof. decide equality; auto using stage_decl_dec,native_tm_eq_dec. Defined.
Definition query_dec : forall q q':Query,{q=q'}+{q<>q'}.
Proof. decide equality; auto using stage_expr_dec,native_tm_eq_dec. Defined.
Definition option_tm_dec : forall x y:option tm,{x=y}+{x<>y}.
Proof. decide equality; apply native_tm_eq_dec. Defined.
Inductive Jdg := JC (C:Context) | JD (C:Context) (d:Domain) (q:Query) | JT (C:Context) (M T:tm).
Definition jdg_dec : forall j j':Jdg,{j=j'}+{j<>j'}.
Proof. decide equality; auto using context_dec,domain_dec,query_dec,native_tm_eq_dec. Defined.
Definition jdg_holds j : Prop := match j with JC C=>WfCtx C | JD C d q=>Check C d q | JT C M T=>HasType C M T end.
Definition ok_j j j' := dec_bool (jdg_dec j j').
Lemma ok_j_spec j j' : ok_j j j'=true <-> j=j'.
Proof. apply dec_bool_spec. Qed.

Definition raw_cert M (b:nat*nat) := scoped Term (depth4 1 (fst b) 1 (snd b)) M.
Lemma raw_cert_correct M : raw_wf M <-> exists b, raw_cert M b=true.
Proof. split; [intros [m [n H]]; exists (m,n); exact H|intros [[m n] H]; exists m,n; exact H]. Qed.
Definition contractb M N := existsb (native_tm_eqb N) (contract_successors M).
Lemma contractb_correct M N : contractb M N=true <-> Contract1 M N.
Proof.
 unfold contractb; rewrite existsb_exists, <- contract_successors_exact.
 split; [intros [x [Hx He]]; apply native_tm_eqb_spec in He; now subst|intros H; exists N; split; auto; now apply native_tm_eqb_spec].
Qed.
Fixpoint pathb M N (path:list tm) :=
 match path with []=>native_tm_eqb M N | X::xs=>contractb M X && pathb X N xs end.
Lemma pathb_sound M N path : pathb M N path=true -> ContractSteps M N.
Proof.
 revert M; induction path as [|x xs IH]; intro M; cbn.
 - intro H; apply native_tm_eqb_spec in H; subst; constructor.
 - rewrite andb_true_iff,contractb_correct; intros [H1 H2]; eapply cs_next; eauto.
Qed.
Lemma pathb_complete M N : ContractSteps M N -> exists path,pathb M N path=true.
Proof.
 induction 1 as [M|M X N HC HS [path Hpath]].
 - exists []; cbn; now apply native_tm_eqb_spec.
 - exists (X::path); cbn; rewrite andb_true_iff,contractb_correct; auto.
Qed.
Record ConvCert := mkConvCert {
 cc_join:tm; cc_rawleft:nat*nat; cc_rawright:nat*nat; cc_rawjoin:nat*nat;
 cc_left:list tm; cc_right:list tm
}.
Definition conv_certb M N c :=
 raw_cert M (cc_rawleft c) && raw_cert N (cc_rawright c) &&
 raw_cert (cc_join c) (cc_rawjoin c) &&
 pathb M (cc_join c) (cc_left c) && pathb N (cc_join c) (cc_right c).
Lemma conv_certb_sound M N c : conv_certb M N c=true -> Conv M N.
Proof.
 unfold conv_certb; rewrite !andb_true_iff; intros [[[[HM HN] HW] HMW] HNW].
 assert (HrM:raw_wf M) by (apply raw_cert_correct; eauto).
 assert (HrN:raw_wf N) by (apply raw_cert_correct; eauto).
 assert (HrW:raw_wf (cc_join c)) by (apply raw_cert_correct; eauto).
 split; [exact HrM|split; [exact HrN|]].
 exists (cc_join c); split; [exact HrW|split].
 - exact (contract_steps_parallel M _ HrM (pathb_sound M _ _ HMW)).
 - exact (contract_steps_parallel N _ HrN (pathb_sound N _ _ HNW)).
Qed.
Lemma conv_certb_complete M N : Conv M N -> exists c, conv_certb M N c=true.
Proof.
 intros [HM [HN [W [HW [HMW HNW]]]]].
 apply raw_cert_correct in HM as [bm HM]; apply raw_cert_correct in HN as [bn HN]; apply raw_cert_correct in HW as [bw HW].
 apply parallel_steps_sequentialize,pathb_complete in HMW as [pm HMW].
 apply parallel_steps_sequentialize,pathb_complete in HNW as [pn HNW].
 exists (mkConvCert W bm bn bw pm pn); unfold conv_certb; cbn [cc_join cc_rawleft cc_rawright cc_rawjoin cc_left cc_right].
 now rewrite HM,HN,HW,HMW,HNW.
Qed.
Inductive CumulCert := CCC (c:ConvCert) | CCU (s t:StageExpr) (c1 c2:ConvCert).
Definition cumul_certb C A B c :=
 match c with CCC cv=>conv_certb A B cv
 | CCU s t l r=>conv_certb A (univ s) l && native_stage_leb C s t && conv_certb (univ t) B r end.
Lemma cumul_certb_sound C A B c : cumul_certb C A B c=true -> Cumul C A B.
Proof.
 destruct c; cbn; [left; eauto using conv_certb_sound|].
 rewrite !andb_true_iff,native_stage_leb_spec; intros [[H1 H2] H3].
 right; exists s,t; eauto using conv_certb_sound.
Qed.
Lemma cumul_certb_complete C A B : Cumul C A B -> exists c,cumul_certb C A B c=true.
Proof.
 intros [H|[s [t [H1 [H2 H3]]]]].
 - apply conv_certb_complete in H as [c H]; exists (CCC c); exact H.
 - apply conv_certb_complete in H1 as [l Hl]; apply conv_certb_complete in H3 as [r Hr].
   exists (CCU s t l r); cbn; apply native_stage_leb_spec in H2; now rewrite Hl,H2,Hr.
Qed.
Definition stage_checkb C d q :=
 match q with
 | inl s=>dec_bool (stage_expr_dec s (upper d)) && native_inhabitedb C d
 | inr P=>match as_stage P with Some s=>native_stage_inb C s d|None=>false end
 end.
Lemma stage_checkb_spec C d q : stage_checkb C d q=true <-> StageCheck C d q.
Proof.
 destruct q as [s|P]; cbn [stage_checkb StageCheck].
 - now rewrite andb_true_iff,dec_bool_spec,native_inhabitedb_spec.
 - destruct P as [[|c cs] [[|] s|v]]; cbn [as_stage]; try (split; [discriminate|intros [t [E _]]; discriminate]).
   rewrite native_stage_inb_spec; split; [intros H; exists s; auto|intros [t [E H]]; inversion E; exact H].
Qed.
Definition head_typeb C hd T :=
 match hd with
 | StageCoord Atom _=>false
 | StageCoord Universe s=>match native_as_universe T with Some t=>native_stage_ltb C s t|None=>false end
 | TermCoord (FVar x)=>Z.ltb (d_val x) (d_val (next_free (terms C))) && dec_bool (option_tm_dec (lookup_free (free_decls (terms C)) x) (Some T))
 | TermCoord (BVar i)=>dec_bool (option_tm_dec (lookup_local (lift Term 1 0) (local_decls (terms C)) i) (Some T))
 end.
Lemma head_typeb_spec C hd T : head_typeb C hd T=true <-> HeadType C hd T.
Proof.
 destruct hd as [[|] s|[x|i]]; cbn [head_typeb HeadType].
 - intuition discriminate.
 - destruct (native_as_universe T) as [t|] eqn:E.
   + apply native_as_universe_exact in E; subst T. rewrite native_stage_ltb_spec.
     split; [intro H; exists t; auto|intros [u [H H']]; inversion H'; subst; assumption].
   + split; [discriminate|intros [t [H ->]]; discriminate].
 - rewrite andb_true_iff,dec_bool_spec,Z.ltb_lt; unfold d_lt,d_diff; split; intros [H1 H2]; split; auto; lia.
 - apply dec_bool_spec.
Qed.

Inductive ProofCert :=
| PEmp (s t:D)
| PFree (C:Context) (d:Domain) (s:StageExpr) (rs rt:nat) (w dom:ProofCert)
| PLocal (C:Context) (d:Domain) (s:StageExpr) (w dom:ProofCert)
| PStage (C:Context) (d:StageDecl) (q:Query) (w:ProofCert)
| PTerm (C:Context) (A:tm) (q:Query) (w:ProofCert)
| PHead (C:Context) (hd:Coord) (T:tm) (w:ProofCert)
| PLam (C:Context) (d:Domain) (M B:tm) (sd sc:StageExpr) (dom cod body:ProofCert)
| PPi (C:Context) (d:Domain) (B:tm) (sd s:StageExpr) (dom cod:ProofCert)
| PElim (C:Context) (d:Domain) (P M B B':tm) (funp arg:ProofCert)
| PSeal (C:Context) (mode:SealMode) (M T:tm) (s:StageExpr) (w typ body:ProofCert)
| PCumul (C:Context) (M A B:tm) (s:StageExpr) (c:CumulCert) (body typ:ProofCert).
Definition cert_jdg cert :=
 match cert with
 | PEmp s t => JC (emp_ctx s t)
 | PFree C d _ rs rt _ _ => JC (pad_ctx rs rt (push_free d C))
 | PLocal C d _ _ _ => JC (push_local d C)
 | PStage C d q _ => JD C (StageDomain d) q
 | PTerm C A q _ => JD C (TermDomain A) q
 | PHead C hd T _ => JT C (Node [] hd) T
 | PLam C d M B _ _ _ _ _ => JT C (domain_cell Lambda d|>>M) (domain_cell Pi d|>>B)
 | PPi C d B _ s _ _ => JT C (domain_cell Pi d|>>B) (univ s)
 | PElim C d P M _ B' _ _ => JT C (cell_apply (domain_axis d) P|>>M) B'
 | PSeal C mode M T _ _ _ _ => JT C (cell_seal mode|>>M) T
 | PCumul C M _ B _ _ _ _ => JT C M B
 end.
Definition matches_j c j := ok_j (cert_jdg c) j.
Fixpoint verify_cert cert :=
 match cert with
 | PEmp _ _ => true
 | PFree C d s rs rt w dom =>
   verify_cert w && matches_j w (JC C) &&
   Nat.eqb (depth_stage C) 0 && Nat.eqb (depth_term C) 0 &&
   verify_cert dom && matches_j dom (JD C d (inl s))
 | PLocal C d s w dom =>
   verify_cert w && matches_j w (JC C) &&
   verify_cert dom && matches_j dom (JD C d (inl s))
 | PStage C d q w => verify_cert w && matches_j w (JC C) && stage_checkb C d q
 | PTerm C A q w => verify_cert w && matches_j w (JT C (query_subject A q) (query_type A q))
 | PHead C hd T w => verify_cert w && matches_j w (JC C) && head_typeb C hd T
 | PLam C d M B sd sc dom cod body =>
   verify_cert dom && matches_j dom (JD C d (inl sd)) &&
   verify_cert cod && matches_j cod (JT (push_local d C) B (univ sc)) &&
   verify_cert body && matches_j body (JT (push_local d C) M B)
 | PPi C d B sd s dom cod =>
   verify_cert dom && matches_j dom (JD C d (inl sd)) && native_stage_leb C sd s &&
   verify_cert cod && matches_j cod (JT (push_local d C) B (lift Stage (domain_delta d) 0 (univ s)))
 | PElim C d P M B B' funp arg =>
   verify_cert funp && matches_j funp (JT C M (domain_cell Pi d|>>B)) &&
   verify_cert arg && matches_j arg (JD C d (inr P)) &&
   dec_bool (option_tm_dec (sub (domain_axis d) P 0 B) (Some B'))
 | PSeal C mode M T s w typ body =>
   verify_cert w && matches_j w (JC C) &&
   verify_cert typ && matches_j typ (JT (project_ctx (Seal mode) C) T (univ s)) &&
   verify_cert body && matches_j body (JT (project_ctx (Seal mode) C) M T)
 | PCumul C M A B s c body typ =>
   verify_cert body && matches_j body (JT C M A) && cumul_certb C A B c &&
   verify_cert typ && matches_j typ (JT C B (univ s))
 end.

Theorem verify_cert_sound c :
 verify_cert c=true -> jdg_holds (cert_jdg c).
Proof.
 induction c; cbn [verify_cert cert_jdg jdg_holds]; try solve [intros; constructor];
 unfold matches_j in *; rewrite !andb_true_iff, ?Nat.eqb_eq, ?Nat.eqb_eq,
   ?ok_j_spec,?ok_j_spec,?ok_j_spec,?stage_checkb_spec,?head_typeb_spec,?native_stage_leb_spec,?dec_bool_spec.
 - intros [[[[[Hw E] Hs] Ht] Hd] Ed].
   rewrite E in IHc1; rewrite Ed in IHc2; cbn in IHc1,IHc2; eapply ctx_free_pad; eauto.
 - intros [[[Hw E] Hd] Ed]. rewrite E in IHc1; rewrite Ed in IHc2; cbn in IHc1,IHc2. eapply ctx_local; eauto.
 - intros [[Hw E] H]. rewrite E in IHc; cbn in IHc. eapply check_stg; eauto.
 - intros [Hw E]. rewrite E in IHc; cbn in IHc. eapply check_tm; eauto.
 - intros [[Hw E] H]. rewrite E in IHc; cbn in IHc. eapply h_head; eauto.
 - intros [[[[[Hd Ed] Hc] Ec] Hb] Eb].
   rewrite Ed in IHc1; rewrite Ec in IHc2; rewrite Eb in IHc3; cbn in IHc1,IHc2,IHc3. eapply h_lam; eauto.
 - intros [[[[Hd Ed] Hl] Hc] Ec].
   rewrite Ed in IHc1; rewrite Ec in IHc2; cbn in IHc1,IHc2. eapply h_pi; eauto.
 - intros [[[[Hf Ef] Ha] Ea] Es].
   rewrite Ef in IHc1; rewrite Ea in IHc2; cbn in IHc1,IHc2. eapply h_elim; eauto.
 - intros [[[[[Hw Ew] Ht] Et] Hb] Eb].
   rewrite Ew in IHc1; rewrite Et in IHc2; rewrite Eb in IHc3; cbn in IHc1,IHc2,IHc3. eapply h_seal; eauto.
 - intros [[[[Hb Eb] Hcu] Ht] Et].
   rewrite Eb in IHc1; rewrite Et in IHc2; cbn in IHc1,IHc2. eapply ty_cumul; eauto using cumul_certb_sound.
Qed.

Definition Certifies j := exists c, cert_jdg c=j /\ verify_cert c=true.
Theorem verify_cert_complete_mutual :
 (forall C, WfCtx C -> Certifies (JC C)) /\
 (forall C d q, Check C d q -> Certifies (JD C d q)) /\
 (forall C M T, HasType C M T -> Certifies (JT C M T)).
Proof.
 apply typing_ind.
 - intros s t; exists (PEmp s t); auto.
 - intros C d s rs rt HC [w [Ew Hw]] Hs Ht HD [dom [Ed Hd]].
   exists (PFree C d s rs rt w dom); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec,!Nat.eqb_eq; tauto.
 - intros C d s HC [w [Ew Hw]] HD [dom [Ed Hd]].
   exists (PLocal C d s w dom); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec; tauto.
 - intros C d q HC [w [Ew Hw]] HS.
   exists (PStage C d q w); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec,stage_checkb_spec; tauto.
 - intros C A q H [w [Ew Hw]].
   exists (PTerm C A q w); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec; tauto.
 - intros C hd T HC [w [Ew Hw]] HH.
   exists (PHead C hd T w); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec,head_typeb_spec; tauto.
 - intros C d M B sd sc HD [dom [Ed Hd]] HB [cod [Ec Hc]] HM [body [Eb Hb]].
   exists (PLam C d M B sd sc dom cod body); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec; tauto.
 - intros C d B sd s HD [dom [Ed Hd]] Hle HB [cod [Ec Hc]].
   exists (PPi C d B sd s dom cod); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec,native_stage_leb_spec; tauto.
 - intros C d P M B B' HM [funp [Ef Hf]] HP [arg [Ea Ha]] HS.
   exists (PElim C d P M B B' funp arg); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec,dec_bool_spec; tauto.
 - intros C mode M T s HC [w [Ew Hw]] HT [typ [Et Ht]] HM [body [Eb Hb]].
   exists (PSeal C mode M T s w typ body); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec; tauto.
 - intros C M A B s HM [body [Eb Hb]] HC HT [typ [Et Ht]].
   apply cumul_certb_complete in HC as [cu Hcu].
   exists (PCumul C M A B s cu body typ); split; [reflexivity|].
   cbn [verify_cert]; unfold matches_j; rewrite !andb_true_iff,!ok_j_spec; tauto.
Qed.
Theorem native_typing_certificate_correct C M T :
 HasType C M T <-> exists c, cert_jdg c=JT C M T /\ verify_cert c=true.
Proof.
 split; [exact (proj2 (proj2 verify_cert_complete_mutual) C M T)|].
 intros [c [E H]]; pose proof (verify_cert_sound c H) as K; now rewrite E in K.
Qed.
Theorem native_context_certificate_correct C :
 WfCtx C <-> exists c, cert_jdg c=JC C /\ verify_cert c=true.
Proof.
 split; [exact (proj1 verify_cert_complete_mutual C)|].
 intros [c [E H]]; pose proof (verify_cert_sound c H) as K; now rewrite E in K.
Qed.
Theorem native_check_certificate_correct C d q :
 Check C d q <-> exists c, cert_jdg c=JD C d q /\ verify_cert c=true.
Proof.
 split; [exact (proj1 (proj2 verify_cert_complete_mutual) C d q)|].
 intros [c [E H]]; pose proof (verify_cert_sound c H) as K; now rewrite E in K.
Qed.
Definition check_typing_certificate C M T c := verify_cert c && matches_j c (JT C M T).
Theorem native_check_typing_certificate_spec C M T :
 HasType C M T <-> exists c, check_typing_certificate C M T c=true.
Proof.
 split.
 - intros H. apply native_typing_certificate_correct in H as [c [E Hv]]. exists c; unfold check_typing_certificate,matches_j; rewrite andb_true_iff,ok_j_spec; auto.
 - intros [c H]; unfold check_typing_certificate,matches_j in H; rewrite andb_true_iff,ok_j_spec in H; apply native_typing_certificate_correct; exists c; tauto.
Qed.
Print Assumptions native_typing_certificate_correct.
Print Assumptions native_context_certificate_correct.
Print Assumptions native_check_certificate_correct.
Print Assumptions native_check_typing_certificate_spec.
