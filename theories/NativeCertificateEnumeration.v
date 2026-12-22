(** Constructive finite enumeration of every native typing certificate.
    The enumeration is deliberately simple, not a practical type checker. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From VTape Require Import AlgebraicKernel NativeTypingCertificates.
Import ListNotations Algebraic.

Definition EventuallyIn {A} (x:A) (E:nat->list A) :=
  exists n, forall m, n<=m -> In x (E m).
Definition apply_list {A B} (fs:list (A->B)) (xs:list A) : list B :=
  flat_map (fun f=>map f xs) fs.
Local Infix "<**>" := apply_list (at level 49, left associativity).

Lemma ev_single {A} (x:A) : EventuallyIn x (fun _=>[x]).
Proof. exists 0; simpl; auto. Qed.
Lemma ev_apply {A B} (f:A->B) x E F :
  EventuallyIn f E -> EventuallyIn x F ->
  EventuallyIn (f x) (fun n=>E n <**> F n).
Proof.
  intros [n Hn] [m Hm]; exists (Nat.max n m); intros k Hk.
  unfold apply_list. apply in_flat_map. exists f; split; [apply Hn; lia|].
  apply in_map. apply Hm; lia.
Qed.
Lemma ev_append_l {A} (x:A) E F :
  EventuallyIn x E -> EventuallyIn x (fun n=>E n++F n).
Proof. intros [n H]; exists n; intros m Hm; apply in_or_app; left; auto. Qed.
Lemma ev_append_r {A} (x:A) E F :
  EventuallyIn x F -> EventuallyIn x (fun n=>E n++F n).
Proof. intros [n H]; exists n; intros m Hm; apply in_or_app; right; auto. Qed.
Lemma ev_succ {A} (x:A) E :
  EventuallyIn x E -> EventuallyIn x (fun n=>E (S n)).
Proof. intros [n H]; exists n; intros m Hm; apply H; lia. Qed.

Definition enum_nat n := seq 0 (S n).
Lemma enum_nat_complete k : EventuallyIn k enum_nat.
Proof. exists k; intros n H; unfold enum_nat; apply in_seq; lia. Qed.
Definition enum_bool (_:nat) := [false;true].
Lemma enum_bool_complete b : EventuallyIn b enum_bool.
Proof. exists 0; destruct b; simpl; auto. Qed.
Definition enum_Z n := map Z.of_nat (enum_nat n) ++ map (fun k => (-Z.of_nat k)%Z) (enum_nat n).
Lemma enum_Z_complete z : EventuallyIn z enum_Z.
Proof.
  destruct z as [|p|p].
  - exists 0; intros m H; apply in_or_app; left. apply in_map_iff; exists 0; split; [reflexivity|].
    apply in_seq; lia.
  - exists (Pos.to_nat p); intros m H; apply in_or_app; left. apply in_map_iff.
    exists (Pos.to_nat p); split; [apply positive_nat_Z|apply in_seq; lia].
  - exists (Pos.to_nat p); intros m H; apply in_or_app; right. apply in_map_iff.
    exists (Pos.to_nat p); split; [rewrite positive_nat_Z; reflexivity|apply in_seq; lia].
Qed.

Definition enum_pair {A B} (E:nat->list A) (F:nat->list B) n :=
  [@pair A B] <**> E n <**> F n.
Lemma enum_pair_complete {A B} (E:nat->list A) (F:nat->list B)
  (HE:forall x, EventuallyIn x E) (HF:forall y, EventuallyIn y F) p :
  EventuallyIn p (enum_pair E F).
Proof. destruct p; unfold enum_pair; repeat apply ev_apply; auto using ev_single. Qed.
Definition enum_option {A} (E:nat->list A) n : list (option A) :=
  None::([@Some A] <**> E n).
Lemma enum_option_complete {A} (E:nat->list A) (HE:forall x,EventuallyIn x E) x :
  EventuallyIn x (enum_option E).
Proof.
  destruct x as [x|]; [|exists 0; intros; simpl; auto].
  change (EventuallyIn (Some x) (fun n=>[None]++([@Some A] <**> E n))).
  apply ev_append_r,ev_apply; auto using ev_single.
Qed.
Definition enum_sum {A B} (E:nat->list A) (F:nat->list B) n : list (A+B) :=
  ([@inl A B] <**> E n) ++ ([@inr A B] <**> F n).
Lemma enum_sum_complete {A B} (E:nat->list A) (F:nat->list B)
  (HE:forall x,EventuallyIn x E) (HF:forall y,EventuallyIn y F) x :
  EventuallyIn x (enum_sum E F).
Proof.
  destruct x; unfold enum_sum; [apply ev_append_l|apply ev_append_r];
    apply ev_apply; auto using ev_single.
Qed.

Fixpoint lists_upto {A} (xs:list A) n : list (list A) :=
  match n with
  |0=>[[]]
  |S k=>[]::([@cons A] <**> xs <**> lists_upto xs k)
  end.
Definition enum_list {A} (E:nat->list A) n := lists_upto (E n) n.
Lemma lists_upto_complete {A} (xs l:list A) n :
  length l<=n -> Forall (fun x=>In x xs) l -> In l (lists_upto xs n).
Proof.
  revert n; induction l as [|x l IH]; intros [|n] Hlen Hmem; simpl in *; auto; try lia.
  inversion Hmem; subst. right. unfold apply_list.
  apply in_flat_map. exists (cons x); split.
  - rewrite app_nil_r; apply in_map; assumption.
  - apply in_map. apply IH; auto; lia.
Qed.
Lemma eventual_Forall_bound {A} (E:nat->list A) (l:list A) :
  Forall (fun x=>EventuallyIn x E) l ->
  exists n, forall m,n<=m -> Forall (fun x=>In x (E m)) l.
Proof.
  induction 1 as [|x l [n Hn] Hl [m Hm]].
  - exists 0; intros; constructor.
  - exists (Nat.max n m); intros k Hk; constructor; [apply Hn; lia|apply Hm; lia].
Qed.
Lemma eventual_list_bound {A} (E:nat->list A) (l:list A) :
  Forall (fun x=>EventuallyIn x E) l -> EventuallyIn l (enum_list E).
Proof.
  intro H; destruct (eventual_Forall_bound _ _ H) as [n Hn].
  exists (Nat.max n (length l)); intros m Hm.
  apply lists_upto_complete; [lia|apply Hn; lia].
Qed.
Lemma enum_list_complete {A} (E:nat->list A) (HE:forall x,EventuallyIn x E) l :
  EventuallyIn l (enum_list E).
Proof. apply eventual_list_bound, Forall_forall; auto. Qed.

Definition enum_D n := [mkD] <**> enum_Z n.
Lemma enum_D_complete x : EventuallyIn x enum_D.
Proof. destruct x; unfold enum_D; apply ev_apply; auto using ev_single,enum_Z_complete. Qed.
Definition enum_ref n := ([FVar] <**> enum_D n) ++ ([BVar] <**> enum_nat n).
Lemma enum_ref_complete x : EventuallyIn x enum_ref.
Proof. destruct x; unfold enum_ref; [apply ev_append_l|apply ev_append_r]; apply ev_apply; auto using ev_single,enum_D_complete,enum_nat_complete. Qed.
Definition enum_base n := ([Ordinal] <**> enum_nat n) ++ ([StageVar] <**> enum_ref n).
Lemma enum_base_complete x : EventuallyIn x enum_base.
Proof. destruct x; unfold enum_base; [apply ev_append_l|apply ev_append_r]; apply ev_apply; auto using ev_single,enum_ref_complete,enum_nat_complete. Qed.
Definition enum_stage n := [mkStage] <**> enum_base n <**> enum_nat n.
Lemma enum_stage_complete x : EventuallyIn x enum_stage.
Proof. destruct x; unfold enum_stage; repeat apply ev_apply; auto using ev_single,enum_base_complete,enum_nat_complete. Qed.
Definition enum_use (_:nat) := [Atom;Universe].
Lemma enum_use_complete x : EventuallyIn x enum_use.
Proof. exists 0; destruct x; simpl; auto. Qed.
Definition enum_coord n := ([StageCoord] <**> enum_use n <**> enum_stage n) ++ ([TermCoord] <**> enum_ref n).
Lemma enum_coord_complete x : EventuallyIn x enum_coord.
Proof. destruct x; unfold enum_coord; [apply ev_append_l|apply ev_append_r]; repeat apply ev_apply; auto using ev_single,enum_use_complete,enum_stage_complete,enum_ref_complete. Qed.
Definition enum_axis (_:nat) := [Stage;Term].
Lemma enum_axis_complete x : EventuallyIn x enum_axis.
Proof. exists 0; destruct x; simpl; auto. Qed.
Definition enum_role (_:nat) := [Lambda;Pi].
Lemma enum_role_complete x : EventuallyIn x enum_role.
Proof. exists 0; destruct x; simpl; auto. Qed.
Definition enum_binder n := Trm::([Stg] <**> enum_bool n).
Lemma enum_binder_complete x : EventuallyIn x enum_binder.
Proof.
  destruct x as [b|]; [|exists 0; intros; simpl; auto].
  change (EventuallyIn (Stg b) (fun n=>[Trm]++([Stg] <**> enum_bool n))).
  apply ev_append_r,ev_apply; auto using ev_single,enum_bool_complete.
Qed.
Definition enum_seal := enum_option (enum_pair enum_bool enum_bool).
Lemma enum_seal_complete x : EventuallyIn x enum_seal.
Proof. apply enum_option_complete,enum_pair_complete; apply enum_bool_complete. Qed.
Definition enum_shape n :=
 ([Seal] <**> enum_seal n) ++
 ([Positive] <**> enum_binder n <**> enum_role n) ++
 ([Negative] <**> enum_axis n).
Lemma enum_shape_complete x : EventuallyIn x enum_shape.
Proof.
  destruct x; unfold enum_shape.
  - apply ev_append_l; repeat apply ev_apply; auto using ev_single,enum_seal_complete.
  - apply ev_append_r,ev_append_l; repeat apply ev_apply; auto using ev_single,enum_binder_complete,enum_role_complete.
  - apply ev_append_r,ev_append_r; repeat apply ev_apply; auto using ev_single,enum_axis_complete.
Qed.

Definition enum_cell (E:nat->list tm) n : list (Cell tm) :=
  [@mkCell tm] <**> enum_shape n <**> enum_list E n.
Lemma enum_cell_complete E c :
  Forall (fun t=>EventuallyIn t E) (args c) -> EventuallyIn c (enum_cell E).
Proof.
  destruct c as [sh xs]; intro H; unfold enum_cell.
  repeat apply ev_apply; auto using ev_single,enum_shape_complete,eventual_list_bound.
Qed.
Fixpoint enum_tm n : list tm :=
  ([Node []] <**> enum_coord n) ++
  match n with
  | 0=>[]
  | S k=> [prepend] <**> ([ @mkCell tm ] <**> enum_shape (S k) <**> lists_upto (enum_tm k) (S k)) <**> enum_tm k
  end.

Lemma in_apply_list {A B} (f:A->B) x fs xs :
  In f fs -> In x xs -> In (f x) (fs <**> xs).
Proof. intros Hf Hx; unfold apply_list; apply in_flat_map; exists f; auto using in_map. Qed.

Lemma enum_tm_complete t : EventuallyIn t enum_tm.
Proof.
  induction t as [hd|c t Hall IH] using tape_ind.
  - destruct (enum_coord_complete hd) as [n Hn]. exists n; intros m Hm.
    destruct m; cbn [enum_tm]; apply in_or_app; left; apply in_apply_list.
    all: try solve [simpl; auto]. all: apply Hn; exact Hm.
  - destruct (eventual_Forall_bound enum_tm (args c) Hall) as [n Hn].
    destruct IH as [m Hm]. destruct (enum_shape_complete (shape c)) as [s Hs].
    exists (S (Nat.max n (Nat.max m (Nat.max s (length (args c)))))).
    intros fuel Hfuel. destruct fuel as [|k]; [lia|].
    change (In (c|>>t) (([Node []] <**> enum_coord (S k)) ++
      ([prepend] <**> ([@mkCell tm] <**> enum_shape (S k) <**> lists_upto (enum_tm k) (S k)) <**> enum_tm k))).
    apply in_or_app; right; apply in_apply_list.
    + apply in_apply_list; [simpl; auto|].
      destruct c as [sh xs]; simpl in Hs,Hfuel,Hn.
      apply (in_apply_list (mkCell sh) xs).
      * apply (in_apply_list (@mkCell tm) sh); [simpl; auto|apply (Hs (S k)); lia].
      * apply lists_upto_complete; [lia|apply Hn; lia].
    + apply Hm; lia.
Qed.

Definition enum_stage_decl n := [mkDecl] <**> enum_bool n <**> enum_stage n <**> enum_list enum_stage n.
Lemma enum_stage_decl_complete x : EventuallyIn x enum_stage_decl.
Proof.
  destruct x; unfold enum_stage_decl; repeat apply ev_apply;
    auto using ev_single,enum_bool_complete,enum_stage_complete,enum_list_complete.
Qed.
Definition enum_layer {A} (E:nat->list A) n :=
  [@mkLayer A] <**> enum_list (enum_pair enum_D E) n <**> enum_D n <**> enum_list E n.
Lemma enum_layer_complete {A} (E:nat->list A) (HE:forall x,EventuallyIn x E) l :
  EventuallyIn l (enum_layer E).
Proof.
  destruct l; unfold enum_layer; repeat apply ev_apply;
    auto using ev_single,enum_D_complete,enum_list_complete,enum_pair_complete.
Qed.
Definition enum_context n := [mkContext] <**> enum_layer enum_stage_decl n <**> enum_layer enum_tm n.
Lemma enum_context_complete C : EventuallyIn C enum_context.
Proof. destruct C; unfold enum_context; repeat apply ev_apply;
  auto using ev_single,enum_layer_complete,enum_stage_decl_complete,enum_tm_complete. Qed.
Definition enum_domain n :=
  ([StageDomain] <**> enum_stage_decl n) ++ ([TermDomain] <**> enum_tm n).
Lemma enum_domain_complete d : EventuallyIn d enum_domain.
Proof. destruct d; unfold enum_domain; [apply ev_append_l|apply ev_append_r];
  repeat apply ev_apply; auto using ev_single,enum_stage_decl_complete,enum_tm_complete. Qed.
Definition enum_query := enum_sum enum_stage enum_tm.
Lemma enum_query_complete q : EventuallyIn q enum_query.
Proof. apply enum_sum_complete; auto using enum_stage_complete,enum_tm_complete. Qed.
Definition enum_nat_pair := enum_pair enum_nat enum_nat.
Lemma enum_nat_pair_complete x : EventuallyIn x enum_nat_pair.
Proof. apply enum_pair_complete; apply enum_nat_complete. Qed.
Definition enum_conv_cert n :=
  [mkConvCert] <**> enum_tm n <**> enum_nat_pair n <**> enum_nat_pair n <**> enum_nat_pair n
  <**> enum_list enum_tm n <**> enum_list enum_tm n.
Lemma enum_conv_cert_complete x : EventuallyIn x enum_conv_cert.
Proof.
  destruct x; unfold enum_conv_cert; repeat apply ev_apply;
  auto using ev_single,enum_tm_complete,enum_nat_pair_complete,enum_list_complete.
Qed.
Definition enum_cumul_cert n :=
  ([CCC] <**> enum_conv_cert n) ++
  ([CCU] <**> enum_stage n <**> enum_stage n <**> enum_conv_cert n <**> enum_conv_cert n).
Lemma enum_cumul_cert_complete x : EventuallyIn x enum_cumul_cert.
Proof.
  destruct x; unfold enum_cumul_cert; [apply ev_append_l|apply ev_append_r];
  repeat apply ev_apply; auto using ev_single,enum_stage_complete,enum_conv_cert_complete.
Qed.

Definition certificate_layer (prev:list ProofCert) n : list ProofCert :=
  ([PEmp] <**> enum_D n <**> enum_D n) ++
  ([PFree] <**> enum_context n <**> enum_domain n <**> enum_stage n <**> enum_nat n <**> enum_nat n <**> prev <**> prev) ++
  ([PLocal] <**> enum_context n <**> enum_domain n <**> enum_stage n <**> prev <**> prev) ++
  ([PStage] <**> enum_context n <**> enum_stage_decl n <**> enum_query n <**> prev) ++
  ([PTerm] <**> enum_context n <**> enum_tm n <**> enum_query n <**> prev) ++
  ([PHead] <**> enum_context n <**> enum_coord n <**> enum_tm n <**> prev) ++
  ([PLam] <**> enum_context n <**> enum_domain n <**> enum_tm n <**> enum_tm n <**> enum_stage n <**> enum_stage n <**> prev <**> prev <**> prev) ++
  ([PPi] <**> enum_context n <**> enum_domain n <**> enum_tm n <**> enum_stage n <**> enum_stage n <**> prev <**> prev) ++
  ([PElim] <**> enum_context n <**> enum_domain n <**> enum_tm n <**> enum_tm n <**> enum_tm n <**> enum_tm n <**> prev <**> prev) ++
  ([PSeal] <**> enum_context n <**> enum_seal n <**> enum_tm n <**> enum_tm n <**> enum_stage n <**> prev <**> prev <**> prev) ++
  ([PCumul] <**> enum_context n <**> enum_tm n <**> enum_tm n <**> enum_tm n <**> enum_stage n <**> enum_cumul_cert n <**> prev <**> prev).

Fixpoint enum_certificate n : list ProofCert :=
  match n with
  | 0=>certificate_layer [] 0
  | S k=>certificate_layer (enum_certificate k) (S k)
  end.
Lemma ev_certificate_succ c :
  EventuallyIn c (fun n=>certificate_layer (enum_certificate n) (S n)) ->
  EventuallyIn c enum_certificate.
Proof.
  intros [n H]; exists (S n); intros [|m] Hm; [lia|].
  cbn [enum_certificate]; apply H; lia.
Qed.

Ltac enum_cert_field :=
  first [apply ev_single|assumption|apply ev_succ;
    auto using enum_D_complete,enum_context_complete,enum_domain_complete,
      enum_stage_complete,enum_nat_complete,enum_stage_decl_complete,
      enum_query_complete,enum_tm_complete,enum_coord_complete,
      enum_seal_complete,enum_cumul_cert_complete].
Ltac enum_cert_product := repeat apply ev_apply; enum_cert_field.

Theorem enum_certificate_complete c : EventuallyIn c enum_certificate.
Proof.
  induction c; apply ev_certificate_succ; unfold certificate_layer.
  - apply ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_l; enum_cert_product.
  - apply ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r,ev_append_r; enum_cert_product.
Qed.

(** Recursive enumerators are finite at every fuel, and every valid
    derivation eventually has a certificate in one such finite list. *)
Definition native_typing_semidecision C M T n :=
  existsb (check_typing_certificate C M T) (enum_certificate n).
Theorem native_typing_semidecidable C M T :
  HasType C M T <-> exists n, native_typing_semidecision C M T n=true.
Proof.
  split.
  - intros H. apply native_check_typing_certificate_spec in H as [c Hc].
    destruct (enum_certificate_complete c) as [n Hn]. exists n.
    unfold native_typing_semidecision; apply existsb_exists; exists c; split; auto.
  - intros [n H]. unfold native_typing_semidecision in H.
    apply existsb_exists in H as [c [_ Hc]].
    apply native_check_typing_certificate_spec; eauto.
Qed.
Theorem native_typing_semidecision_eventually C M T :
  HasType C M T -> exists n, forall m,n<=m -> native_typing_semidecision C M T m=true.
Proof.
  intro H. apply native_check_typing_certificate_spec in H as [c Hc].
  destruct (enum_certificate_complete c) as [n Hn]; exists n; intros m Hm.
  unfold native_typing_semidecision; apply existsb_exists; exists c; auto.
Qed.

(** The same semidecision procedure covers context and domain/argument
    judgments, not just term typing. *)
Definition native_judgment_semidecision j n :=
  existsb (fun c=>verify_cert c && matches_j c j) (enum_certificate n).
Theorem native_judgment_semidecidable j :
  jdg_holds j <-> exists n,native_judgment_semidecision j n=true.
Proof.
  split.
  - intro H.
    assert (HC : Certifies j).
    { destruct j; simpl in H.
      - exact (proj1 verify_cert_complete_mutual _ H).
      - exact (proj1 (proj2 verify_cert_complete_mutual) _ _ _ H).
      - exact (proj2 (proj2 verify_cert_complete_mutual) _ _ _ H). }
    destruct HC as [c [E Hc]].
    destruct (enum_certificate_complete c) as [n Hn]; exists n.
    unfold native_judgment_semidecision; apply existsb_exists; exists c; split; auto.
    unfold matches_j; rewrite andb_true_iff,ok_j_spec; auto.
  - intros [n H]; unfold native_judgment_semidecision in H.
    apply existsb_exists in H as [c [_ Hc]].
    unfold matches_j in Hc; rewrite andb_true_iff,ok_j_spec in Hc.
    destruct Hc as [Hc E]. pose proof (verify_cert_sound c Hc) as H.
    now rewrite E in H.
Qed.
