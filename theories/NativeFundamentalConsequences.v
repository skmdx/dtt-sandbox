From Stdlib Require Import List Arith Bool Lia.
From VTape Require Import AlgebraicKernel NativeReducibility NativeReducibilityTower
  NativeReducibilityTransfer NativeCoherence NativeCanonicityShapes NativeTypingScopeTransfer.
Import ListNotations Algebraic.
Local Infix "|>>" := Algebraic.prepend (at level 60, right associativity).

Lemma closed_universe_literal_native s :
  NativeClosed Term (univ s) -> exists i, s = literal_stage i.
Proof.
  destruct s as [[n|[x|i]] k]; intro H; try discriminate.
  exists (Ord n k); reflexivity.
Qed.

(** Type-directed canonical head reachability, without assuming preservation
    of typing through the reduction path. *)
Theorem native_universe_value_from_fundamental
  (fund : NativeClosedFundamental) sf tf M s :
  HasType (emp_ctx sf tf) M (univ s) ->
  exists N, Steps M N /\ NativeTypeHead N.
Proof.
  intro HT.
  pose proof (proj2 (native_empty_typing_scope _ _ _ _ HT)) as Hs.
  destruct (closed_universe_literal_native _ Hs) as [i ->].
  destruct (fund _ _ _ _ HT) as [rank [R [HR Hmem]]].
  destruct (native_redty_at_universe_inv _ _ _ HR) as [_ HI].
  destruct (proj1 (HI M) Hmem) as [Q HQ].
  apply (proj1 (native_redty_unfold i M Q)) in HQ.
  exact (proj2 (native_redty_type_head _ _ _ _ HQ)).
Qed.

Theorem native_function_value_from_fundamental
  (fund : NativeClosedFundamental) sf tf M d B :
  HasType (emp_ctx sf tf) M (domain_cell Pi d |>> B) ->
  exists e N, domain_axis e = domain_axis d /\ Steps M (domain_cell Lambda e |>> N).
Proof.
  intro HT.
  destruct (fund _ _ _ _ HT) as [rank [R [HR Hmem]]].
  apply (proj1 (native_redty_unfold rank _ _)) in HR.
  destruct (native_redty_view _ _ _ _ HR) as [[i [Hi [HS Hpred]]]|Hview].
  - pose proof (steps_pi_axis _ _ _ HS (pi_axis_domain d B)); discriminate.
  - destruct Hview as [e [D [RA [RB [HS [_ [_ [_ Hpred]]]]]]]].
    pose proof (steps_pi_axis _ _ _ HS (pi_axis_domain d B)) as E.
    rewrite pi_axis_domain in E; injection E as E.
    pose proof (proj1 (Hpred M) Hmem) as Hprod.
    destruct Hprod as [_ [[f [N [Hf Hred]]] _]].
    exists f,N; split; [congruence|exact Hred].
Qed.

