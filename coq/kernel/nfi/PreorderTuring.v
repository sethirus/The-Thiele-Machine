(** PreorderTuring: the kernel's Turing-machine model under a record of any
    order.

    Results (closed):
      tm_checklist_lift_is_thiele, tm_jump_lift_is_thiele
                               every Turing machine lifts to a Thiele
                               machine over a checklist of claims, and over
                               any preorder with a floor.
      tm_checklist_no_verifier_per_tick
      tm_order_record_lowered  a record of any order written into the
                               configuration: where the machine halts, one
                               added table entry whose transition does not
                               take the record up breaks permanence under
                               any prices.
      tm_order_record_printed  and one whose transition takes it out of its
                               down-set, with the step free as in Turing's
                               model, breaks the toll.
      tm_level_rubbed_or_printed
                               a counter kept as the symbol under the head
                               (the chain 0 < 1 < 2 < ...): one added entry
                               winds it back to any lower value, or forward
                               to any higher value for nothing.

    Scope: a Turing machine and its lift compute the same functions. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption.
From Kernel Require Import ShadowLift ShadowTuring.
From Kernel Require Import PreorderShadow.
Import ProperSubsumption.

Corollary tm_checklist_lift_is_thiele :
  forall (C : Type) (ceqb : C -> C -> bool) (ceqb_eq : forall x y, ceqb x y = true <-> x = y)
         delta start (e : C -> TM_Config -> bool) (price : C -> nat),
  (forall c, price c >= 1) ->
  (exists s0 tr c, start s0 /\ e c (brun (tm_base delta) tr s0) = true) ->
  ax_thiele (cl_lift C ceqb ceqb_eq (tm_base delta) e price)
            (cl_start C (tm_base delta) start).
Proof. intros. apply checklist_lift_is_thiele; assumption. Qed.

Corollary tm_checklist_no_verifier_per_tick :
  forall (C : Type) (ceqb : C -> C -> bool) (ceqb_eq : forall x y, ceqb x y = true <-> x = y)
         delta start (e : C -> TM_Config -> bool) (price : C -> nat),
  (forall c, price c >= 1) ->
  forall c, (exists s0 tr, start s0 /\ e c (brun (tm_base delta) tr s0) = true) ->
  ~ exists V,
      qver_sound (tm_base delta) start (list C) (checklist_pre C ceqb ceqb_eq) C e
        (tick C ceqb) price [] [c] V /\
      qver_complete (tm_base delta) start (list C) (checklist_pre C ceqb ceqb_eq) C e
        (tick C ceqb) price [] [c] V.
Proof. intros. apply checklist_no_verifier_per_tick; assumption. Qed.

Corollary tm_jump_lift_is_thiele :
  forall (A : Type) (P : BPre A) delta start (e : A -> TM_Config -> bool)
         (price : A -> nat) (floor : A),
  (forall a, price a >= 1) -> (forall x, bp_le P floor x) ->
  (exists s0 tr a, start s0 /\ e a (brun (tm_base delta) tr s0) = true /\ ~ bp_le P a floor) ->
  ax_thiele (qlift (tm_base delta) A P A e (jump A P) price)
            (qstart (tm_base delta) start A floor).
Proof. intros. apply jump_lift_is_thiele; assumption. Qed.

(** A record of any order written into the configuration. *)
Theorem tm_order_record_lowered :
  forall A (P : BPre A) delta (g : TM_Config -> A) c t,
  delta (tm_state c) (tape_head (tm_tape c)) = None ->
  ~ bp_le P (g c) (g (tm_apply t c)) ->
  (forall q' a', delta q' a' <> None ->
     tm_add delta (tm_state c) (tape_head (tm_tape c)) t q' a' = delta q' a') /\
  tm_step (tm_add delta (tm_state c) (tape_head (tm_tape c)) t) c = Some (tm_apply t c) /\
  (forall (price : unit -> nat) starts,
     ~ ax_thiele (encoded_in P (tm_base (tm_add delta (tm_state c) (tape_head (tm_tape c)) t))
                   price g) starts).
Proof.
  intros A P delta g c t Hn Hl.
  split; [apply (tm_add_extends delta _ _ t Hn) |].
  split; [apply tm_added_rule_fires |].
  intros price starts [_ [Hgrow _]]. specialize (Hgrow c tt). apply Hl.
  change (bp_le P (g c)
            (g (tm_next_conf (tm_add delta (tm_state c) (tape_head (tm_tape c)) t) c)))
    in Hgrow.
  unfold tm_next_conf in Hgrow. rewrite tm_added_rule_fires in Hgrow. exact Hgrow.
Qed.

Theorem tm_order_record_printed :
  forall A (P : BPre A) delta (g : TM_Config -> A) c t,
  delta (tm_state c) (tape_head (tm_tape c)) = None ->
  ~ bp_le P (g (tm_apply t c)) (g c) ->
  (forall q' a', delta q' a' <> None ->
     tm_add delta (tm_state c) (tape_head (tm_tape c)) t q' a' = delta q' a') /\
  tm_step (tm_add delta (tm_state c) (tape_head (tm_tape c)) t) c = Some (tm_apply t c) /\
  ~ ax_a2 (X := encoded_in P (tm_base (tm_add delta (tm_state c) (tape_head (tm_tape c)) t))
                  (fun _ => 0) g).
Proof.
  intros A P delta g c t Hn Hp.
  split; [apply (tm_add_extends delta _ _ t Hn) |].
  split; [apply tm_added_rule_fires |].
  intro Ha.
  assert (Hex : ax_exits (X := encoded_in P
                   (tm_base (tm_add delta (tm_state c) (tape_head (tm_tape c)) t))
                   (fun _ => 0) g) c tt).
  { unfold ax_exits.
    change (~ bp_le P
              (g (tm_next_conf (tm_add delta (tm_state c) (tape_head (tm_tape c)) t) c))
              (g c)).
    unfold tm_next_conf. rewrite tm_added_rule_fires. exact Hp. }
  specialize (Ha c tt Hex). change (0 >= 1) in Ha. lia.
Qed.

(** A counter kept as the symbol under the head: the chain of the naturals. *)
Definition level (c : TM_Config) : nat := tape_head (tm_tape c).

Definition write_level (k : Symbol) (q : TM_State) : TM_Transition :=
  {| tm_write := k; tm_move := Stay; tm_next := q |}.

Lemma level_after_write : forall k q c, level (tm_apply (write_level k q) c) = k.
Proof. reflexivity. Qed.

Theorem tm_level_rubbed_or_printed : forall delta c k,
  delta (tm_state c) (level c) = None ->
  (forall q' a', delta q' a' <> None ->
     tm_add delta (tm_state c) (level c) (write_level k (tm_state c)) q' a' = delta q' a') /\
  tm_step (tm_add delta (tm_state c) (level c) (write_level k (tm_state c))) c =
    Some (tm_apply (write_level k (tm_state c)) c) /\
  level (tm_apply (write_level k (tm_state c)) c) = k /\
  (k < level c -> forall (price : unit -> nat) starts,
     ~ ax_thiele (encoded_in nat_pre
                    (tm_base (tm_add delta (tm_state c) (level c) (write_level k (tm_state c))))
                    price level) starts) /\
  (level c < k ->
     ~ ax_a2 (X := encoded_in nat_pre
                    (tm_base (tm_add delta (tm_state c) (level c) (write_level k (tm_state c))))
                    (fun _ => 0) level)).
Proof.
  intros delta c k Hn.
  split; [apply (tm_add_extends delta _ _ _ Hn) |].
  split; [apply tm_added_rule_fires |].
  split; [reflexivity |]. split.
  - intros Hlt price starts.
    apply (tm_order_record_lowered nat (nat_pre) delta level c (write_level k (tm_state c)) Hn).
    rewrite level_after_write. intro H. apply nat_pre_le in H. lia.
  - intro Hlt.
    apply (tm_order_record_printed nat (nat_pre) delta level c (write_level k (tm_state c)) Hn).
    rewrite level_after_write. intro H. apply nat_pre_le in H. lia.
Qed.

Print Assumptions tm_checklist_lift_is_thiele.
Print Assumptions tm_checklist_no_verifier_per_tick.
Print Assumptions tm_jump_lift_is_thiele.
Print Assumptions tm_order_record_lowered.
Print Assumptions tm_order_record_printed.
Print Assumptions tm_level_rubbed_or_printed.
