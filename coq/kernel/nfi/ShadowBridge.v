(** ShadowBridge: the lift beside the kernel's latch, and the kernel's
    counter theorem read for bases.

    Results (closed):
      det_lift_and_latch     for a deterministic base (the kernel's
                             BaseMachine) and an event, the hypothesis of
                             latch_core_honest gives both the kernel's
                             honest latch and the lift as a Thiele machine.
      own_price_via_nec_f    the kernel's nec_f_finite_counter_charges_nothing
                             read for any base: a base keeping its running
                             total in its state, with one price per move, has
                             every move free when its states are finitely
                             listed without repeats. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxThiele StructuralCore StructuralCoreAnyBase.
From Kernel Require Import RecordAxisDiscrimination PermanentCertification NecFCounter.
From Kernel Require Import ShadowLift.

(** A deterministic base is a base with one move. *)
Definition det_base (B : BaseMachine) : ShadowLift.Base :=
  ShadowLift.mk_base (b_state B) unit (fun s _ => b_next B s).

Lemma iter_shift : forall {S} (f : S -> S) n s, Nat.iter n f (f s) = f (Nat.iter n f s).
Proof. intros S f n. induction n as [| n IH]; intro s; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma det_brun : forall B n s, brun (det_base B) (repeat tt n) s = Nat.iter n (b_next B) s.
Proof.
  intros B n. induction n as [| n IH]; intro s; simpl; [reflexivity |].
  rewrite IH. apply iter_shift.
Qed.

Theorem det_lift_and_latch : forall (B : BaseMachine) (h : b_state B -> bool),
  (exists b0 n, b_init B b0 /\
     let '(b, r, _) := rc_run (LatchCore B h) n (b0, false, 0) in r = false /\ h b = true) ->
  HonestBaseExtension (LatchCore B h) B (latch_cover B h) /\
  ax_thiele (lift (det_base B) h) (lstart (det_base B) (b_init B)).
Proof.
  intros B h H. split; [exact (latch_core_honest B h H) |].
  apply lift_is_thiele. destruct H as [b0 [n [Hb0 Hw]]].
  exists b0, (repeat tt n). split; [exact Hb0 |].
  pose proof (latch_run_shape B h n b0 false 0) as S.
  destruct (rc_run (LatchCore B h) n (b0, false, 0)) as [[b r] m].
  destruct S as [Hb _]. destruct Hw as [_ Hh].
  rewrite det_brun, <- Hb. exact Hh.
Qed.

(** The kernel's counter theorem, read for a base. *)
Theorem own_price_via_nec_f :
  forall (B : ShadowLift.Base) (c : bs_mv B -> nat) (mu : bs_st B -> nat),
  (forall s i, mu (bs_step B s i) = mu s + c i) ->
  forall all : list (bs_st B), finite_states all -> all <> [] ->
  forall i, c i = 0.
Proof.
  intros B c mu Hmu all Hfin Hne i.
  destruct all as [| s0 rest]; [contradiction |].
  (* a state of least total *)
  assert (Hmin : exists s, forall t, mu s <= mu t).
  { assert (H : exists s, forall t, In t (s0 :: rest) -> mu s <= mu t).
    { generalize (s0 :: rest) as l. induction l as [| a l IH].
      - exists s0. intros t [].
      - destruct IH as [s Hs]. destruct (Compare_dec.le_lt_dec (mu s) (mu a)) as [Hle | Hlt].
        + exists s. intros t [<- | Ht]; [exact Hle | apply Hs; exact Ht].
        + exists a. intros t [<- | Ht]; [lia | pose proof (Hs t Ht); lia]. }
    destruct H as [s Hs]. exists s. intro t. apply Hs. apply (proj2 Hfin). }
  destruct Hmin as [smin Hmin].
  set (M := nec_f_mk_counter (bs_st B) (bs_mv B) (bs_step B) smin c
              (fun s => mu s - mu smin) (Nat.sub_diag _)
              (fun s i => ltac:(cbv beta; rewrite Hmu; pose proof (Hmin s); lia))).
  exact (nec_f_finite_counter_charges_nothing M (s0 :: rest) Hfin i).
Qed.

Print Assumptions det_lift_and_latch.
Print Assumptions own_price_via_nec_f.
