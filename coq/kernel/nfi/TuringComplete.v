(** TuringComplete: what it means for a Thiele machine to compute a
    function, and every Turing machine's function computed by one.

    A Turing machine here is ProperSubsumption's: a table [TM_Delta] from
    state and symbol to an optional transition, run from state 0 with the
    input written from the head rightwards.  It halts where the table has no
    entry, and its answer is the tape it halts with.

    A Thiele machine computes a function when one designated move, applied
    again and again from the start that holds the input, either reaches a
    stopped state whose output is the function's answer, or never stops when
    the function has no answer.  Input, stopping and output are maps fixed
    with the machine; nothing about them depends on the input's answer.

    Results (closed):
      tick_lift_is_thiele     every Turing machine, the empty table included,
                              carried with a bit that the first tick puts up
                              and every tick charged 1, is a Thiele machine.
      tick_lift_shadow        forgetting the bit gives back the Turing run,
                              tick for tick.
      tick_lift_computes      that Thiele machine computes exactly the
                              Turing machine's function: it stops on an
                              input exactly when the Turing machine halts,
                              after the same number of ticks, with the same
                              tape.
      turing_complete         every Turing-computable function is computed
                              by a Thiele machine.

    Scope.  This is the direction "Turing-computable implies
    Thiele-computable".  It says nothing about a single machine running
    every other one; that is a universal machine, a separate result. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption ShadowTuring.
Import ProperSubsumption.

(** * Turing machines as functions *)

(** The input written from the head rightwards, in state 0. *)
Definition tm_input (w : list Symbol) : TM_Config :=
  {| tm_state := 0;
     tm_tape := match w with
                | [] => empty_tape
                | a :: rest => {| tape_left := []; tape_head := a; tape_right := rest |}
                end |}.

(** [delta] halts on [w] after [n] steps with tape [t]. *)
Definition tm_result (delta : TM_Delta) (w : list Symbol) (n : nat) (t : Tape) : Prop :=
  exists c, Nat.iter n (tm_next_conf delta) (tm_input w) = c /\
            tm_step delta c = None /\ tm_tape c = t /\
            forall k, k < n -> tm_step delta (Nat.iter k (tm_next_conf delta) (tm_input w)) <> None.

(** The relation computed by [delta]: input to halting tape. *)
Definition tm_computes (delta : TM_Delta) (w : list Symbol) (t : Tape) : Prop :=
  exists n, tm_result delta w n t.

(** * Thiele machines as functions *)

Section Computes.

Variable A : Type.
Variable P : BPre A.
Variable X : AxSys A P.
Variable starts : ax_state A P X -> Prop.
Variable I O : Type.

(** One designated move, the input map, the stopped states and the output
    map.  The machine computes the relation [f] when every input is a start,
    and the ticks from it reach a stopped state after [n] ticks with output
    [o], having not stopped before, exactly when [f] relates the input to
    [o]. *)
Definition thiele_computes (tick : ax_instr A P X) (input : I -> ax_state A P X)
    (stopped : ax_state A P X -> Prop) (output : ax_state A P X -> O)
    (f : I -> O -> Prop) : Prop :=
  ax_thiele X starts /\
  (forall x, starts (input x)) /\
  forall x o,
    f x o <->
    exists n, stopped (ax_run (X := X) (repeat tick n) (input x)) /\
              output (ax_run (X := X) (repeat tick n) (input x)) = o /\
              forall k, k < n -> ~ stopped (ax_run (X := X) (repeat tick k) (input x)).

End Computes.

(** * The tick lift *)

Section TickLift.

Variable delta : TM_Delta.

(** The Turing machine with a bit beside it.  The one move is a Turing
    step; it puts the bit up and leaves it up; it costs 1; the reading is
    the bit. *)
Definition tick_lift : AxSys bool two_pre :=
  mk_axsys bool two_pre (TM_Config * bool) unit
    (fun p _ => (tm_next_conf delta (fst p), true))
    (fun _ => 1)
    (fun p => snd p).

Definition tick_starts (p : TM_Config * bool) : Prop := snd p = false.

Theorem tick_lift_is_thiele : ax_thiele tick_lift tick_starts.
Proof.
  unfold ax_thiele. repeat split.
  - intros p j _. simpl. lia.
  - intros [c b] j. apply (proj2 (two_le _ _)). simpl. intro. reflexivity.
  - exists (tm_input [], false), [tt]. split; [reflexivity |].
    intro H. pose proof (proj1 (two_le _ _) H) as H'. simpl in H'.
    discriminate (H' eq_refl).
Qed.

Lemma tick_lift_run : forall n c b,
  ax_run (X := tick_lift) (repeat tt n) (c, b) =
  (Nat.iter n (tm_next_conf delta) c, orb b (negb (Nat.eqb n 0))).
Proof.
  induction n as [|n IH]; intros c b; simpl.
  - rewrite orb_false_r. reflexivity.
  - rewrite IH. f_equal.
    + clear. induction n as [|n IHn]; simpl; [reflexivity |].
      rewrite <- IHn. reflexivity.
    + destruct n; simpl; rewrite ?orb_true_r; reflexivity.
Qed.

(** Forgetting the bit gives back the Turing run, tick for tick. *)
Theorem tick_lift_shadow : forall n c b,
  fst (ax_run (X := tick_lift) (repeat tt n) (c, b)) = Nat.iter n (tm_next_conf delta) c.
Proof. intros. rewrite tick_lift_run. reflexivity. Qed.

Definition tick_input (w : list Symbol) : TM_Config * bool := (tm_input w, false).
Definition tick_stopped (p : TM_Config * bool) : Prop := tm_step delta (fst p) = None.
Definition tick_output (p : TM_Config * bool) : Tape := tm_tape (fst p).

(** The Thiele machine stops on [w] exactly when the Turing machine halts,
    after the same number of ticks, with the same tape. *)
Theorem tick_lift_computes :
  thiele_computes bool two_pre tick_lift tick_starts (list Symbol) Tape
    tt tick_input tick_stopped tick_output
    (tm_computes delta).
Proof.
  unfold thiele_computes. split; [exact tick_lift_is_thiele |]. split.
  - intro w. reflexivity.
  - intros w t. unfold tm_computes, tm_result, tick_stopped, tick_output, tick_input.
    split.
    + intros [n [c [Hc [Hs [Ht Hbefore]]]]]. exists n.
      rewrite !tick_lift_shadow. subst c. repeat split; [exact Hs | exact Ht |].
      intros k Hk. rewrite tick_lift_shadow. exact (Hbefore k Hk).
    + intros [n [Hs [Ht Hbefore]]]. exists n.
      exists (Nat.iter n (tm_next_conf delta) (tm_input w)).
      rewrite !tick_lift_shadow in *. repeat split; [exact Hs | exact Ht |].
      intros k Hk. specialize (Hbefore k Hk). rewrite tick_lift_shadow in Hbefore. exact Hbefore.
Qed.

End TickLift.

(** Every Turing-computable relation is computed by a Thiele machine. *)
Theorem turing_complete : forall delta : TM_Delta,
  exists (X : AxSys bool two_pre) (starts : ax_state bool two_pre X -> Prop)
         (tick : ax_instr bool two_pre X)
         (input : list Symbol -> ax_state bool two_pre X)
         (stopped : ax_state bool two_pre X -> Prop)
         (output : ax_state bool two_pre X -> Tape),
    thiele_computes bool two_pre X starts (list Symbol) Tape tick input stopped output
      (tm_computes delta).
Proof.
  intro delta.
  exists (tick_lift delta), (tick_starts), tt, tick_input, (tick_stopped delta), tick_output.
  apply tick_lift_computes.
Qed.
