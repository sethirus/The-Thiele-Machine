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
      computes_iff_kept       when the stop stays (the move keeps a stopped
                              state stopped with the same output) and can be
                              told, computing by the first stop is the same
                              as computing by a kept answer: from some tick
                              on, every state is stopped and shows it.
      tick_stop_permanent     the tick lift's stop stays.
      tick_lift_computes_kept the tick lift computes the Turing machine's
                              function in the kept sense too.

    Scope.  This is the direction "Turing-computable implies
    Thiele-computable".  One machine running every other one, and the
    converse, are in kernel/computability (Universal.v, Converse.v). *)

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

(** A stop that stays: once stopped, the move keeps the state stopped and
    keeps its output. *)
Definition stop_permanent (tick : ax_instr A P X) (stopped : ax_state A P X -> Prop)
    (output : ax_state A P X -> O) : Prop :=
  forall s, stopped s -> stopped (ax_step A P X s tick) /\ output (ax_step A P X s tick) = output s.

(** Computing by a kept answer: from some tick on, every state is stopped
    and shows the answer. *)
Definition thiele_computes_kept (tick : ax_instr A P X) (input : I -> ax_state A P X)
    (stopped : ax_state A P X -> Prop) (output : ax_state A P X -> O)
    (f : I -> O -> Prop) : Prop :=
  ax_thiele X starts /\
  (forall x, starts (input x)) /\
  forall x o,
    f x o <->
    exists n, forall m, n <= m ->
      stopped (ax_run (X := X) (repeat tick m) (input x)) /\
      output (ax_run (X := X) (repeat tick m) (input x)) = o.

Lemma run_repeat_last : forall (tick : ax_instr A P X) m s,
  ax_run (X := X) (repeat tick (S m)) s = ax_step A P X (ax_run (X := X) (repeat tick m) s) tick.
Proof.
  intros tick m. induction m as [|m IH]; intro s; [reflexivity |].
  change (ax_run (X := X) (repeat tick (S (S m))) s)
    with (ax_run (X := X) (repeat tick (S m)) (ax_step A P X s tick)).
  rewrite IH. reflexivity.
Qed.

Lemma stop_stays : forall tick stopped output, stop_permanent tick stopped output ->
  forall s n k, stopped (ax_run (X := X) (repeat tick n) s) ->
    stopped (ax_run (X := X) (repeat tick (k + n)) s) /\
    output (ax_run (X := X) (repeat tick (k + n)) s) = output (ax_run (X := X) (repeat tick n) s).
Proof.
  intros tick stopped output Hp s n k Hs. induction k as [|k [IHs IHo]]; [split; [exact Hs | reflexivity] |].
  change (S k + n) with (S (k + n)). rewrite run_repeat_last.
  destruct (Hp _ IHs) as [H1 H2]. split; [exact H1 | rewrite H2; exact IHo].
Qed.

Lemma least_or_none : forall Q : nat -> Prop, (forall n, Q n \/ ~ Q n) ->
  forall n, (exists k, k <= n /\ Q k /\ forall j, j < k -> ~ Q j) \/ (forall j, j <= n -> ~ Q j).
Proof.
  intros Q Hd n. induction n as [|n [[k [Hk [Hq Hb]]] | Hn]].
  - destruct (Hd 0) as [H0 | H0].
    + left. exists 0. split; [lia |]. split; [exact H0 | intros j Hj; lia].
    + right. intros j Hj. replace j with 0 by lia. exact H0.
  - left. exists k. split; [lia |]. split; assumption.
  - destruct (Hd (S n)) as [HS | HS].
    + left. exists (S n). split; [lia |]. split; [exact HS |]. intros j Hj. apply Hn. lia.
    + right. intros j Hj. destruct (Nat.eq_dec j (S n)) as [-> | Hne]; [exact HS | apply Hn; lia].
Qed.

(** With a stop that stays and can be told, computing by the first stop and
    computing by a kept answer are the same thing. *)
Theorem computes_iff_kept : forall tick input stopped output f,
  stop_permanent tick stopped output ->
  (forall s, stopped s \/ ~ stopped s) ->
  thiele_computes tick input stopped output f <->
  thiele_computes_kept tick input stopped output f.
Proof.
  intros tick input stopped output f Hp Hd. unfold thiele_computes, thiele_computes_kept.
  split; intros [Ht [Hst Hf]]; split; [exact Ht | | exact Ht |]; split; [exact Hst | | exact Hst |];
    intros x o; rewrite Hf; clear Hf.
  - split.
    + intros [n [Hs [Ho _]]]. exists n. intros m Hm.
      replace m with ((m - n) + n) by lia.
      destruct (stop_stays tick stopped output Hp (input x) n (m - n) Hs) as [H1 H2].
      split; [exact H1 | rewrite H2; exact Ho].
    + intros [n Hn]. destruct (Hn n (le_n n)) as [Hs Ho].
      destruct (least_or_none (fun k => stopped (ax_run (X := X) (repeat tick k) (input x)))
                  (fun k => Hd _) n) as [[k [Hk [Hq Hb]]] | Hnone].
      * exists k. split; [exact Hq |]. split; [| exact Hb].
        replace n with ((n - k) + k) in Ho by lia.
        destruct (stop_stays tick stopped output Hp (input x) k (n - k) Hq) as [_ H2].
        rewrite <- H2. exact Ho.
      * exfalso. exact (Hnone n (le_n n) Hs).
  - split.
    + intros [n Hn]. destruct (Hn n (le_n n)) as [Hs Ho].
      destruct (least_or_none (fun k => stopped (ax_run (X := X) (repeat tick k) (input x)))
                  (fun k => Hd _) n) as [[k [Hk [Hq Hb]]] | Hnone].
      * exists k. split; [exact Hq |]. split; [| exact Hb].
        replace n with ((n - k) + k) in Ho by lia.
        destruct (stop_stays tick stopped output Hp (input x) k (n - k) Hq) as [_ H2].
        rewrite <- H2. exact Ho.
      * exfalso. exact (Hnone n (le_n n) Hs).
    + intros [n [Hs [Ho _]]]. exists n. intros m Hm.
      replace m with ((m - n) + n) by lia.
      destruct (stop_stays tick stopped output Hp (input x) n (m - n) Hs) as [H1 H2].
      split; [exact H1 | rewrite H2; exact Ho].
Qed.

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

(** A halted Turing machine stays halted with the same tape, so the tick
    lift's stop is permanent, and whether it has stopped can be told. *)
Theorem tick_stop_permanent :
  stop_permanent bool two_pre tick_lift Tape tt tick_stopped tick_output.
Proof.
  intros [c b] Hs. unfold tick_stopped, tick_output in *. simpl in *.
  unfold tm_next_conf. rewrite Hs. split; [exact Hs | reflexivity].
Qed.

Lemma tick_stop_decidable : forall p, tick_stopped p \/ ~ tick_stopped p.
Proof.
  intro p. unfold tick_stopped. destruct (tm_step delta (fst p)); [right; discriminate | left; reflexivity].
Qed.

(** So the tick lift also computes the Turing machine's function in the kept
    sense: from the halting tick on, every state is stopped and shows the
    halting tape. *)
Theorem tick_lift_computes_kept :
  thiele_computes_kept bool two_pre tick_lift tick_starts (list Symbol) Tape
    tt tick_input tick_stopped tick_output (tm_computes delta).
Proof.
  apply (proj1 (computes_iff_kept bool two_pre tick_lift tick_starts (list Symbol) Tape
                  tt tick_input tick_stopped tick_output (tm_computes delta)
                  tick_stop_permanent tick_stop_decidable)).
  exact tick_lift_computes.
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
