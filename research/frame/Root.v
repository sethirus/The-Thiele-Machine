(* What every Thiele machine obeys about room.

   The three parts are stated for the machine itself, for any reading in
   any preorder and any set of instructions.

     no_return        once a run has carried the reading out of the
                      down-set of where it began, no later run comes back
                      to that state.
     toll_on_the_merge
                      a finite room that holds the starts and is closed
                      under the instructions contains a move that raises
                      the reading, costs at least 1 and sends two states of
                      the room to one.
     room_for_turns   if no instruction ever sends two states to one, then
                      some start and some word have pairwise different
                      states after 0, 1, ..., T turns of the word, so a
                      room that holds them has more than T places.
     rises_counted    for a reading in whole numbers, the number of raising
                      steps of a run is at most the amount the reading
                      rose, so a reading capped at W rises at most W times
                      ([rises_fit]) and a run that obeys the toll pays for
                      at most as many rises as its bill ([bill_covers]).

   [raise_merges] is the single-instruction form of the second part.  It
   and [no_return] need only a reading that never falls.  [machine_room] is the desk law of ButtonLaw.v read
   on the machine itself, and [no_finite_room] is its [no_stop].  The
   kernel's [ax_growth_exit_merges] is the case in which the room is the
   whole state space ([whole_space]). *)
From Coq Require Import List Bool Lia Arith.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Import ButtonLaw.
Import ListNotations.

Section Root.
Context {A : Type} {P : BPre A} (X : AxSys A P).
Let S := ax_state A P X.
Let I := ax_instr A P X.
Let read := ax_rec A P X.
Let step := ax_step A P X.

(* A room is a list of states.  It is closed under an instruction when the
   instruction never leaves it, and the instruction keeps the room apart
   when no two of its states are sent to one. *)
Definition closed_under (row : list S) (i : I) : Prop :=
  forall s, In s row -> In (step s i) row.
Definition closed (row : list S) : Prop := forall i, closed_under row i.
Definition keeps_apart (row : list S) (i : I) : Prop :=
  forall b c, In b row -> In c row -> step b i = step c i -> b = c.

Lemma closed_run (row : list S) : closed row ->
  forall w s, In s row -> In (ax_run (X:=X) w s) row.
Proof.
  intros cl w. induction w as [|i w IH]; intros s hs; simpl; auto.
  apply IH, cl, hs.
Qed.

(* Growth alone: a raising instruction merges inside any finite room it
   does not leave. *)
Theorem raise_merges (row : list S) (s : S) (i : I) :
  ax_grows (X:=X) -> NoDup row -> closed_under row i -> In s row ->
  ax_exits (X:=X) s i -> ~ keeps_apart row i.
Proof.
  intros grows nd cl hs ex apart.
  set (a := read (step s i)).
  set (above := filter (fun t => bp_leb A P a (read t)) row).
  assert (spec : forall t, In t above <-> In t row /\ bp_le P a (read t)).
  { intro t. unfold above. rewrite filter_In. reflexivity. }
  assert (out : ~ In s above).
  { intro h. apply spec in h. exact (ex (proj2 h)). }
  assert (distinct : NoDup (s :: above)).
  { constructor; [exact out | apply NoDup_filter; exact nd]. }
  assert (old : incl (s :: above) row).
  { intros t [<-|ht]; [exact hs | exact (proj1 (proj1 (spec t) ht))]. }
  assert (image : NoDup (map (fun t => step t i) (s :: above))).
  { apply ax_NoDup_map_inj; [|exact distinct].
    intros x y hx hy e. exact (apart x y (old _ hx) (old _ hy) e). }
  assert (lands : incl (map (fun t => step t i) (s :: above)) above).
  { intros y hy. apply in_map_iff in hy. destruct hy as (t & <- & ht).
    apply spec. split; [apply cl, old, ht|].
    destruct ht as [<-|ht]; [apply bp_le_refl|].
    eapply bp_le_trans; [exact (proj2 (proj1 (spec t) ht)) | apply grows]. }
  pose proof (NoDup_incl_length image lands) as bad.
  rewrite map_length in bad. simpl in bad. lia.
Qed.

(* The kernel's statement is the case of the whole state space. *)
Corollary whole_space (all : list S) (s : S) (i : I) :
  ax_finite X all -> ax_grows (X:=X) -> ax_exits (X:=X) s i ->
  ~ ax_step_injective X i.
Proof.
  intros [nd every] grows ex inj.
  apply (raise_merges all s i grows nd); auto.
  - intros t _. apply every.
  - intros b c _ _ e. exact (inj b c e).
Qed.

(* Growth alone: a reading that never falls rises along every run, and a
   run that has raised it cannot be followed back to where it began. *)
Lemma run_rises : ax_grows (X:=X) -> forall (w : list I) (s : S),
  bp_le P (read s) (read (ax_run (X:=X) w s)).
Proof.
  intros grows w. induction w as [|i w IH]; intro s; simpl.
  - apply bp_le_refl.
  - eapply bp_le_trans; [apply grows | apply IH].
Qed.

Theorem no_return (x : S) (w u : list I) :
  ax_grows (X:=X) ->
  ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->
  ax_run (X:=X) u (ax_run (X:=X) w x) <> x.
Proof.
  intros grows up back. apply up.
  pose proof (run_rises grows u (ax_run (X:=X) w x)) as le.
  rewrite back in le. exact le.
Qed.

Variable starts : S -> Prop.
Variable H : ax_thiele X starts.

Let grows : ax_grows (X:=X) := proj1 (proj2 H).

(* A run that raises the reading has a step that raises it. *)
Lemma raising_step (w : list I) : forall x,
  ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->
  exists u i v, w = u ++ i :: v /\ ax_exits (X:=X) (ax_run (X:=X) u x) i.
Proof.
  induction w as [|i w IH]; intros x up; simpl in up.
  - exfalso. apply up, bp_le_refl.
  - destruct (bp_leb A P (read (step x i)) (read x)) eqn:here.
    + destruct (IH (step x i)) as (u & j & v & e & ex).
      { intro le. apply up. eapply bp_le_trans; [exact le | exact here]. }
      exists (i :: u), j, v. split; [simpl; rewrite e; reflexivity | exact ex].
    + exists [], i, w. split; [reflexivity|].
      unfold ax_exits, bp_le. simpl. fold step read. rewrite here. discriminate.
Qed.

Theorem toll_on_the_merge (row : list S) :
  NoDup row -> closed row -> (forall x, starts x -> In x row) ->
  exists s i, In s row /\ ax_exits (X:=X) s i /\
    ax_cost A P X i >= 1 /\ ~ keeps_apart row i.
Proof.
  intros nd cl begin.
  destruct (proj2 (proj2 H)) as (x & w & start & up).
  destruct (raising_step w x up) as (u & i & v & _ & ex).
  exists (ax_run (X:=X) u x), i.
  assert (inside : In (ax_run (X:=X) u x) row) by (apply closed_run; auto).
  repeat split; auto.
  - exact (proj1 H _ _ ex).
  - exact (raise_merges row _ i grows nd (cl i) inside ex).
Qed.

(* The desk law's [no_stop], with the machine as its own realization. *)
Theorem no_finite_room (row : list S) :
  NoDup row -> closed row -> (forall x, starts x -> In x row) ->
  (forall i, keeps_apart row i) -> False.
Proof.
  intros nd cl begin apart.
  apply (no_stop X starts H (fun s => s) step row nd).
  - intros x hx. exists x. auto.
  - intros b hb i. exact (cl i b hb).
  - reflexivity.
  - intros b c hb hc i. exact (apart i b c hb hc).
Qed.

(* The desk law's count, with the machine as its own realization. *)
Theorem machine_room (T : nat) (rows : nat -> list S) :
  (forall t, t <= T -> NoDup (rows t)) ->
  (forall x, starts x -> In x (rows 0)) ->
  (forall t, t < T -> incl (rows t) (rows (Datatypes.S t))) ->
  (forall t, t < T -> forall s, In s (rows t) -> forall i,
     In (step s i) (rows (Datatypes.S t))) ->
  (forall t, t < T -> forall i, keeps_apart (rows t) i) ->
  length (rows 0) + T <= length (rows T).
Proof.
  intros nd begin old next apart.
  apply (whole_room X starts H (fun s => s) step T rows nd); auto.
  - intros x hx. exists x. auto.
  - intros t lt b c hb hc i. exact (apart t lt i b c hb hc).
Qed.

(* Turns of one word. *)
Fixpoint turns (w : list I) (n : nat) (s : S) : S :=
  match n with
  | 0 => s
  | Datatypes.S n => ax_run (X:=X) w (turns w n s)
  end.

Lemma turns_shift (w : list I) (n : nat) (s : S) :
  turns w n (ax_run (X:=X) w s) = ax_run (X:=X) w (turns w n s).
Proof. induction n as [|n IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma turns_rise (w : list I) (n : nat) (s : S) :
  bp_le P (read s) (read (turns w n s)).
Proof.
  induction n as [|n IH]; simpl; [apply bp_le_refl|].
  eapply bp_le_trans; [exact IH | apply run_rises, grows].
Qed.

Lemma run_apart (w : list I) :
  (forall i, ax_step_injective X i) ->
  forall b c, ax_run (X:=X) w b = ax_run (X:=X) w c -> b = c.
Proof.
  intros inj. induction w as [|i w IH]; intros b c e; simpl in e; auto.
  exact (inj i b c (IH _ _ e)).
Qed.

Lemma turns_apart (w : list I) (x : S) :
  (forall i, ax_step_injective X i) ->
  ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->
  forall m n, turns w m x = turns w n x -> m = n.
Proof.
  intros inj up.
  assert (later : forall m k, turns w m x <> turns w (m + Datatypes.S k) x).
  { induction m as [|m IH]; intros k e.
    - simpl in e. apply up.
      pose proof (turns_rise w k (ax_run (X:=X) w x)) as le.
      rewrite turns_shift, <- e in le. exact le.
    - simpl in e. exact (IH k (run_apart w inj _ _ e)). }
  intros m n e.
  destruct (lt_eq_lt_dec m n) as [[lt|eq]|gt]; [|exact eq|]; exfalso.
  - apply (later m (n - m - 1)). replace (m + Datatypes.S (n - m - 1)) with n by lia.
    exact e.
  - apply (later n (m - n - 1)). replace (n + Datatypes.S (m - n - 1)) with m by lia.
    symmetry. exact e.
Qed.

Theorem room_for_turns :
  (forall i, ax_step_injective X i) ->
  exists x w, starts x /\
    forall row T, (forall n, n <= T -> In (turns w n x) row) ->
      T + 1 <= length row.
Proof.
  intros inj.
  destruct (proj2 (proj2 H)) as (x & w & start & up).
  exists x, w. split; [exact start|].
  intros row T holds.
  assert (image : NoDup (map (fun n => turns w n x) (seq 0 (T + 1)))).
  { apply ax_NoDup_map_inj; [|apply seq_NoDup].
    intros m n _ _ e. exact (turns_apart w x inj up m n e). }
  assert (lands : incl (map (fun n => turns w n x) (seq 0 (T + 1))) row).
  { intros y hy. apply in_map_iff in hy. destruct hy as (n & <- & hn).
    apply holds. apply in_seq in hn. lia. }
  pose proof (NoDup_incl_length image lands) as count.
  rewrite map_length, seq_length in count. exact count.
Qed.

(* The three parts together. *)
Theorem root :
  (forall x w u, ~ bp_le P (read (ax_run (X:=X) w x)) (read x) ->
     ax_run (X:=X) u (ax_run (X:=X) w x) <> x) /\
  (forall row, NoDup row -> closed row -> (forall x, starts x -> In x row) ->
     exists s i, In s row /\ ax_exits (X:=X) s i /\
       ax_cost A P X i >= 1 /\ ~ keeps_apart row i) /\
  ((forall i, ax_step_injective X i) ->
     exists x w, starts x /\
       forall row T, (forall n, n <= T -> In (turns w n x) row) ->
         T + 1 <= length row).
Proof.
  split; [intros x w u; exact (no_return x w u grows)|].
  split; [exact toll_on_the_merge | exact room_for_turns].
Qed.

End Root.

Section Counted.
Context (X : AxSys nat nat_pre).
Let read := ax_rec nat nat_pre X.

Theorem rises_counted : ax_grows (X:=X) -> forall tr s,
  ax_exit_count (X:=X) tr s + read s <= read (ax_run (X:=X) tr s).
Proof.
  intros grows tr. induction tr as [|i tr IH]; intro s; simpl; [lia|].
  pose proof (proj1 (nat_pre_le _ _) (grows s i)) as up.
  specialize (IH (ax_step nat nat_pre X s i)).
  fold read in up, IH |- *.
  destruct (Nat.leb (read (ax_step nat nat_pre X s i)) (read s)) eqn:here.
  - lia.
  - apply Nat.leb_gt in here. lia.
Qed.

Corollary rises_fit : ax_grows (X:=X) -> forall W tr s,
  read (ax_run (X:=X) tr s) <= W ->
  ax_exit_count (X:=X) tr s <= W - read s.
Proof. intros grows W tr s cap. pose proof (rises_counted grows tr s). lia. Qed.

Corollary bill_covers : ax_a2 (X:=X) -> forall tr s,
  ax_exit_count (X:=X) tr s <= ax_total (X:=X) tr.
Proof. intros toll tr s. exact (ax_cost_ge_exits toll tr s). Qed.

End Counted.

Print Assumptions raise_merges.
Print Assumptions whole_space.
Print Assumptions no_return.
Print Assumptions toll_on_the_merge.
Print Assumptions no_finite_room.
Print Assumptions machine_room.
Print Assumptions room_for_turns.
Print Assumptions root.
Print Assumptions rises_counted.
Print Assumptions rises_fit.
Print Assumptions bill_covers.
