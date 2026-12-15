(* Pair the time to hold an answer alone with its exact penny price.
   The two long distance checks are discharged by the separate replays. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll ch22_mixexact.
Import ListNotations TickCount.

Definition tied s k := exists t, first_arrival s k t /\ the_fewest_ticks_are s 0 k t.

(* Check the whole indexed prefix against the independent penny price list.
   Indexing starts at one. This also rules out a missing intermediate row. *)
Definition agrees p (times : list nat) :=
  forallb (fun kt => (fst kt <=? length (tprices (S p) 0)) &&
                     (snd kt =? psum (tprices (S p) 0) (fst kt))) (indexed times).

Lemma compare_prefix p times :
  agrees p times = true ->
  (forall k t, In (k,t) (indexed times) -> first_arrival (S p) k t) ->
  forall k, 1 <= k <= length times -> tied (S p) k.
Proof.
  intros G A k K.
  assert (I : In (k, nth (k-1) times 0) (indexed times)).
  { unfold indexed.
    replace k with (nth (k-1) (seq 1 (length times)) 0) at 1.
    - rewrite <- combine_nth by apply seq_length.
      apply nth_In. rewrite combine_length, seq_length. lia.
    - rewrite seq_nth by lia. lia. }
  specialize (A _ _ I). unfold agrees in G.
  apply forallb_forall with (x:=(k, nth (k-1) times 0)) in G; auto.
  cbn [fst snd] in G. rewrite andb_true_iff, Nat.leb_le, Nat.eqb_eq in G.
  exists (nth (k-1) times 0). split; auto. rewrite (proj2 G).
  apply read_off_the_list. lia.
Qed.

Theorem two_and_three :
  (forall k, 1 <= k <= 3 -> tied 2 k) /\
  (forall k, 1 <= k <= 7 -> tied 3 k).
Proof.
  split.
  - apply (compare_prefix 1 [1;2;4]); [reflexivity|exact first_arrivals_for_two_registers].
  - apply (compare_prefix 2 [1;2;3;5;7;9;13]); [reflexivity|exact first_arrivals_for_three_registers].
Qed.

Theorem four size row find : ClockLayers.check_four size row find = true ->
  forall k, 1 <= k <= 15 -> tied 4 k.
Proof.
  intro C. apply (compare_prefix 3 [1;2;3;4;6;8;10;12;14;16;20;24;28;32;38]).
  - vm_compute. reflexivity.
  - exact (ClockLayers.four_clock_exact _ _ _ C).
Qed.

Definition faster k a b :=
  first_arrival 5 k a /\ the_fewest_ticks_are 5 0 k b /\ a < b.

Theorem first_split :
  (forall k t, In (k,t) PairReduction.five_times -> first_arrival 5 k t) ->
  (forall k, 1 <= k <= 28 -> tied 5 k) /\
  faster 29 89 91 /\ faster 30 97 99 /\ faster 31 105 109.
Proof.
  intro A. split.
  - apply (compare_prefix 4 [1;2;3;4;5;7;9;11;13;15;17;19;21;23;25;
                              29;33;37;41;45;49;53;57;61;65;71;77;83]).
    + vm_compute. reflexivity.
    + intros k t I. apply A.
      change (In (k,t) (firstn 28 ClockWitness.table5 ++ [(29,89);(30,97);(31,105)])).
      apply in_or_app. left. exact I.
  - split; [|split]; unfold faster; split;
      [apply A; vm_compute; tauto | split; [apply five_penny_clock; vm_compute; tauto|lia]
      |apply A; vm_compute; tauto | split; [apply five_penny_clock; vm_compute; tauto|lia]
      |apply A; vm_compute; tauto | split; [apply five_penny_clock; vm_compute; tauto|lia]].
Qed.
