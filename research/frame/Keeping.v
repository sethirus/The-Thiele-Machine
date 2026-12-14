(** Check the claims that quantify over mixed strings of closing instructions.
    Equality of infinite strings is pointwise throughout. *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Require ch00_the_point ch00_free_room.
Require Import ch00_two_sides.

Fixpoint run_list (moves : list closing) (x : kept) :=
  match moves with
  | [] => x
  | c :: rest => run_list rest (closes_over c x)
  end.

Lemma list_length moves x :
  length (snd (run_list moves x)) = length moves + length (snd x).
Proof.
  revert x. induction moves as [|c rest IH]; intro x; [reflexivity|].
  simpl run_list. rewrite IH, (proj1 (one_more_dot_every_tick c x)). simpl. lia.
Qed.

Lemma distinct_times early late x : length early < length late ->
  run_list early x <> run_list late x.
Proof.
  intros H E. pose proof (list_length early x) as A.
  rewrite E, list_length in A. lia.
Qed.

Lemma list_recovers c x :
  (hd open_both (snd (closes_over c x)), tl (snd (closes_over c x))) = x.
Proof. destruct x. reflexivity. Qed.

Lemma no_list_predecessor c w : fst (closes_over c w) <> open_both.
Proof. destruct w as [[] l], c; discriminate. Qed.

Lemma list_keeps moves x : fst x <> open_both -> fst (run_list moves x) = fst x.
Proof.
  revert x. induction moves as [|c rest IH]; intros x H; [reflexivity|].
  simpl run_list. rewrite IH by apply no_list_predecessor.
  destruct x as [[] l], c; simpl in *; congruence.
Qed.

Import OpenOrigin.

Lemma string_keeps moves x : edge x <> open_both -> edge (walk moves x) = edge x.
Proof.
  revert x. induction moves as [|c rest IH]; intros x H; [reflexivity|].
  simpl walk. rewrite IH; rewrite shut_it_stays_shut by assumption; auto.
Qed.

Lemma string_distinct_times early late x : edge x = open_both ->
  length early < length late ->
  walk early x (length early) <> walk late x (length early).
Proof.
  intros H Lt E. apply (proj1 (prefix_shut late x) _ Lt).
  rewrite <- E. replace (length early) with (length early + 0) by lia.
  rewrite (proj2 (prefix_shut early x)). exact H.
Qed.

Lemma clock_decoder c x :
  snd (count_step c x) / 3 = snd x /\
  snd (count_step c x) mod 3 = code (fst x).
Proof.
  change ((3 * snd x + code (fst x)) / 3 = snd x /\
          (3 * snd x + code (fst x)) mod 3 = code (fst x)).
  assert (H : code (fst x) < 3) by (destruct (fst x); simpl; lia).
  split; symmetry.
  - apply Nat.div_unique with (r := code (fst x)); auto.
  - apply Nat.mod_unique with (q := snd x); auto.
Qed.

Lemma window (x : two_way) (s : latch_state) (K : nat) :
  (forall k, 1 <= k <= K -> slides k x 0%Z = s) <->
  (forall k, 1 <= k <= K -> x (- Z.of_nat k)%Z = s).
Proof. split; intros H k Hk; specialize (H k Hk);
  rewrite after_k_ticks_the_dot_is_what_sat_k_places_out in *; auto. Qed.

Lemma window_forever x s :
  (forall k, 1 <= k -> slides k x 0%Z = s) <->
  (forall k, 1 <= k -> x (- Z.of_nat k)%Z = s).
Proof. split; intros H k Hk; specialize (H k Hk);
  rewrite after_k_ticks_the_dot_is_what_sat_k_places_out in *; auto. Qed.

Module Price.
Import ch00_the_point.
Lemma unit_price c : ax_cost bool two_pre point_one c = 1.
Proof. reflexivity. Qed.
Lemma clock_hole n : ax_step bool two_pre up_line n tt <> 0.
Proof. discriminate. Qed.
Lemma two_slips :
  (close open_both close_is, 7 + ax_cost bool two_pre point_one close_is) = (closed_is,8) /\
  (close closed_is close_is, 7 + ax_cost bool two_pre point_one close_is) = (closed_is,8).
Proof. split; reflexivity. Qed.
End Price.

(** A finite carrier is given by a list of all its elements, without repeats.
    We do not need an equality test on its elements. *)
Lemma finite_collision (A B : Type) (f : A -> A) (G : A * B -> A * B)
    (states : list B) (distinct : NoDup states) (full : forall b, In b states)
    (nonempty : states <> []) (tracks : forall a b, fst (G (a,b)) = f a)
    (x y : A) (different : x <> y) (merge : f x = f y) :
  ~ (forall u v, G u = G v -> u = v).
Proof.
  intro inj.
  assert (H : NoDup [x;y]).
  { repeat constructor; simpl; intuition congruence. }
  destruct (ch00_free_room.k_ways_need_k_times_the_room A B G [x;y] states
    (f y) H distinct (fun a b _ _ => inj a b)) as [_ [_ count]].
  - intros a b Ha Hb. rewrite tracks. destruct Ha as [<-|[<-|[]]]; auto.
  - specialize (count states (fun a b _ _ => full _)).
    destruct states; [contradiction|]. simpl in count. lia.
Qed.

Lemma two_slips_look_alike c :
  exists x y, edge x <> edge y /\
    edge (point_goes_in c x) = edge (point_goes_in c y).
Proof.
  exists (fun _ => open_both), (fun _ => close open_both c).
  destruct c; split; [discriminate|reflexivity|discriminate|reflexivity].
Qed.

Lemma yes_forever moves (x : whole latch_state) :
  (forall n, x n = closed_is) -> forall n, walk moves x n = closed_is.
Proof.
  revert x. induction moves as [|c rest IH]; intros x Hx; [exact Hx|].
  simpl walk. apply IH. intros [|k].
  - change (close (x 0) c = closed_is). rewrite Hx. reflexivity.
  - exact (Hx k).
Qed.

(** The reported answer alone carries no label identifying a visitor. *)
Lemma report_alone (A R : Type) (a : A) (read : A -> R) :
  ~ exists decide : R -> bool, forall visitor : bool,
    decide (read (fst (a, visitor))) = visitor.
Proof.
  intros [dec H]. specialize (H true) as T. specialize (H false). simpl in *. congruence.
Qed.
