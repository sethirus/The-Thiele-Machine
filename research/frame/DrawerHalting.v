(* SCOPE NOTE: standalone proof scope. This is arithmetic on the board of
   Chapter 16: it assumes one arrival per labelled arrow and a drawer limit,
   and derives the least number of settings and its growth per tick. *)
(** Chapter 16, "What if a clerk can keep drawing new stops?" (monograph/point_at_handoff.tex).

    The board for a program and its input: one new stop per program step, a single way forward
    until the program halts.  If it halts at step [s], a single final lamp carries [K+1]
    differently labelled waiting arrows back to itself.  A drawer setting may hold at most [K]
    arrivals.  We prove:

    - [least_drawer]: from [x] settings the final lamp gets [(K+1) x] arrivals and the least
      number of settings holding them is [grow K x], the rounded-up quotient;
    - [grow_gains]: for [x >= 1] that is at least [x+1]: one more setting per tick;
    - [bounded_iff_runs_forever]: the drawer stays bounded over all ticks exactly when the
      program never halts.

    So a test answering "does a finite drawer suffice?" on boards given this way answers whether
    the supplied program halts; Turing's halting theorem (cited in the book) rules such a test
    out.  Closed under the global context. *)
From Coq Require Import Arith Lia.

Definition grow (K x : nat) : nat := (x * (K + 1) + (K - 1)) / K.

Lemma grow_holds : forall K x, 1 <= K -> x * (K + 1) <= K * grow K x.
Proof.
  intros K x HK. unfold grow.
  pose proof (Nat.div_mod (x * (K + 1) + (K - 1)) K ltac:(lia)) as E.
  pose proof (Nat.mod_upper_bound (x * (K + 1) + (K - 1)) K ltac:(lia)) as M. lia.
Qed.

Lemma grow_least : forall K x y, 1 <= K -> x * (K + 1) <= K * y -> grow K x <= y.
Proof.
  intros K x y HK H. unfold grow.
  apply Nat.lt_succ_r. apply Nat.Div0.div_lt_upper_bound; lia.
Qed.

(** [grow K x] is the least number of settings holding [(K+1) x] arrivals at [K] per setting. *)
Theorem least_drawer : forall K x, 1 <= K ->
  x * (K + 1) <= K * grow K x /\ forall y, x * (K + 1) <= K * y -> grow K x <= y.
Proof. intros K x HK. split; [apply grow_holds | intros; apply grow_least]; auto. Qed.

(** Too many to fit back into [x] settings: [(K+1) x > K x] when [x >= 1]. *)
Theorem too_many : forall K x, 1 <= x -> K * x < x * (K + 1).
Proof. intros; nia. Qed.

Theorem grow_gains : forall K x, 1 <= K -> 1 <= x -> x + 1 <= grow K x.
Proof.
  intros K x HK Hx. unfold grow. apply Nat.div_le_lower_bound; lia.
Qed.

Fixpoint after (K n : nat) : nat :=
  match n with 0 => 1 | S m => grow K (after K m) end.

Lemma after_ge : forall K n, 1 <= K -> n + 1 <= after K n.
Proof.
  intros K n HK. induction n as [|n IH]; simpl; [lia|].
  pose proof (grow_gains K (after K n) HK ltac:(lia)). lia.
Qed.

(** Least drawer size at tick [t]: one setting while the run has a single history;
    after halting at step [s] the final lamp's settings grow by [grow] each tick. *)
Definition drawer (K : nat) (h : option nat) (t : nat) : nat :=
  match h with
  | None => 1
  | Some s => if t <=? s then 1 else after K (t - s)
  end.

Theorem bounded_iff_runs_forever : forall K h, 1 <= K ->
  (exists B, forall t, drawer K h t <= B) <-> h = None.
Proof.
  intros K h HK. split.
  - intros [B HB]. destruct h as [s|]; [|reflexivity]. exfalso.
    specialize (HB (s + B + 1)). unfold drawer in HB.
    destruct (Nat.leb_spec (s + B + 1) s); [lia|].
    replace (s + B + 1 - s) with (B + 1) in HB by lia.
    pose proof (after_ge K (B + 1) HK). lia.
  - intros ->. exists 1. intros t. simpl. lia.
Qed.

Print Assumptions bounded_iff_runs_forever.
Print Assumptions least_drawer.
