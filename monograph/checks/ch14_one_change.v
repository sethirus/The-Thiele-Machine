(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its guesses and its lists as functions on the Coq standard library
   alone and does not import the foundation chain. *)
(** Chapter fourteen: the bottom rung of Ershov's ladder.

    Putnam and Gold looked at questions a machine answers by guessing and
    revising, where the answer is whatever the guesses finally settle on, and
    Ershov sorted those by how many changes the guesses are allowed.  Allow
    one change, from no to yes, and you get exactly the sets a program can
    list.  The chapter checks it both ways.  If a program lists the set,
    guess no for every number and switch to yes when the number shows up on
    the list.  Going back, if every guess flips at most once, from no to yes,
    run all the guessing side by side and write a number down the moment its
    guess says yes.

    A guesser answers yes or no for each number at each stage.  It's allowed
    one change, from no to yes, when every number's guesses start at no and
    change at most once ([one_change]).  The set it gives is the numbers
    whose guesses finally settle on yes ([gives]).  A list writes one number
    or nothing in each slot, and it lists a set when the set's members are
    exactly the numbers it writes ([lists]).

    A program here is a function written in Gallina, which a computer runs.
    Each direction builds the one from the other by the chapter's recipe,
    and each answer of the one built is worked out from finitely many
    answers of the one it's built from: a guess at stage t reads the first
    t entries of the list, and a slot of the list reads two guesses.  So
    whatever runs the one runs the other.

      one_change_means_yes_stays_yes
                     guesses that start at no change at most once exactly
                     when a yes is never followed by a no.
      with_one_change_settling_on_yes_is_saying_yes_once
                     for such guesses, settling on yes is saying yes at
                     some stage.
      with_one_change_the_rest_say_no_at_every_stage
                     and a number whose guesses don't settle on yes gets no
                     at every stage, so its guesses settle on no.
      a_list_gives_guesses_with_one_change
                     guessing from a list changes at most once, from no to
                     yes, and gives the set the list lists.
      guesses_with_one_change_give_a_list
                     running guesses with one change side by side lists the
                     set they give.
      each_member_is_written_down_once
                     that list writes each member down exactly once.
      one_change_from_no_to_yes_gives_exactly_the_sets_a_program_can_list
                     both ways together.
      each_guess_reads_finitely_many_entries,
      each_entry_reads_two_guesses
                     what each answer of the built one reads. *)

From Coq Require Import List Bool Arith Lia.
From Coq Require Arith.Cantor.
Import ListNotations.

(** A guesser's answer for a number at a stage. *)
Definition guesser := nat -> nat -> bool.

(** How many times the guesses on n change between stages 0 and T. *)
Fixpoint changes (g : guesser) (n T : nat) : nat :=
  match T with
  | 0 => 0
  | S T' => changes g n T' + (if Bool.eqb (g n T') (g n (S T')) then 0 else 1)
  end.

(** One change, from no to yes: every number's guesses start at no and
    change at most once. *)
Definition one_change (g : guesser) : Prop :=
  forall n, g n 0 = false /\ forall T, changes g n T <= 1.

(** The guesses on n finally settle on yes. *)
Definition settles_on_yes (g : guesser) (n : nat) : Prop :=
  exists T, forall t, T <= t -> g n t = true.

(** The set the guesses give: the numbers whose guesses settle on yes. *)
Definition gives (g : guesser) (A : nat -> Prop) : Prop :=
  forall n, A n <-> settles_on_yes g n.

(** A list: one number, or nothing, in each slot. *)
Definition listing := nat -> option nat.

Definition lists (e : listing) (A : nat -> Prop) : Prop :=
  forall n, A n <-> exists k, e k = Some n.

(** Whether a slot shows the number n. *)
Definition shows (n : nat) (entry : option nat) : bool :=
  match entry with Some m => Nat.eqb m n | None => false end.

(** Guess no for every number, and switch to yes once it shows up among the
    first t entries of the list. *)
Definition guess_from (e : listing) : guesser :=
  fun n t => existsb (fun k => shows n (e k)) (seq 0 t).

(** All the guessing side by side: slot k is number n at stage t, for the
    pair (n, t) that the Cantor count gives k, and it writes n down at the
    moment its guess turns from no to yes. *)
Definition list_from (g : guesser) : listing :=
  fun k => let '(n, t) := Cantor.of_nat k in
           if negb (g n t) && g n (S t) then Some n else None.

(* ---------- one change, from no to yes ---------- *)

Lemma a_yes_after_a_start_at_no_is_a_change : forall (g : guesser) n t,
  g n 0 = false -> g n t = true -> 1 <= changes g n t.
Proof.
  intros g n t H0. induction t as [| t IH]; intros Ht; [congruence |].
  simpl. destruct (g n t) eqn:Et.
  - specialize (IH eq_refl). lia.
  - rewrite Ht. simpl. lia.
Qed.

Lemma yes_stays_yes_for_good : forall (g : guesser) n,
  (forall t, g n t = true -> g n (S t) = true) ->
  forall t u, t <= u -> g n t = true -> g n u = true.
Proof.
  intros g n Hm t u Hle. induction Hle as [| u Hle IH]; [auto |].
  intros Ht. apply Hm, IH, Ht.
Qed.

Theorem one_change_means_yes_stays_yes : forall (g : guesser) n,
  (g n 0 = false /\ forall T, changes g n T <= 1) <->
  (g n 0 = false /\ forall t, g n t = true -> g n (S t) = true).
Proof.
  intros g n. split.
  - intros [H0 Hc]. split; [exact H0 |]. intros t Ht.
    destruct (g n (S t)) eqn:Es; [reflexivity |].
    pose proof (a_yes_after_a_start_at_no_is_a_change g n t H0 Ht) as H1.
    specialize (Hc (S t)). simpl in Hc. rewrite Ht, Es in Hc. simpl in Hc. lia.
  - intros [H0 Hm]. split; [exact H0 |].
    assert (Hcount : forall T, changes g n T = if g n T then 1 else 0).
    { induction T as [| T IH]; [simpl; rewrite H0; reflexivity |].
      simpl. rewrite IH. destruct (g n T) eqn:ET.
      - rewrite (Hm T ET). reflexivity.
      - destruct (g n (S T)); reflexivity. }
    intro T. rewrite Hcount. destruct (g n T); lia.
Qed.

Lemma one_change_never_goes_back : forall (g : guesser) n t u,
  one_change g -> t <= u -> g n t = true -> g n u = true.
Proof.
  intros g n t u Hg. apply yes_stays_yes_for_good.
  apply (proj2 (proj1 (one_change_means_yes_stays_yes g n) (Hg n))).
Qed.

Theorem with_one_change_settling_on_yes_is_saying_yes_once : forall (g : guesser) n,
  one_change g -> (settles_on_yes g n <-> exists t, g n t = true).
Proof.
  intros g n Hg. split.
  - intros [T HT]. exists T. apply HT. lia.
  - intros [t Ht]. exists t. intros u Hu. apply (one_change_never_goes_back g n t u Hg Hu Ht).
Qed.

Theorem with_one_change_the_rest_say_no_at_every_stage : forall (g : guesser) n,
  one_change g -> (~ settles_on_yes g n <-> forall t, g n t = false).
Proof.
  intros g n Hg. rewrite (with_one_change_settling_on_yes_is_saying_yes_once g n Hg). split.
  - intros Hno t. destruct (g n t) eqn:E; [exfalso; apply Hno; exists t; exact E | reflexivity].
  - intros Hall [t Ht]. rewrite Hall in Ht. discriminate.
Qed.

(* ---------- from a list to guesses ---------- *)

Lemma shows_means_written : forall n entry, shows n entry = true <-> entry = Some n.
Proof.
  intros n [m|]; simpl; [rewrite Nat.eqb_eq; split; congruence | split; discriminate].
Qed.

Lemma guess_from_says_yes : forall (e : listing) n t,
  guess_from e n t = true <-> exists k, k < t /\ e k = Some n.
Proof.
  intros e n t. unfold guess_from. rewrite existsb_exists. split.
  - intros [k [Hk Hs]]. apply in_seq in Hk. apply shows_means_written in Hs.
    exists k. split; [lia | exact Hs].
  - intros [k [Hk Hs]]. exists k. split; [apply in_seq; lia | apply shows_means_written; exact Hs].
Qed.

Lemma guess_from_next_stage : forall (e : listing) n t,
  guess_from e n (S t) = guess_from e n t || shows n (e t).
Proof.
  intros e n t. unfold guess_from. rewrite seq_S, existsb_app. simpl.
  rewrite orb_false_r. reflexivity.
Qed.

Theorem a_list_gives_guesses_with_one_change : forall (e : listing) A,
  lists e A -> one_change (guess_from e) /\ gives (guess_from e) A.
Proof.
  intros e A He.
  assert (Hg : one_change (guess_from e)).
  { intro n. apply one_change_means_yes_stays_yes. split; [reflexivity |].
    intros t Ht. rewrite guess_from_next_stage, Ht. reflexivity. }
  split; [exact Hg |]. intro n.
  rewrite (with_one_change_settling_on_yes_is_saying_yes_once _ n Hg), (He n). split.
  - intros [k Hk]. exists (S k). apply guess_from_says_yes. exists k. split; [lia | exact Hk].
  - intros [t Ht]. apply guess_from_says_yes in Ht as [k [_ Hk]]. exists k. exact Hk.
Qed.

(* ---------- from guesses to a list ---------- *)

Lemma a_yes_has_a_moment : forall (g : guesser) n t,
  g n 0 = false -> g n t = true -> exists t0, g n t0 = false /\ g n (S t0) = true.
Proof.
  intros g n t H0. induction t as [| t IH]; intros Ht; [congruence |].
  destruct (g n t) eqn:Et; [apply IH; reflexivity | exists t; split; [exact Et | exact Ht]].
Qed.

Lemma list_from_writes : forall (g : guesser) k n,
  list_from g k = Some n <->
  exists t, Cantor.of_nat k = (n, t) /\ g n t = false /\ g n (S t) = true.
Proof.
  intros g k n. unfold list_from. destruct (Cantor.of_nat k) as [m t]. split.
  - destruct (g m t) eqn:E1, (g m (S t)) eqn:E2; simpl; intro H; try discriminate.
    injection H as <-. exists t. auto.
  - intros [t' [Heq [E1 E2]]]. injection Heq as <- <-. rewrite E1, E2. reflexivity.
Qed.

Theorem guesses_with_one_change_give_a_list : forall (g : guesser) A,
  one_change g -> gives g A -> lists (list_from g) A.
Proof.
  intros g A Hg HA n. rewrite (HA n), (with_one_change_settling_on_yes_is_saying_yes_once g n Hg). split.
  - intros [t Ht]. destruct (a_yes_has_a_moment g n t (proj1 (Hg n)) Ht) as [t0 [E1 E2]].
    exists (Cantor.to_nat (n, t0)). apply list_from_writes. exists t0.
    split; [apply Cantor.cancel_of_to | split; [exact E1 | exact E2]].
  - intros [k Hk]. apply list_from_writes in Hk as [t [_ [_ E2]]]. exists (S t). exact E2.
Qed.

Theorem each_member_is_written_down_once : forall (g : guesser) k k' n,
  one_change g -> list_from g k = Some n -> list_from g k' = Some n -> k = k'.
Proof.
  intros g k k' n Hg Hk Hk'.
  apply list_from_writes in Hk as [t [Ek [F1 T1]]].
  apply list_from_writes in Hk' as [t' [Ek' [F2 T2]]].
  assert (t = t').
  { destruct (Nat.lt_trichotomy t t') as [Hlt | [Heq | Hgt]]; [| exact Heq |].
    - pose proof (one_change_never_goes_back g n (S t) t' Hg Hlt T1). congruence.
    - pose proof (one_change_never_goes_back g n (S t') t Hg Hgt T2). congruence. }
  subst t'. apply Cantor.of_nat_inj. congruence.
Qed.

Theorem one_change_from_no_to_yes_gives_exactly_the_sets_a_program_can_list :
  forall A : nat -> Prop,
  (exists g, one_change g /\ gives g A) <-> (exists e, lists e A).
Proof.
  intros A. split.
  - intros [g [Hg HA]]. exists (list_from g). apply guesses_with_one_change_give_a_list; assumption.
  - intros [e He]. exists (guess_from e). apply a_list_gives_guesses_with_one_change. exact He.
Qed.

(* ---------- what each answer of the built one reads ---------- *)

Theorem each_guess_reads_finitely_many_entries : forall (e e' : listing) n t,
  (forall k, k < t -> e k = e' k) -> guess_from e n t = guess_from e' n t.
Proof.
  intros e e' n t. induction t as [| t IH]; intros Hsame; [reflexivity |].
  rewrite !guess_from_next_stage, IH by (intros k Hk; apply Hsame; lia).
  rewrite (Hsame t) by lia. reflexivity.
Qed.

Theorem each_entry_reads_two_guesses : forall (g g' : guesser) k n t,
  Cantor.of_nat k = (n, t) -> g n t = g' n t -> g n (S t) = g' n (S t) ->
  list_from g k = list_from g' k.
Proof.
  intros g g' k n t Hk H1 H2. unfold list_from. rewrite Hk, H1, H2. reflexivity.
Qed.

Print Assumptions a_yes_after_a_start_at_no_is_a_change.
Print Assumptions yes_stays_yes_for_good.
Print Assumptions one_change_means_yes_stays_yes.
Print Assumptions one_change_never_goes_back.
Print Assumptions with_one_change_settling_on_yes_is_saying_yes_once.
Print Assumptions with_one_change_the_rest_say_no_at_every_stage.
Print Assumptions shows_means_written.
Print Assumptions guess_from_says_yes.
Print Assumptions guess_from_next_stage.
Print Assumptions a_list_gives_guesses_with_one_change.
Print Assumptions a_yes_has_a_moment.
Print Assumptions list_from_writes.
Print Assumptions guesses_with_one_change_give_a_list.
Print Assumptions each_member_is_written_down_once.
Print Assumptions one_change_from_no_to_yes_gives_exactly_the_sets_a_program_can_list.
Print Assumptions each_guess_reads_finitely_many_entries.
Print Assumptions each_entry_reads_two_guesses.
