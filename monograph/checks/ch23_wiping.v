(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** Chapter twenty-three: putting a square back to blank, round after round.
    Coq 8.18, standard library only, no axioms.

    Two ways to do the job.

    Writing blank over whatever is there.  One square, any number of rounds,
    and two arrows meet every time.

      a_wipe_lands_two_on_one     mark and blank both go to blank
      a_wipe_clears_every_round   whatever is dropped on the square, round
                                  after round, it is blank after each wipe

    Losing nothing.  The machine is two parts side by side: the part K that
    has to end up cleared and the rest Z, which starts known.  The whole run,
    however many steps, is a map f on the pairs that never sends two pairs to
    one.

      clearing_takes_room         if the run leaves K at one known content
                                  from every content it could have started
                                  with, the rest has at least as many states
                                  as K had possible contents
      n_bits_take_n_blank_bits    counted in bits: 2^n contents cleared into
                                  a rest of 2^F states needs n <= F
      a_swap_clears_it            with a rest as big as the part and blank,
                                  swapping the two loses nothing and leaves
                                  the part blank: n blank bits are enough *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(* ---------- writing blank over whatever is there ---------- *)
Definition wipe (b : bool) : bool := andb b false.

Theorem a_wipe_lands_two_on_one : wipe true = wipe false /\ true <> false.
Proof. split; [reflexivity | discriminate]. Qed.

Lemma a_wipe_leaves_blank : forall b, wipe b = false.
Proof. intros [|]; reflexivity. Qed.

(* each round something is dropped on the square, then the square is wiped *)
Fixpoint rounds (dropped : list bool) (square : bool) : bool :=
  match dropped with
  | [] => square
  | b :: later => rounds later (wipe b)
  end.

Theorem a_wipe_clears_every_round : forall dropped,
  rounds dropped false = false.
Proof.
  induction dropped as [|b later IH]; simpl; [reflexivity|].
  rewrite a_wipe_leaves_blank. exact IH.
Qed.

(* ---------- losing nothing ---------- *)
Lemma different_starts_different_ends :
  forall (A B : Type) (g : A -> B) (l : list A),
  NoDup l -> (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup (map g l).
Proof.
  intros A B g l Hnd. induction Hnd as [|a l Hna Hnd IH]; intro Hinj; simpl.
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hyl]].
      assert (y = a) by (apply Hinj; [right; exact Hyl | left; reflexivity | exact Hy]).
      subst. contradiction.
    + apply IH. intros x y Hx Hy. apply Hinj; right; assumption.
Qed.

Section NothingLost.
  Variables K Z : Type.
  Variable f : K * Z -> K * Z.                 (* the whole run *)
  Hypothesis f_loses_nothing : forall p q, f p = f q -> p = q.
  Variable contents : list K.                  (* what the part could start with *)
  Hypothesis contents_differ : NoDup contents.
  Variable rest_states : list Z.               (* every state the rest has *)
  Hypothesis rest_states_all : forall z, In z rest_states.
  Variable k0 : K.                             (* cleared *)
  Variable z0 : Z.                             (* the rest starts known *)
  Hypothesis cleared : forall k, In k contents -> fst (f (k, z0)) = k0.

  Theorem clearing_takes_room : length contents <= length rest_states.
  Proof.
    rewrite <- (map_length (fun k => snd (f (k, z0))) contents).
    apply NoDup_incl_length.
    - apply different_starts_different_ends; [exact contents_differ|].
      intros x y Hx Hy Hsnd.
      assert (E : f (x, z0) = f (y, z0)).
      { rewrite (surjective_pairing (f (x, z0))), (surjective_pairing (f (y, z0))).
        rewrite (cleared x Hx), (cleared y Hy). simpl in Hsnd. rewrite Hsnd. reflexivity. }
      apply f_loses_nothing in E. congruence.
    - intros z _. apply rest_states_all.
  Qed.

  Corollary n_bits_take_n_blank_bits : forall n F,
    length contents = 2 ^ n -> length rest_states = 2 ^ F -> n <= F.
  Proof.
    intros n F Hn HF. pose proof clearing_takes_room as H. rewrite Hn, HF in H.
    apply (Nat.pow_le_mono_r_iff 2); [lia | exact H].
  Qed.
End NothingLost.

(* the part and a rest of the same size: trade them *)
Definition swap {K : Type} (p : K * K) : K * K := (snd p, fst p).

Theorem a_swap_clears_it : forall (K : Type) (blank : K),
  (forall p q : K * K, swap p = swap q -> p = q) /\
  (forall k, fst (swap (k, blank)) = blank) /\
  (forall k, snd (swap (k, blank)) = k).
Proof.
  intros K blank. split; [|split].
  - intros [a b] [c d] H. unfold swap in H. simpl in H. congruence.
  - intro k. reflexivity.
  - intro k. reflexivity.
Qed.

Print Assumptions a_wipe_lands_two_on_one.
Print Assumptions a_wipe_clears_every_round.
Print Assumptions clearing_takes_room.
Print Assumptions n_bits_take_n_blank_bits.
Print Assumptions a_swap_clears_it.
