(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** How long a noisy quantum memory keeps.  The two counting steps of chapter
    twenty-one's argument, proved.  The quantum facts the page leans on
    (strong subadditivity, concavity of entropy, monotonicity of relative
    entropy)
    are cited there and are not proved here.

    A set of n things is a list of n yes-or-no marks.  Each thing is kept,
    independently, with chance q.  A quantity f on sets has diminishing
    returns when f(A or B) + f(A and B) <= f(A) + f(B).

      a_share_q_is_kept         If f has diminishing returns and is zero on
                                the empty set, its average over what is kept
                                is at least q times its value on everything.
      the_ticks_run_out         If every one of T ticks adds at least c times
                                e, and all of them together add at most B,
                                then c times T times e is at most B. *)
Require Import Reals List Lra Lia.
Import ListNotations.
Open Scope R_scope.

Fixpoint sumf {T : Type} (g : T -> R) (l : list T) : R :=
  match l with [] => 0 | x :: r => g x + sumf g r end.

Lemma sumf_app : forall (T : Type) (g : T -> R) l1 l2,
  sumf g (l1 ++ l2) = sumf g l1 + sumf g l2.
Proof. intros T g l1 l2. induction l1; simpl; lra. Qed.

Lemma sumf_map : forall (T U : Type) (g : U -> R) (h : T -> U) l,
  sumf g (map h l) = sumf (fun x => g (h x)) l.
Proof. intros T U g h l. induction l; simpl; [reflexivity | rewrite IHl; reflexivity]. Qed.

Lemma sumf_ext : forall (T : Type) (g h : T -> R) l,
  (forall x, g x = h x) -> sumf g l = sumf h l.
Proof. intros T g h l H. induction l; simpl; [reflexivity | rewrite H, IHl; reflexivity]. Qed.

Lemma sumf_scal : forall (T : Type) (g : T -> R) c l,
  sumf (fun x => c * g x) l = c * sumf g l.
Proof. intros T g c l. induction l; simpl; [lra | rewrite IHl; lra]. Qed.

Lemma sumf_plus : forall (T : Type) (g h : T -> R) l,
  sumf (fun x => g x + h x) l = sumf g l + sumf h l.
Proof. intros T g h l. induction l; simpl; [lra | rewrite IHl; lra]. Qed.

(** Every set of n things, and the chance of each being exactly what is kept. *)
Fixpoint sets (n : nat) : list (list bool) :=
  match n with
  | O => [[]]
  | S m => map (cons true) (sets m) ++ map (cons false) (sets m)
  end.

Fixpoint weight (q : R) (J : list bool) : R :=
  match J with
  | [] => 1
  | b :: r => (if b then q else 1 - q) * weight q r
  end.

Definition average (q : R) (n : nat) (f : list bool -> R) : R :=
  sumf (fun J => weight q J * f J) (sets n).

Lemma average_step : forall q n f,
  average q (S n) f =
  q * average q n (fun J => f (true :: J)) + (1 - q) * average q n (fun J => f (false :: J)).
Proof.
  intros q n f. unfold average. simpl sets. rewrite sumf_app, !sumf_map. simpl weight.
  rewrite <- !sumf_scal. f_equal; apply sumf_ext; intro J; lra.
Qed.

Lemma weights_add_to_one : forall q n, sumf (weight q) (sets n) = 1.
Proof.
  intros q n. induction n.
  - simpl. lra.
  - simpl sets. rewrite sumf_app, !sumf_map. simpl weight.
    rewrite !sumf_scal, IHn. lra.
Qed.

Lemma average_shift : forall q n g c,
  average q n (fun J => g J + c) = average q n g + c.
Proof.
  intros q n g c. unfold average.
  rewrite (sumf_ext _ _ (fun J => weight q J * g J + c * weight q J)) by (intro; lra).
  rewrite sumf_plus, sumf_scal, weights_add_to_one. lra.
Qed.

Lemma average_minus : forall q n g c,
  average q n (fun J => g J - c) = average q n g - c.
Proof.
  intros q n g c. unfold average.
  rewrite (sumf_ext _ _ (fun J => weight q J * g J + (- c) * weight q J)) by (intro; lra).
  rewrite sumf_plus, sumf_scal, weights_add_to_one. lra.
Qed.

Fixpoint join (A B : list bool) : list bool :=
  match A, B with a :: A', b :: B' => orb a b :: join A' B' | _, _ => [] end.
Fixpoint meet (A B : list bool) : list bool :=
  match A, B with a :: A', b :: B' => andb a b :: meet A' B' | _, _ => [] end.

Definition diminishing (n : nat) (f : list bool -> R) : Prop :=
  forall A B, length A = n -> length B = n -> f (join A B) + f (meet A B) <= f A + f B.

Lemma join_none_all : forall n, join (repeat false n) (repeat true n) = repeat true n.
Proof. induction n; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.
Lemma meet_none_all : forall n, meet (repeat false n) (repeat true n) = repeat false n.
Proof. induction n; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

Theorem a_share_q_is_kept : forall q, 0 <= q <= 1 ->
  forall n f, diminishing n f -> f (repeat false n) = 0 ->
  q * f (repeat true n) <= average q n f.
Proof.
  intros q Hq n. induction n; intros f Hd H0.
  - unfold average. simpl in *. rewrite H0. lra.
  - rewrite average_step.
    set (c := f (true :: repeat false n)).
    assert (H1 : q * (f (true :: repeat true n) - c) <= average q n (fun J => f (true :: J)) - c).
    { rewrite <- (average_minus q n (fun J => f (true :: J)) c).
      apply (IHn (fun J => f (true :: J) - c)).
      - intros A B HA HB. specialize (Hd (true :: A) (true :: B)). simpl in Hd.
        assert (Hd' := Hd (f_equal S HA) (f_equal S HB)). lra.
      - unfold c. lra. }
    assert (H2 : q * f (false :: repeat true n) <= average q n (fun J => f (false :: J))).
    { apply (IHn (fun J => f (false :: J))).
      - intros A B HA HB. specialize (Hd (false :: A) (false :: B)). simpl in Hd.
        exact (Hd (f_equal S HA) (f_equal S HB)).
      - exact H0. }
    assert (H3 : f (true :: repeat true n) <= c + f (false :: repeat true n)).
    { specialize (Hd (true :: repeat false n) (false :: repeat true n)). simpl in Hd.
      rewrite join_none_all, meet_none_all in Hd.
      assert (L1 : length (repeat false n) = n) by apply repeat_length.
      assert (L2 : length (repeat true n) = n) by apply repeat_length.
      specialize (Hd (f_equal S L1) (f_equal S L2)).
      simpl in H0. unfold c. lra. }
    simpl repeat.
    set (X := f (true :: repeat true n)) in *. set (Y := f (false :: repeat true n)) in *.
    set (a1 := average q n (fun J => f (true :: J))) in *.
    set (a0 := average q n (fun J => f (false :: J))) in *.
    assert (P1 : 0 <= q * (a1 - c - q * (X - c))) by (apply Rmult_le_pos; lra).
    assert (P2 : 0 <= (1 - q) * (a0 - q * Y)) by (apply Rmult_le_pos; lra).
    assert (P3 : 0 <= q * ((1 - q) * (c + Y - X)))
      by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
    nra.
Qed.

Theorem the_ticks_run_out : forall (T : nat) (c e B : R) (added : nat -> R),
  (forall t, (t < T)%nat -> c * e <= added t) ->
  sumf added (seq 0 T) <= B ->
  c * INR T * e <= B.
Proof.
  intros T c e B added Hle Hsum.
  assert (H : INR T * (c * e) <= sumf added (seq 0 T)).
  { clear Hsum. induction T.
    - simpl. lra.
    - rewrite seq_S, sumf_app, S_INR. simpl.
      assert (IH : INR T * (c * e) <= sumf added (seq 0 T))
        by (apply IHT; intros t Ht; apply Hle; lia).
      assert (HT := Hle T (Nat.lt_succ_diag_r T)). lra. }
  lra.
Qed.

(** * Every result, checked *)
Print Assumptions a_share_q_is_kept.
Print Assumptions the_ticks_run_out.
