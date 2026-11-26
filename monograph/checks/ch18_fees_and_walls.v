(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** Fees, walls, counters.  Coq 8.18, standard library only, no axioms.

   Part 1 (fee clash): a fee charged at the write from one reader's window
   that never misses an equivocating delivery charges every delivery,
   honest ones included (fee_clash holds for every view u and content m).
   Part 2 (walls do not ration): if a wall lets every writer make a valid write
   at will, one writer fills a carrier of K chairs and every later write is
   refused; with an allowance of b writes per identity, identities in a list
   A hold at most b * |A| chairs.
   Part 3 (trusted counter): a counter that is never reset issues at most one
   content per value, so any two views a reader accepts are compatible;
   one reset is enough to equivocate. *)

Require Import List Arith Lia.
Import ListNotations.

Definition prefix {A : Type} (u v : list A) := exists t, v = u ++ t.
Definition compat {A : Type} (u v : list A) := prefix u v \/ prefix v u.

Lemma prefix_refl {A : Type} (u : list A) : prefix u u.
Proof. exists []. now rewrite app_nil_r. Qed.

Lemma one_more_not_prefix {A : Type} (u : list A) m m' :
  m <> m' -> ~ prefix (u ++ [m]) (u ++ [m']).
Proof.
  intros H [t Ht]. rewrite <- app_assoc in Ht. apply app_inv_head in Ht.
  simpl in Ht. inversion Ht. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 1: the fee clash                                               *)
(* ------------------------------------------------------------------ *)
Section FeeClash.
  Variable Content : Type.
  Definition State := nat -> list Content.   (* reader -> its view *)
  Definition consistent (s : State) := forall j k, compat (s j) (s k).
  Definition deliver (s : State) (i : nat) (m : Content) : State :=
    fun j => if Nat.eqb j i then s i ++ [m] else s j.
  (* the delivery raises the equivocation cup *)
  Definition raises (s : State) i m := consistent s /\ ~ consistent (deliver s i m).

  (* A fee at the write: reader i's window is its view before, and the content. *)
  Variable fee : nat -> list Content -> Content -> nat.
  Definition never_misses (c : nat) := forall s i m, raises s i m -> c <= fee i (s i) m.

  Theorem fee_clash : forall c i j (u : list Content) m m',
      i <> j -> m <> m' -> never_misses c -> c <= fee i u m.
  Proof.
    intros c i j u m m' Hij Hm Hnm.
    set (s := fun k => if Nat.eqb k j then u ++ [m'] else u).
    assert (Hsi : s i = u).
    { unfold s. destruct (Nat.eqb i j) eqn:E; [apply Nat.eqb_eq in E; congruence | reflexivity]. }
    assert (Hcons : consistent s).
    { intros a b. unfold s.
      destruct (Nat.eqb a j), (Nat.eqb b j).
      - left. apply prefix_refl.
      - right. exists [m']. reflexivity.
      - left. exists [m']. reflexivity.
      - left. apply prefix_refl. }
    assert (Hraise : raises s i m).
    { split; [exact Hcons|].
      intro Hc. specialize (Hc i j). unfold deliver in Hc.
      rewrite Nat.eqb_refl in Hc.
      assert (E : Nat.eqb j i = false) by (apply Nat.eqb_neq; congruence).
      rewrite E in Hc. rewrite Hsi in Hc.
      assert (Hsj : s j = u ++ [m']) by (unfold s; now rewrite Nat.eqb_refl).
      rewrite Hsj in Hc.
      destruct Hc as [Hp | Hp].
      - exact (one_more_not_prefix u m m' Hm Hp).
      - exact (one_more_not_prefix u m' m (not_eq_sym Hm) Hp). }
    pose proof (Hnm s i m Hraise) as H. now rewrite Hsi in H.
  Qed.

End FeeClash.

(* ------------------------------------------------------------------ *)
(* Part 2: walls do not ration a shared finite carrier                 *)
(* ------------------------------------------------------------------ *)
Section Walls.
  Variable Writer Content : Type.
  Variable Writer_dec : forall x y : Writer, {x = y} + {x <> y}.
  Definition Rec := (Writer * Content)%type.
  Variable Valid : list Rec -> Rec -> Prop.
  Variable K : nat.
  Definition accepts (car : list Rec) (r : Rec) := length car < K /\ Valid car r.

  Section AtWill.
    (* The wall: any writer can make a valid write at will (sign fresh content,
       link to the last hash, extend the log). *)
    Variable fresh : list Rec -> Writer -> Content.
    Hypothesis wall : forall car w, Valid car (w, fresh car w).

    Fixpoint fill (w : Writer) (n : nat) : list Rec :=
      match n with
      | 0 => []
      | S n' => fill w n' ++ [(w, fresh (fill w n') w)]
      end.

    Lemma fill_length : forall w n, length (fill w n) = n.
    Proof. intros w n; induction n; simpl; [reflexivity|]. rewrite app_length, IHn. simpl. lia. Qed.

    Lemma fill_only_w : forall w n r, In r (fill w n) -> fst r = w.
    Proof.
      intros w n; induction n; simpl; intros r H; [contradiction|].
      apply in_app_or in H. destruct H as [H | [H | []]]; [auto | now subst].
    Qed.

    Lemma fill_each_write_accepted : forall w n, n < K -> accepts (fill w n) (w, fresh (fill w n) w).
    Proof. intros w n Hn. split; [now rewrite fill_length | apply wall]. Qed.

    Theorem one_writer_fills_the_carrier : forall w w' c,
        length (fill w K) = K /\ (forall r, In r (fill w K) -> fst r = w) /\ ~ accepts (fill w K) (w', c).
    Proof.
      intros w w' c. repeat split.
      - apply fill_length.
      - apply fill_only_w.
      - intros [H _]. rewrite fill_length in H. lia.
    Qed.
  End AtWill.

  Section Allowance.
    Definition count (w : Writer) (l : list Rec) : nat :=
      length (filter (fun r => if Writer_dec (fst r) w then true else false) l).
    Variable b : nat.
    Hypothesis allowance : forall car r, Valid car r -> count (fst r) car < b.

    Inductive run : list Rec -> Prop :=
    | run_nil : run []
    | run_step : forall car r, run car -> accepts car r -> run (car ++ [r]).

    Lemma count_app_one : forall w l r,
        count w (l ++ [r]) = count w l + (if Writer_dec (fst r) w then 1 else 0).
    Proof.
      intros w l r. unfold count. rewrite filter_app, app_length. simpl.
      destruct (Writer_dec (fst r) w); reflexivity.
    Qed.

    Theorem each_identity_at_most_b : forall car, run car -> forall w, count w car <= b.
    Proof.
      intros car Hrun. induction Hrun; intro w.
      - unfold count. simpl. lia.
      - rewrite count_app_one. destruct (Writer_dec (fst r) w) as [E|E].
        + destruct H as [_ Hv]. pose proof (allowance _ _ Hv) as Hb. rewrite E in Hb. lia.
        + specialize (IHHrun w). lia.
    Qed.

    Fixpoint inb (w : Writer) (A : list Writer) : bool :=
      match A with [] => false | a :: A' => if Writer_dec w a then true else inb w A' end.
    Fixpoint sum_counts (A : list Writer) (l : list Rec) : nat :=
      match A with [] => 0 | a :: A' => count a l + sum_counts A' l end.

    Lemma count_cons : forall w r l,
        count w (r :: l) = (if Writer_dec (fst r) w then 1 else 0) + count w l.
    Proof. intros. unfold count. simpl. destruct (Writer_dec (fst r) w); simpl; lia. Qed.

    Lemma sum_counts_cons : forall A r l,
        sum_counts A (r :: l) = sum_counts A [r] + sum_counts A l.
    Proof.
      induction A as [|a A IH]; intros r l; simpl; [reflexivity|].
      rewrite (count_cons a r l), (count_cons a r []), IH. unfold count at 2. simpl. lia.
    Qed.

    Lemma inb_le_sum : forall A r, (if inb (fst r) A then 1 else 0) <= sum_counts A [r].
    Proof.
      induction A as [|a A IH]; intro r; simpl; [lia|].
      rewrite count_cons. unfold count at 1. simpl.
      destruct (Writer_dec (fst r) a); simpl; [lia|]. specialize (IH r). lia.
    Qed.

    Lemma held_by_A_le_sum : forall A l,
        length (filter (fun r => inb (fst r) A) l) <= sum_counts A l.
    Proof.
      intros A l. induction l as [|r l IH]; simpl.
      - induction A; simpl; [lia|]. unfold count. simpl. lia.
      - rewrite sum_counts_cons. pose proof (inb_le_sum A r) as H.
        destruct (inb (fst r) A); cbn [length].
        + rewrite <- Nat.add_1_l. apply Nat.add_le_mono; assumption.
        + eapply Nat.le_trans; [exact IH | apply Nat.le_add_l].
    Qed.

    Lemma sum_counts_le : forall A l, (forall w, count w l <= b) -> sum_counts A l <= b * length A.
    Proof.
      intros A l H. induction A as [|a A IH]; simpl; [lia|]. specialize (H a). lia.
    Qed.

    Theorem identities_in_A_hold_at_most_b_times_A : forall A car, run car ->
        length (filter (fun r => inb (fst r) A) car) <= b * length A.
    Proof.
      intros A car Hrun. eapply Nat.le_trans; [apply held_by_A_le_sum|].
      apply sum_counts_le. now apply each_identity_at_most_b.
    Qed.
  End Allowance.
End Walls.

(* ------------------------------------------------------------------ *)
(* Part 3: a trusted counter                                           *)
(* ------------------------------------------------------------------ *)
Section Counter.
  Variable Content : Type.
  Inductive Op := Issue (m : Content) | Reset.

  Fixpoint tokens_from (c : nat) (ops : list Op) : list (nat * Content) :=
    match ops with
    | [] => []
    | Issue m :: rest => (S c, m) :: tokens_from (S c) rest
    | Reset :: rest => tokens_from 0 rest
    end.
  Definition tokens ops := tokens_from 0 ops.

  (* a reader accepts view v when it holds a token for every position, 1, 2, ... *)
  Definition accepts_view (T : list (nat * Content)) (v : list Content) :=
    forall p x, nth_error v p = Some x -> In (S p, x) T.

  Definition no_reset (ops : list Op) := ~ In Reset ops.

  Lemma tokens_above : forall ops c n x, no_reset ops -> In (n, x) (tokens_from c ops) -> c < n.
  Proof.
    induction ops as [|o ops IH]; intros c n x Hnr H; simpl in H; [contradiction|].
    destruct o as [m|].
    - destruct H as [H | H].
      + inversion H; lia.
      + assert (S c < n) by (apply (IH (S c) n x); [intro; apply Hnr; now right | exact H]). lia.
    - exfalso. apply Hnr. now left.
  Qed.

  Lemma tokens_unique : forall ops c n x y, no_reset ops ->
      In (n, x) (tokens_from c ops) -> In (n, y) (tokens_from c ops) -> x = y.
  Proof.
    induction ops as [|o ops IH]; intros c n x y Hnr Hx Hy; simpl in *; [contradiction|].
    destruct o as [m|]; [|exfalso; apply Hnr; now left].
    assert (Hnr' : no_reset ops) by (intro; apply Hnr; now right).
    destruct Hx as [Hx | Hx], Hy as [Hy | Hy].
    - inversion Hx; inversion Hy; congruence.
    - inversion Hx; subst. pose proof (tokens_above ops (S c) (S c) y Hnr' Hy). lia.
    - inversion Hy; subst. pose proof (tokens_above ops (S c) (S c) x Hnr' Hx). lia.
    - eapply IH; eauto.
  Qed.

  Lemma agree_compat : forall (v w : list Content),
      (forall p x y, nth_error v p = Some x -> nth_error w p = Some y -> x = y) -> compat v w.
  Proof.
    induction v as [|a v IH]; intros w H.
    - left. exists w. reflexivity.
    - destruct w as [|b w].
      + right. exists (a :: v). reflexivity.
      + assert (a = b) by (apply (H 0); reflexivity). subst b.
        assert (Hc : compat v w) by (apply IH; intros p x y Hx Hy; apply (H (S p)); assumption).
        destruct Hc as [[t Ht] | [t Ht]]; [left | right]; exists t; simpl; now rewrite Ht.
  Qed.

  Theorem unreset_counter_cannot_equivocate : forall ops v w, no_reset ops ->
      accepts_view (tokens ops) v -> accepts_view (tokens ops) w -> compat v w.
  Proof.
    intros ops v w Hnr Hv Hw. apply agree_compat. intros p x y Hx Hy.
    apply (tokens_unique ops 0 (S p) x y Hnr); [apply Hv | apply Hw]; assumption.
  Qed.

  Theorem one_reset_lets_it_equivocate : forall a b : Content, a <> b ->
      accepts_view (tokens [Issue a; Reset; Issue b]) [a] /\
      accepts_view (tokens [Issue a; Reset; Issue b]) [b] /\ ~ compat [a] [b].
  Proof.
    intros a b Hab. unfold tokens. simpl. repeat split.
    - intros p x Hx. destruct p; simpl in Hx; [inversion Hx; subst; left; reflexivity | destruct p; discriminate].
    - intros p x Hx. destruct p; simpl in Hx; [inversion Hx; subst; right; left; reflexivity | destruct p; discriminate].
    - intros [[t Ht] | [t Ht]]; simpl in Ht; inversion Ht; congruence.
  Qed.
End Counter.

Print Assumptions fee_clash.
Print Assumptions one_writer_fills_the_carrier.
Print Assumptions identities_in_A_hold_at_most_b_times_A.
Print Assumptions unreset_counter_cannot_equivocate.
Print Assumptions one_reset_lets_it_equivocate.
