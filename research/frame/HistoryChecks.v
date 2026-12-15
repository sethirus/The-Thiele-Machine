(** Chapter 21. Count departures, not just elapsed ticks. *)
From Coq Require Import List Arith Bool Lia.
From Kernel Require Import PermanentCertification NecFRepeat FiniteCertMachine.
Require Import ObservationPolicy ch21_receipts.
Import ListNotations.

Section History.
Context {X I : Type} (step : X -> I -> X).
Fixpoint save (w : list I) (s : X * list X) :=
  match w with
  | [] => s
  | i::u => save u (history_step step s i)
  end.

Theorem length_saved : forall w s, length (snd (save w s)) = length (snd s) + length w.
Proof.
  induction w as [|i w H]; intros [x l];simpl; [lia|].
  rewrite H. simpl. lia.
Qed.

Theorem cannot_return : forall w s, w <> [] -> save w s <> s.
Proof.
  intros w s P E. pose proof (length_saved w s) as H. rewrite E in H.
  destruct w; [contradiction|simpl in H; lia].
Qed.
End History.

Section Cell.
Context {X : Type} (eq_dec : forall a b : X, {a=b}+{a<>b})
        (all : list X) (W : X -> bool) (w : X -> X) (b : X).

Theorem blank_or_written : finite_states all ->
  W b = false -> W (w b) = true -> (forall x, W x = true -> W (w x) = true) ->
  exists x y, (x=b \/ W x = true) /\ (y=b \/ W y = true) /\ x <> y /\ w x = w y.
Proof.
  intros F B U P.
  assert (A : forall n, 1 <= n -> W (nec_f_orbit w n b) = true).
  { induction n as [|[|n] IH]; intro H; [lia|exact U|].
    simpl. apply P. apply IH. lia. }
  destruct (nec_f_orbit_merges_visited X eq_dec W w all b 1 F B A)
    as [i [j [D E]]].
  exists (nec_f_orbit w i b), (nec_f_orbit w j b).
  split; [destruct i; [left;reflexivity|right;apply A;lia]|].
  split; [destruct j; [left;reflexivity|right;apply A;lia]|auto].
Qed.

Theorem partial : forall x y, x = b -> y = b -> w x = w y -> x = y.
Proof. congruence. Qed.
End Cell.

Definition press (button state : bool) := button || state.
Definition close := press true.
Lemma press_stays_closed button : press button true = true.
Proof. destruct button; reflexivity. Qed.
Definition fee (x : bool) := if x then 0 else 1.
Lemma parked_tail : forall n, ch21_receipts.iter bool close false (S n) = true.
Proof. reflexivity. Qed.
Lemma all_up : forall n k, ch21_receipts.sources bool close false (S n) =
    false :: repeat true n /\
    map (ch21_receipts.iter bool close false) (seq (S k) n) = repeat true n.
Proof.
  assert (H : forall m j,
      map (ch21_receipts.iter bool close false) (seq (S j) m) = repeat true m).
  { induction m; intro j; simpl; [reflexivity|]. rewrite IHm. reflexivity. }
  intros n k. split; [unfold sources;simpl;rewrite H;reflexivity|apply H].
Qed.

Theorem parked_bill : forall n, bill bool close fee false (S n) = 1.
Proof.
  intro n. unfold bill. rewrite (proj1 (all_up n 0)).
  assert (H : sumc bool fee (repeat true n) = 0).
  { induction n; simpl; auto. }
  simpl. rewrite H. reflexivity.
Qed.

Theorem parked_count :
  marked bool bool_dec close false 1 = [] /\
  forall n, marked bool bool_dec close false (S (S n)) = [true].
Proof.
  split; [reflexivity|]. intro n. unfold marked, lands_twice, D.
  rewrite (proj1 (all_up (S n) 0)).
  assert (H : forall m, nodup bool_dec (repeat true (S m)) = [true]).
  { induction m; [reflexivity|].
    change (nodup bool_dec (true :: repeat true (S m)) = [true]).
    cbn [nodup]. destruct (in_dec bool_dec true (repeat true (S m))) as [_|N];
      [assumption|exfalso; apply N; left; reflexivity]. }
  assert (K : nodup bool_dec (false :: repeat true (S n)) = [false;true]).
  { cbn [nodup]. destruct (in_dec bool_dec false (repeat true (S n))) as [L|L].
    - apply repeat_spec in L. discriminate.
    - rewrite H. reflexivity. }
  rewrite K. reflexivity.
Qed.

Theorem empty_counter :
  exists (step : Empty_set -> unit -> Empty_set) (t : Empty_set -> nat),
    forall s i, t (step s i) = t s + 1.
Proof.
  exists (fun x _ => x), (fun _ => 0). intros [].
Qed.

Theorem finite_counter {X I : Type} (init : X) (all : list X)
    (t : X -> nat) (step : X -> I -> X) (price : I -> nat) :
    finite_states all -> (forall x i, t (step x i) = t x + price i) ->
    forall i, price i = 0.
Proof.
  intros [_ H] E i.
  assert (M : exists s, forall x, In x (init::all) -> t x <= t s).
  { clear H. induction all as [|y l [s P]].
    - exists init. intros x [->|[]]. lia.
    - exists (if le_dec (t y) (t s) then s else y).
      intros x A. assert (K : x=y \/ In x (init :: l)).
      { simpl in *. intuition congruence. }
      destruct K as [->|K]; [|specialize (P x K)]; destruct (le_dec (t y) (t s)); lia. }
  destruct M as [s L]. specialize (L (step s i) (or_intror (H _))).
  rewrite E in L. lia.
Qed.

(** Applies to real heat as well as integral amounts. The image of the
    price already belongs to the nonnegative scale. *)
Theorem calibration {I R : Type} (ok : I -> Prop) (cost : I -> nat)
    (units : nat -> R) (leR : R -> R -> Prop)
    (refl : forall x, leR x x)
    (trans : forall x y z, leR x y -> leR y z -> leR x z)
    (order : forall a b, leR (units a) (units b) <-> a <= b) :
    (exists d, (forall i, leR (units 0) (d i)) /\
               (forall i, ok i -> leR (units 1) (d i)) /\
               forall i, leR (d i) (units (cost i))) <->
    (forall i, ok i -> 1 <= cost i).
Proof.
  split.
  - intros [d [_ [P Q]]] i A. apply order. eapply trans; [apply P;exact A|apply Q].
  - intro H. exists (fun i => units (cost i)). split; [intro;apply order;lia|].
    split; [intros;apply order;auto|intro;apply refl].
Qed.

Definition load_at (i : FInstr) (y : FState) :=
  length (filter (hits FState FState fstate_eq_dec (fun x => fstep x i) y) all_fstates).

Theorem eight_exact : forall i,
  (forall y, load_at i y <= 2 ^ fcost i) /\
  exists y, load_at i y = 2 ^ fcost i.
Proof.
  intro i. split.
  - intro y. apply fin_fiber_bound. exact (proj1 fin_finite).
  - destruct i as [|a|].
    + exists (L0,true). reflexivity.
    + exists (a,false). destruct a;reflexivity.
    + exists (L0,false). reflexivity.
Qed.

Theorem eight_rises : exists x i,
  In x all_fstates /\ fcert x = false /\ fcert (fstep x i) = true.
Proof.
  exists (L0,false), FCertify. split; [left;reflexivity|auto].
Qed.
