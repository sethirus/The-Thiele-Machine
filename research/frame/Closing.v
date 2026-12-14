(* How much may the observer infer from the machine's moves? *)
From Coq Require Import List Bool ZArith Lia.
From Kernel Require Import AxCore AxThiele.
Import ListNotations.

Section Switch.
Context {S I : Type} (step : S -> I -> S).
Definition flag : AxSys bool two_pre :=
  mk_axsys bool two_pre (S * bool)%type I
    (fun p i => (step (fst p) i, true)) (fun _ => 1%nat) snd.

Theorem raises_on_first (s : S) (i : I) :
  ax_thiele flag (fun p => p = (s,false)).
Proof.
  split; [intros; red; intros; apply le_n|]. split.
  - intros [x b] j. apply two_le. auto.
  - exists (s,false), [i]. split; [reflexivity|]. discriminate.
Qed.

Theorem original_run (moves : list I) (s : S) (b : bool) :
  fst (ax_run (X:=flag) moves (s,b)) = fold_left step moves s.
Proof. revert s b. induction moves; intros; [reflexivity|apply IHmoves]. Qed.
End Switch.

Section Halt.
Context {S : Type} (g : S -> option S).
Definition go (s : S) := match g s with None => s | Some t => t end.
Definition halted (s : S) := match g s with None => true | Some _ => false end.
Definition total : AxSys bool two_pre :=
  mk_axsys bool two_pre S unit (fun s _ => go s) (fun _ => 1%nat) halted.

Theorem stops_is_thiele s n :
  halted s = false -> halted (Nat.iter n go s) = true ->
  ax_thiele total (fun x => x = s).
Proof.
  intros A B. split; [intros x i H; apply le_n|]. split.
  - intros x i. apply two_le. change (halted x = true -> halted (go x) = true).
    unfold go, halted. destruct (g x) eqn:E; [discriminate|rewrite E; auto].
  - assert (run : forall k x, ax_run (X:=total) (repeat tt k) x = Nat.iter k go x).
    { induction k; intros; [reflexivity|]. simpl. rewrite IHk. change (Nat.iter k go (go x) = go (Nat.iter k go x)).
      clear IHk. induction k; simpl; congruence. }
    exists s, (repeat tt n). split; [reflexivity|].
    rewrite run, two_le. change (~ (halted (Nat.iter n go s) = true -> halted s = true)).
    intros H. specialize (H B). rewrite A in H. discriminate.
Qed.

Theorem stop_merge x y : g x = Some y -> g y = None ->
  x <> y /\ go x = go y.
Proof. unfold go. intros A B; rewrite A, B. split; congruence. Qed.
End Halt.

Section Print.
Context {Q A : Type} (dq : forall x y : Q, {x = y}+{x <> y})
  (da : forall x y : A, {x = y}+{x <> y})
  (t : Q -> A -> option (Q * A * Z)) (q : Q) (a w : A).
Definition patch (x : Q) (b : A) :=
  if dq q x then if da a b then Some (q,w,0%Z) else t x b else t x b.
Theorem single_entry :
  patch q a = Some (q,w,0%Z) /\
  (forall x b, (x,b) <> (q,a) -> patch x b = t x b).
Proof. unfold patch. split.
  - destruct (dq q q), (da a a); congruence.
  - intros x b. destruct (dq q x), (da a b); congruence. Qed.
End Print.

(* The finite set of yes states need not have a global equality test
   or a supplied function selecting a successor for each state. *)
Section Choosing.
Context {X : Type} (R : X -> X -> Prop).
Lemma take_out (xs : list X) (a : X) (l r : list X) :
  (forall x, In x xs -> exists y, In y (l ++ a :: r) /\ R x y) ->
  (exists x, In x xs /\ R x a) \/
  (forall x, In x xs -> exists y, In y (l ++ r) /\ R x y).
Proof.
  induction xs as [|x xs IH]; intros H.
  - right; intros u F; contradiction.
  - destruct IH as [[u [U V]]|K]; [intros; apply H; now right|left; exists u; auto using in_cons|].
    destruct (H x (or_introl eq_refl)) as [y [Y V]].
    apply in_app_or in Y. destruct Y as [L|[E|L]].
    + right; intros u [<-|U]; [exists y; split; [apply in_or_app; auto|auto]|auto].
    + left; exists x; subst; split; [left|]; auto.
    + right; intros u [<-|U]; [exists y; split; [apply in_or_app; auto|auto]|auto].
Qed.

Lemma crowd (xs : list X) : forall ys : list X, NoDup xs -> length ys < length xs ->
  (forall x, In x xs -> exists y, In y ys /\ R x y) ->
  exists x z y, In x xs /\ In z xs /\ x <> z /\ R x y /\ R z y /\ In y ys.
Proof.
  induction xs as [|x xs IH]; intros ys D L H; [simpl in L; lia|].
  inversion D as [|? ? N D']; subst.
  destruct (H x (or_introl eq_refl)) as [a [A V]].
  destruct (in_split _ _ A) as [l [r E]]. subst ys.
  destruct (take_out xs a l r) as [[z [Z W]]|K]; [intros; apply H; now right| |].
  - exists x,z,a. repeat split; auto using in_eq, in_cons. congruence.
  - destruct (IH (l++r) D') as [u [v [y [U [B [C [P [T Y]]]]]]]];
      [rewrite app_length in *; simpl in *; lia|exact K|].
    exists u,v,y. repeat split; auto using in_cons.
    apply in_app_or in Y. apply in_or_app. destruct Y; auto using in_cons.
Qed.

Theorem branching (Y : list X) (s : X) :
  NoDup Y -> ~ In s Y ->
  (exists y, In y Y /\ R s y) ->
  (forall x, In x Y -> exists y, In y Y /\ R x y) ->
  exists x z y, In x (s::Y) /\ In z (s::Y) /\ x <> z /\ R x y /\ R z y /\ In y Y.
Proof.
  intros D N E H. apply crowd; [constructor; auto|simpl; lia|].
  intros x [<-|X']; auto.
Qed.
End Choosing.

Require ch23_shown.

Theorem other_entries Q A (dq : forall x y : Q, {x=y}+{x<>y})
  (da : forall x y : A, {x=y}+{x<>y}) (t : ch23_shown.table Q A)
  q a w x b : (x,b) <> (q,a) ->
  ch23_shown.set_entry Q A t q a w dq da x b = t x b.
Proof. unfold ch23_shown.set_entry. destruct (dq q x), (da a b); congruence. Qed.

Theorem legal_patch Q A dq da (t : Q -> A -> option (Q * A * Z)) q a w
  (valid : forall x b u v d, t x b = Some (u,v,d) -> (-1 <= d <= 1)%Z) :
  forall x b u v d, patch dq da t q a w x b = Some (u,v,d) -> (-1 <= d <= 1)%Z.
Proof.
  intros x b u v d. unfold patch. destruct (dq q x), (da a b);
    try apply valid. intros H; inversion H; lia.
Qed.

Require Import ch16_the_next_level.
Import Compose.

Section Either.
Variables A1 A2 B1 B2 : Mach.
Local Notation L := (X A1 A2 B1 B2).
Local Notation R := (YE A1 A2 B1 B2).
Local Notation swap := (psi A1 A2 B1 B2).
Local Notation send := (nu A1 A2 B1 B2).

Lemma same_cost m : cost R (send m) = cost L m.
Proof. destruct m as [[a|b]|[c|d]]; reflexivity. Qed.

Theorem either_replay (l : list (Mv L)) (s : St L) :
  exists r : list (Mv R), swap (run L l s) = run R r (swap s) /\
                           Compose.total R r <= Compose.total L l.
Proof.
  revert s. induction l as [|m l IH]; intro s.
  - exists []. split; [reflexivity|simpl; lia].
  - destruct (with_either_it_goes_the_other_way A1 A2 B1 B2 m s) as [E|E].
    + destruct (IH (step L m s)) as [r [P B]]. exists (send m :: r). split.
      * rewrite !run_cons, <- E. exact P.
      * rewrite !total_cons, same_cost. lia.
    + destruct (IH s) as [r [P B]]. exists r. split.
      * rewrite run_cons, E. exact P.
      * rewrite total_cons. lia.
Qed.
End Either.

(* Without any equality test, the two alternatives cannot both fail.
   The positive existential uses just a finite comparison on this run. *)
Section Diary.
Context {S : Type} (x : nat -> S) (read : S -> bool) (k : nat)
  (positive : 1 <= k) (before : read (x (k-1)) = false)
  (after : forall n, k <= n -> read (x n) = true).
Definition meeting := exists i j, x i <> x j /\ x (Datatypes.S i) = x (Datatypes.S j).

Theorem no_meeting_no_repeat : ~ meeting ->
  forall i j, k <= i -> i < j -> x i <> x j.
Proof.
  intros N.
  assert (back : forall d i j, i = k - 1 + d -> i < j -> x i <> x j).
  { induction d; intros i j E L P.
    - replace i with (k-1) in P by lia.
      rewrite P, after in before; [discriminate|lia].
    - destruct i,j; try lia. apply N. exists i,j. split; [apply IHd; lia|exact P]. }
  intros i j I J. apply (back (i-(k-1))); lia.
Qed.
End Diary.

(* The book's ordinary classical reading gives actual indices even
   when the observer has no algorithm to compare states. *)
Theorem diary_witness (em : forall P : Prop, P \/ ~ P)
    (A : Type) (x : nat -> A) (r : A -> bool) k i j :
  1 <= k -> r (x (k-1)) = false -> (forall n, k <= n -> r (x n) = true) ->
  k <= i -> i < j -> x i = x j -> meeting x.
Proof.
  intros K B Y I J E. destruct (em (meeting x)) as [W|N]; [exact W|].
  exfalso. exact (no_meeting_no_repeat x r k K B Y N i j I J E).
Qed.
