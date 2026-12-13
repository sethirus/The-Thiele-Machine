(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices and conditions as hypotheses and uses only the Coq standard library, so it
   does not import the foundation chain. *)
(* The inside of a point as a space, the level-up, the tower, and the three joined. One self-contained file. *)
From Coq Require Import Arith Lia Bool List.
Import ListNotations.

Module InsideSpace.
(* The inside of a point as a space. No axioms, nothing admitted.
   A record takes places in P. h v = the longest climb still possible above v. A history never goes down:
   at each tick it stays or takes a step. Two histories are close when they agree for a long time.
   D k = what is left after k rounds of removing the histories that stand alone (Cantor-Bendixson derivative). *)

Section Record.
Variable P : Type.
Variable h : P -> nat.
Variable step : P -> P -> Prop.
Variable next : P -> P.
Hypothesis step_lowers : forall v u, step v u -> h u < h v.
Hypothesis next_step : forall v j, h v = S j -> step v (next v) /\ h (next v) = j.

Definition Hist (x : nat -> P) : Prop := forall n, x (S n) = x n \/ step (x n) (x (S n)).
Definition agree (N : nat) (x y : nat -> P) : Prop := forall n, n <= N -> x n = y n.
Definition eqh (x y : nat -> P) : Prop := forall n, x n = y n.

Fixpoint D (k : nat) (x : nat -> P) : Prop :=
  match k with
  | 0 => Hist x
  | S k' => D k' x /\ forall N, exists y, D k' y /\ agree N x y /\ ~ eqh x y
  end.

Definition isolated (x : nat -> P) : Prop := exists N, forall y, Hist y -> agree N x y -> eqh x y.

Lemma h_step_down : forall x, Hist x -> forall n, h (x (S n)) <= h (x n).
Proof. intros x Hx n. destruct (Hx n) as [E|S0]. - rewrite E. lia. - apply step_lowers in S0. lia. Qed.

Lemma h_antitone : forall x, Hist x -> forall n m, n <= m -> h (x m) <= h (x n).
Proof.
  intros x Hx n m Hnm. induction Hnm as [|m Hnm IH].
  - lia.
  - pose proof (h_step_down x Hx m). lia.
Qed.

(* A history sitting at the floor of what it may ever show has come to rest. *)
Lemma rests_at_floor : forall x k n, Hist x -> (forall m, k <= h (x m)) -> h (x n) = k ->
  forall m, n <= m -> x m = x n.
Proof.
  intros x k n Hx Hk Hn m Hnm. induction Hnm as [|m Hnm IH].
  - reflexivity.
  - destruct (Hx m) as [E|S0].
    + rewrite E. exact IH.
    + exfalso. apply step_lowers in S0. rewrite IH in S0. pose proof (Hk (S m)). lia.
Qed.

Lemma iter_h : forall i v, i <= h v -> h (Nat.iter i next v) = h v - i.
Proof.
  induction i as [|i IH]; intros v Hi; simpl.
  - lia.
  - assert (Hi' : i <= h v) by lia. specialize (IH v Hi').
    destruct (next_step (Nat.iter i next v) (h v - S i)) as [_ E].
    + rewrite IH. lia.
    + rewrite E. reflexivity.
Qed.

Lemma iter_step : forall i v, i < h v -> step (Nat.iter i next v) (next (Nat.iter i next v)).
Proof.
  intros i v Hi. destruct (next_step (Nat.iter i next v) (h v - S i)) as [S0 _].
  - rewrite iter_h by lia. lia.
  - exact S0.
Qed.

(* Follow x to tick N, then climb c more places one at a time, then rest. *)
Definition branch (x : nat -> P) (N c : nat) : nat -> P :=
  fun n => if n <=? N then x n else Nat.iter (Nat.min (n - N) c) next (x N).

Lemma branch_hist : forall x N c, Hist x -> 1 <= c -> c <= h (x N) -> Hist (branch x N c).
Proof.
  intros x N c Hx c1 ch n. unfold branch.
  destruct (Nat.leb_spec n N) as [A|A]; destruct (Nat.leb_spec (S n) N) as [B|B].
  - apply Hx.
  - assert (n = N) by lia. subst n.
    replace (S N - N) with 1 by lia. rewrite (Nat.min_l 1 c) by lia. simpl.
    right. apply (iter_step 0 (x N)). lia.
  - lia.
  - replace (S n - N) with (S (n - N)) by lia.
    destruct (Nat.lt_ge_cases (n - N) c) as [L|G].
    + rewrite (Nat.min_l (n - N) c) by lia. rewrite (Nat.min_l (S (n - N)) c) by lia.
      right. simpl. apply iter_step. lia.
    + rewrite (Nat.min_r (n - N) c) by lia. rewrite (Nat.min_r (S (n - N)) c) by lia.
      left. reflexivity.
Qed.

Lemma branch_h_ge : forall x N k, (forall n, S k <= h (x n)) ->
  forall n, k <= h (branch x N (h (x N) - k) n).
Proof.
  intros x N k Hk n. unfold branch. destruct (Nat.leb_spec n N) as [A|A].
  - pose proof (Hk n). lia.
  - pose proof (Hk N). pose proof (Nat.le_min_r (n - N) (h (x N) - k)).
    rewrite iter_h by lia. lia.
Qed.

Lemma branch_agree : forall x N c, agree N x (branch x N c).
Proof. intros x N c n Hn. unfold branch. destruct (Nat.leb_spec n N); [reflexivity | lia]. Qed.

Lemma branch_differs : forall x N k, (forall n, S k <= h (x n)) -> ~ eqh x (branch x N (h (x N) - k)).
Proof.
  intros x N k Hk E. pose proof (Hk N) as HN.
  specialize (E (N + (h (x N) - k))). unfold branch in E.
  destruct (Nat.leb_spec (N + (h (x N) - k)) N) as [A|A]; [lia|].
  replace (N + (h (x N) - k) - N) with (h (x N) - k) in E by lia.
  rewrite Nat.min_id in E. apply (f_equal h) in E. rewrite iter_h in E by lia.
  pose proof (Hk (N + (h (x N) - k))). lia.
Qed.

(* THE PEELING THEOREM. After k rounds, what is left is exactly the histories that keep at least
   k settlings ahead of them at every tick. *)
Theorem peel : forall k x, D k x <-> (Hist x /\ forall n, k <= h (x n)).
Proof.
  induction k as [|k IH]; intros x; simpl.
  - split.
    + intros Hx. split; [exact Hx | intros; lia].
    + intros [Hx _]. exact Hx.
  - split.
    + intros [Dk Lim]. apply IH in Dk. destruct Dk as [Hx Hk]. split; [exact Hx|].
      intros n. destruct (Nat.eq_dec (h (x n)) k) as [E|NE].
      * exfalso. destruct (Lim n) as [y [Dy [Ag Ne]]]. apply IH in Dy. destruct Dy as [Hy Hyk].
        apply Ne. intros m. destruct (Nat.le_gt_cases m n) as [Hmn|Hmn].
        -- apply Ag. exact Hmn.
        -- assert (Ey : h (y n) = k) by (rewrite <- (Ag n (le_n n)); exact E).
           rewrite (rests_at_floor x k n Hx Hk E m) by lia.
           rewrite (rests_at_floor y k n Hy Hyk Ey m) by lia.
           apply Ag. apply le_n.
      * pose proof (Hk n). lia.
    + intros [Hx Hk]. split.
      * apply IH. split; [exact Hx|]. intros n. pose proof (Hk n). lia.
      * intros N. exists (branch x N (h (x N) - k)).
        assert (c1 : 1 <= h (x N) - k) by (pose proof (Hk N); lia).
        split; [|split].
        -- apply IH. split.
           ++ apply branch_hist; [exact Hx | exact c1 | lia].
           ++ apply branch_h_ge. exact Hk.
        -- apply branch_agree.
        -- apply branch_differs. exact Hk.
Qed.

Theorem nothing_above : forall v, h v = 0 <-> (forall u, ~ step v u).
Proof.
  intros v. split.
  - intros E u S0. apply step_lowers in S0. lia.
  - intros Hn. destruct (h v) eqn:E; [reflexivity|].
    destruct (next_step v n E) as [S0 _]. exfalso. exact (Hn _ S0).
Qed.

Definition hold (x : nat -> P) (N : nat) (u : P) : nat -> P := fun n => if n <=? N then x n else u.

Lemma hold_hist : forall x N u, Hist x -> (u = x N \/ step (x N) u) -> Hist (hold x N u).
Proof.
  intros x N u Hx Hu n. unfold hold.
  destruct (Nat.leb_spec n N) as [A|A]; destruct (Nat.leb_spec (S n) N) as [B|B].
  - apply Hx.
  - assert (n = N) by lia. subst n. exact Hu.
  - lia.
  - left. reflexivity.
Qed.

Lemma hold_agree : forall x N u, agree N x (hold x N u).
Proof. intros x N u n Hn. unfold hold. destruct (Nat.leb_spec n N); [reflexivity | lia]. Qed.

(* SETTLED = A POINT. A history stands alone exactly when it has reached a place with nothing above it. *)
Theorem settled_is_isolated : forall x, Hist x -> (isolated x <-> exists N, h (x N) = 0).
Proof.
  intros x Hx. split.
  - intros [N Iso]. exists N. destruct (h (x N)) eqn:E; [reflexivity|]. exfalso.
    destruct (next_step (x N) n E) as [S0 En].
    pose proof (Iso (hold x N (x N)) (hold_hist x N (x N) Hx (or_introl eq_refl)) (hold_agree x N (x N)) (S N)) as E1.
    pose proof (Iso (hold x N (next (x N))) (hold_hist x N (next (x N)) Hx (or_intror S0)) (hold_agree x N (next (x N))) (S N)) as E2.
    unfold hold in E1, E2. destruct (Nat.leb_spec (S N) N) as [A|A]; [lia|].
    rewrite E1 in E2. apply (f_equal h) in E2. rewrite En, E in E2. lia.
  - intros [N E0]. exists N. intros y Hy Ag m.
    destruct (Nat.le_gt_cases m N) as [Hm|Hm].
    + apply Ag. exact Hm.
    + assert (Ey : h (y N) = 0) by (rewrite <- (Ag N (le_n N)); exact E0).
      rewrite (rests_at_floor x 0 N Hx (fun _ => Nat.le_0_l _) E0 m) by lia.
      rewrite (rests_at_floor y 0 N Hy (fun _ => Nat.le_0_l _) Ey m) by lia.
      apply Ag. apply le_n.
Qed.

(* The tick is carried: once a history is at a place with nothing above it at tick N, any history that
   agrees with it up to tick N is the same history. *)
Theorem alone_from_that_tick : forall x N, Hist x -> h (x N) = 0 ->
  forall y, Hist y -> agree N x y -> eqh x y.
Proof.
  intros x N Hx E0 y Hy Ag m.
  destruct (Nat.le_gt_cases m N) as [Hm|Hm].
  - apply Ag. exact Hm.
  - assert (Ey : h (y N) = 0) by (rewrite <- (Ag N (le_n N)); exact E0).
    rewrite (rests_at_floor x 0 N Hx (fun _ => Nat.le_0_l _) E0 m) by lia.
    rewrite (rests_at_floor y 0 N Hy (fun _ => Nat.le_0_l _) Ey m) by lia.
    apply Ag. apply le_n.
Qed.

(* The round at which a history goes: one more than the settlings still ahead of where it rests. *)
Theorem round_of_removal : forall x N, Hist x -> (forall m, N <= m -> x m = x N) ->
  forall k, D k x <-> k <= h (x N).
Proof.
  intros x N Hx Rest k. rewrite peel. split.
  - intros [_ Hk]. apply Hk.
  - intros Hk. split; [exact Hx|]. intros n. destruct (Nat.le_gt_cases n N) as [A|A].
    + pose proof (h_antitone x Hx n N A). lia.
    + rewrite (Rest n) by lia. exact Hk.
Qed.

(* Rank d + 1: with d settlings possible from the start, d rounds leave something and d + 1 leave nothing. *)
Theorem gone_after : forall x, ~ D (S (h (x 0))) x.
Proof. intros x Dx. apply peel in Dx. destruct Dx as [_ Hk]. specialize (Hk 0). lia. Qed.

Theorem left_until : forall b, D (h b) (fun _ => b).
Proof. intros b. apply peel. split; [intros n; left; reflexivity | intros; lia]. Qed.

(* BLINDNESS, said outright. A history short of a top place has a twin that agrees with it so far and then differs. *)
Theorem unsettled_has_twin : forall x N, Hist x -> 0 < h (x N) ->
  exists y, Hist y /\ agree N x y /\ ~ eqh x y.
Proof.
  intros x N Hx Hpos. destruct (h (x N)) eqn:E; [lia|].
  destruct (next_step (x N) n E) as [S0 En].
  destruct (Hx N) as [Stay|Step].
  - exists (hold x N (next (x N))). split; [apply hold_hist; [exact Hx | right; exact S0]|].
    split; [apply hold_agree|]. intros Eq. specialize (Eq (S N)). unfold hold in Eq.
    destruct (Nat.leb_spec (S N) N) as [A|A]; [lia|].
    rewrite Stay in Eq. apply (f_equal h) in Eq. rewrite En, E in Eq. lia.
  - exists (hold x N (x N)). split; [apply hold_hist; [exact Hx | left; reflexivity]|].
    split; [apply hold_agree|]. intros Eq. specialize (Eq (S N)). unfold hold in Eq.
    destruct (Nat.leb_spec (S N) N) as [A|A]; [lia|].
    apply step_lowers in Step. rewrite Eq in Step. lia.
Qed.

(* No certificate read off a finite stretch can vouch that a history has come to rest, unless it is at a top place:
   whatever it accepts there, it also accepts a history that moves on the very next tick. *)
Theorem no_certificate : forall (c : (nat -> P) -> bool) N,
  (forall x y, agree N x y -> c x = c y) ->
  forall x, Hist x -> c x = true -> 0 < h (x N) ->
  exists y, Hist y /\ c y = true /\ y (S N) <> y N.
Proof.
  intros c N Hc x Hx Cx Hpos. destruct (h (x N)) eqn:E; [lia|].
  destruct (next_step (x N) n E) as [S0 En].
  exists (hold x N (next (x N))). split; [apply hold_hist; [exact Hx | right; exact S0]|].
  split.
  - rewrite <- (Hc x (hold x N (next (x N))) (hold_agree x N (next (x N)))). exact Cx.
  - unfold hold. destruct (Nat.leb_spec (S N) N) as [A|A]; [lia|].
    destruct (Nat.leb_spec N N) as [B|B]; [|lia].
    intros Eq. apply (f_equal h) in Eq. rewrite En, E in Eq. lia.
Qed.

(* Round one of the removal is exactly "does not stand alone". *)
Theorem round_one_is_not_standing_alone : forall x, D 1 x <-> (Hist x /\ ~ isolated x).
Proof.
  intros x. rewrite (peel 1 x). split.
  - intros [Hx Hk]. split; [exact Hx|]. intros Iso.
    apply (settled_is_isolated x Hx) in Iso. destruct Iso as [N E]. pose proof (Hk N). lia.
  - intros [Hx NI]. split; [exact Hx|]. intros n.
    destruct (h (x n)) eqn:E; [|lia]. exfalso. apply NI.
    apply (settled_is_isolated x Hx). exists n. exact E.
Qed.

(* The record as a machine with one move: take the next place if there is one, else stay. Its run is a history. *)
Definition go (v : P) : P := match h v with 0 => v | S _ => next v end.
Lemma go_history : forall v, Hist (fun n => Nat.iter n go v).
Proof.
  intros v n. simpl. remember (Nat.iter n go v) as w. unfold go.
  destruct (h w) eqn:E; [left; reflexivity | right; destruct (next_step w n0 E) as [S0 _]; exact S0].
Qed.
Lemma go_lowers : forall v, h (go v) <= h v.
Proof.
  intros v. unfold go. destruct (h v) eqn:E; [lia|]. destruct (next_step v n E) as [_ En]. lia.
Qed.

End Record.

(* THE MEMORY CELL. Every list of 0s and 1s is a history. Nothing ever stands alone; peeling removes nothing. *)
Section Cell.
Definition agreeb (N : nat) (x y : nat -> bool) : Prop := forall n, n <= N -> x n = y n.
Definition eqhb (x y : nat -> bool) : Prop := forall n, x n = y n.
Fixpoint Dc (k : nat) (x : nat -> bool) : Prop :=
  match k with
  | 0 => True
  | S k' => Dc k' x /\ forall N, exists y, Dc k' y /\ agreeb N x y /\ ~ eqhb x y
  end.
Definition flip_after (x : nat -> bool) (N : nat) : nat -> bool :=
  fun n => if n =? S N then negb (x n) else x n.

Theorem cell_nothing_stands_alone : forall x N, exists y, agreeb N x y /\ ~ eqhb x y.
Proof.
  intros x N. exists (flip_after x N). split.
  - intros n Hn. unfold flip_after. destruct (Nat.eqb_spec n (S N)); [lia | reflexivity].
  - intros E. specialize (E (S N)). unfold flip_after in E. rewrite Nat.eqb_refl in E.
    destruct (x (S N)); discriminate.
Qed.

Theorem cell_never_peels : forall k x, Dc k x.
Proof.
  induction k as [|k IH]; intros x; simpl.
  - exact I.
  - split; [apply IH|]. intros N. destruct (cell_nothing_stands_alone x N) as [y [A B]].
    exists y. split; [apply IH | split; assumption].
Qed.
End Cell.

(* d SETTLINGS IN A ROW. A place is the number of settlings still ahead. One place a tick, or several at once. *)
Section Row.
Definition one (v u : nat) : Prop := v = S u.
Definition several (v u : nat) : Prop := u < v.
Lemma one_lowers : forall v u, one v u -> u < v. Proof. unfold one. intros. lia. Qed.
Lemma one_next : forall v j, v = S j -> one v (pred v) /\ pred v = j.
Proof. intros v j E. subst v. split; reflexivity. Qed.
Lemma several_lowers : forall v u, several v u -> u < v. Proof. unfold several. intros. lia. Qed.
Lemma several_next : forall v j, v = S j -> several v (pred v) /\ pred v = j.
Proof. intros v j E. subst v. unfold several. simpl. split; [lia | reflexivity]. Qed.

Definition row_peel := peel nat (fun v => v) one pred one_lowers one_next.
Definition row_settled_is_isolated := settled_is_isolated nat (fun v => v) one pred one_lowers one_next.
Definition row_gone_after := gone_after nat (fun v => v) one pred one_lowers one_next.
Definition row_left_until := left_until nat (fun v => v) one pred one_lowers one_next.
Definition row_several_peel := peel nat (fun v => v) several pred several_lowers several_next.
End Row.


(* EACH IS A LINE OF THE ONES BELOW. Wait t ticks at S j, then follow any history of the row with one settling fewer.
   The copies, one for each t, agree with the history that never moves for longer and longer. *)
Section Line.
Definition wait_then (j t : nat) (y : nat -> nat) : nat -> nat :=
  fun n => if n <? t then S j else y (n - t).

Theorem line_of_the_ones_below : forall j t y, 1 <= t -> Hist nat one y -> y 0 = j ->
  Hist nat one (wait_then j t y) /\ wait_then j t y 0 = S j /\
  agree nat (t - 1) (wait_then j t y) (fun _ => S j) /\
  (forall n, wait_then j t y (n + t) = y n).
Proof.
  intros j t y Ht Hy Hy0. repeat split.
  - intros n. unfold wait_then.
    destruct (Nat.ltb_spec n t) as [A|A]; destruct (Nat.ltb_spec (S n) t) as [B|B].
    + left. reflexivity.
    + right. replace (S n - t) with 0 by lia. rewrite Hy0. unfold one. reflexivity.
    + lia.
    + replace (S n - t) with (S (n - t)) by lia. apply Hy.
  - unfold wait_then. destruct (Nat.ltb_spec 0 t); [reflexivity | lia].
  - intros n Hn. unfold wait_then. destruct (Nat.ltb_spec n t); [reflexivity | lia].
  - intros n. unfold wait_then. destruct (Nat.ltb_spec (n + t) t); [lia|].
    replace (n + t - t) with n by lia. reflexivity.
Qed.
End Line.

(* SEEN TO A HORIZON. The first T + 1 places of a history of the row, one place a tick. *)
Section Horizon.
Inductive pref : nat -> nat -> list nat -> Prop :=
| pref0 : forall j, pref 0 j [j]
| pref_stay : forall T j l, pref T j l -> pref (S T) j (j :: l)
| pref_step : forall T j l, pref T j l -> pref (S T) (S j) (S j :: l).

Fixpoint prefs (T j : nat) : list (list nat) :=
  match T with
  | 0 => [[j]]
  | S T' => map (cons j) (prefs T' j) ++
            match j with 0 => [] | S j' => map (cons j) (prefs T' j') end
  end.

Fixpoint binom (n k : nat) {struct n} : nat :=
  match k, n with
  | 0, _ => 1
  | S _, 0 => 0
  | S k', S n' => binom n' k' + binom n' k
  end.
Fixpoint sumC (T j : nat) : nat :=
  match j with 0 => binom T 0 | S j' => sumC T j' + binom T j end.

Lemma binom_0 : forall n, binom n 0 = 1. Proof. destruct n; reflexivity. Qed.
Lemma binom_SS : forall n k, binom (S n) (S k) = binom n k + binom n (S k). Proof. reflexivity. Qed.
Lemma sumC_at_0 : forall j, sumC 0 j = 1.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [sumC]. rewrite IH. reflexivity. Qed.
Lemma sumC_0 : forall T, sumC T 0 = 1. Proof. intros T. cbn [sumC]. apply binom_0. Qed.
Lemma pascal_sum : forall T j, sumC (S T) (S j) = sumC T (S j) + sumC T j.
Proof.
  intros T. induction j as [|j IH].
  - cbn [sumC]. rewrite !binom_0, binom_SS, binom_0. lia.
  - cbn [sumC] in *. rewrite (binom_SS T (S j)). lia.
Qed.

Lemma pref_head : forall T j l, pref T j l -> exists t, l = j :: t.
Proof. intros T j l H. destruct H; eexists; reflexivity. Qed.

Lemma prefs_spec : forall T j l, In l (prefs T j) <-> pref T j l.
Proof.
  induction T as [|T IH]; intros j l; simpl.
  - split.
    + intros [E|[]]. subst. constructor.
    + intros H. inversion H; subst. left. reflexivity.
  - rewrite in_app_iff. split.
    + intros [H|H].
      * apply in_map_iff in H. destruct H as [l' [E Hl']]. subst. apply pref_stay. apply IH. exact Hl'.
      * destruct j as [|j']; [destruct H|]. apply in_map_iff in H. destruct H as [l' [E Hl']]. subst.
        apply pref_step. apply IH. exact Hl'.
    + intros H. inversion H as [| T0 j0 l0 Hp | T0 j0 l0 Hp]; subst.
      * left. apply in_map_iff. exists l0. split; [reflexivity | apply IH; exact Hp].
      * right. apply in_map_iff. exists l0. split; [reflexivity | apply IH; exact Hp].
Qed.

Lemma nodup_map_cons : forall (a : nat) (L : list (list nat)), NoDup L -> NoDup (map (cons a) L).
Proof.
  intros a L H. induction H as [|l L Hin Hnd IH]; simpl; constructor.
  - intros Hc. apply in_map_iff in Hc. destruct Hc as [l' [E Hl']]. injection E as E. subst. contradiction.
  - exact IH.
Qed.

Lemma nodup_app : forall (A : Type) (L1 L2 : list A), NoDup L1 -> NoDup L2 ->
  (forall a, In a L1 -> ~ In a L2) -> NoDup (L1 ++ L2).
Proof.
  intros A L1 L2 H1 H2 Hd. induction H1 as [|a L1 Hin Hnd IH]; simpl.
  - exact H2.
  - constructor.
    + rewrite in_app_iff. intros [Hc|Hc]; [contradiction | exact (Hd a (or_introl eq_refl) Hc)].
    + apply IH. intros b Hb. apply Hd. right. exact Hb.
Qed.

Lemma prefs_nodup : forall T j, NoDup (prefs T j).
Proof.
  induction T as [|T IH]; intros j; simpl.
  - constructor; [intros [] | constructor].
  - apply nodup_app.
    + apply nodup_map_cons. apply IH.
    + destruct j as [|j']; [constructor | apply nodup_map_cons; apply IH].
    + intros a Ha Hb. destruct j as [|j']; [destruct Hb|].
      apply in_map_iff in Ha. destruct Ha as [l1 [E1 H1]].
      apply in_map_iff in Hb. destruct Hb as [l2 [E2 H2]].
      subst a. injection E2 as E2. subst l2.
      apply prefs_spec in H1. apply prefs_spec in H2.
      destruct (pref_head _ _ _ H1) as [t1 Et1]. destruct (pref_head _ _ _ H2) as [t2 Et2].
      rewrite Et1 in Et2. injection Et2 as Ej _. lia.
Qed.

Lemma prefs_length : forall T j, length (prefs T j) = sumC T j.
Proof.
  induction T as [|T IH]; intros j; simpl.
  - rewrite sumC_at_0. reflexivity.
  - rewrite app_length, map_length, IH. destruct j as [|j'].
    + rewrite !sumC_0. simpl. lia.
    + rewrite map_length, IH. rewrite pascal_sum. reflexivity.
Qed.

(* THE COUNT. There is a list, with no repeats, of exactly the stretches a history of j settlings in a row can show
   in its first T + 1 places, and its length is C(T,0) + C(T,1) + ... + C(T,j). *)
Theorem count_to_horizon : forall T j, exists L : list (list nat),
  NoDup L /\ (forall l, In l L <-> pref T j l) /\ length L = sumC T j.
Proof. intros T j. exists (prefs T j). split; [apply prefs_nodup | split; [apply prefs_spec | apply prefs_length]]. Qed.

(* A stretch is exactly the beginning of a history. *)
Theorem history_begins_with_a_stretch : forall T x, Hist nat one x -> pref T (x 0) (map x (seq 0 (S T))).
Proof.
  induction T as [|T IH]; intros x Hx.
  - simpl. constructor.
  - change (seq 0 (S (S T))) with (0 :: seq 1 (S T)). rewrite <- seq_shift, map_cons, map_map.
    assert (Hs : Hist nat one (fun n => x (S n))) by (intros n; apply Hx).
    specialize (IH (fun n => x (S n)) Hs). cbv beta in IH.
    destruct (Hx 0) as [E|E].
    + rewrite E in IH. apply pref_stay. exact IH.
    + unfold one in E. rewrite E. apply pref_step. exact IH.
Qed.

Theorem stretch_begins_a_history : forall T j l, pref T j l ->
  exists x, Hist nat one x /\ x 0 = j /\ map x (seq 0 (S T)) = l.
Proof.
  intros T j l H. induction H as [j | T j l H IH | T j l H IH].
  - exists (fun _ => j). split; [intros n; left; reflexivity | split; reflexivity].
  - destruct IH as [x [Hx [X0 Xl]]].
    exists (fun n => match n with 0 => j | S n' => x n' end). split; [|split].
    + intros [|n]; [left; exact X0 | apply Hx].
    + reflexivity.
    + change (seq 0 (S (S T))) with (0 :: seq 1 (S T)). rewrite <- seq_shift, map_cons, map_map. apply f_equal2; [reflexivity | exact Xl].
  - destruct IH as [x [Hx [X0 Xl]]].
    exists (fun n => match n with 0 => S j | S n' => x n' end). split; [|split].
    + intros [|n]; [right; unfold one; rewrite X0; reflexivity | apply Hx].
    + reflexivity.
    + change (seq 0 (S (S T))) with (0 :: seq 1 (S T)). rewrite <- seq_shift, map_cons, map_map. apply f_equal2; [reflexivity | exact Xl].
Qed.
(* THE SAME COUNT WHEN A RECORD MAY CLIMB SEVERAL PLACES IN ONE TICK. *)
Inductive prefJ : nat -> nat -> list nat -> Prop :=
| prefJ0 : forall j, prefJ 0 j [j]
| prefJ_next : forall T j i l, i <= j -> prefJ T i l -> prefJ (S T) j (j :: l).

Fixpoint prefsJ (T j : nat) : list (list nat) :=
  match T with
  | 0 => [[j]]
  | S T' => flat_map (fun i => map (cons j) (prefsJ T' i)) (seq 0 (S j))
  end.

Lemma prefJ_head : forall T j l, prefJ T j l -> exists t, l = j :: t.
Proof. intros T j l H. destruct H; eexists; reflexivity. Qed.

Lemma prefsJ_spec : forall T j l, In l (prefsJ T j) <-> prefJ T j l.
Proof.
  induction T as [|T IH]; intros j l.
  - simpl. split.
    + intros [E|[]]. subst. constructor.
    + intros H. inversion H; subst. left. reflexivity.
  - cbn [prefsJ]. rewrite in_flat_map. split.
    + intros [i [Hi Hl]]. apply in_seq in Hi. apply in_map_iff in Hl. destruct Hl as [l' [E Hl']]. subst.
      apply prefJ_next with (i := i); [lia | apply IH; exact Hl'].
    + intros H. inversion H as [| T0 j0 i l0 Hi Hp]; subst.
      exists i. split; [apply in_seq; lia | apply in_map_iff; exists l0; split; [reflexivity | apply IH; exact Hp]].
Qed.

Lemma nodup_flat_map : forall (A : Type) (f : nat -> list A) (L : list nat), NoDup L ->
  (forall i, In i L -> NoDup (f i)) ->
  (forall i i' a, In i L -> In i' L -> i <> i' -> In a (f i) -> ~ In a (f i')) ->
  NoDup (flat_map f L).
Proof.
  intros A f L HL. induction HL as [|i L Hin Hnd IH]; intros Hf Hd; simpl.
  - constructor.
  - apply nodup_app.
    + apply Hf. left. reflexivity.
    + apply IH.
      * intros i' Hi'. apply Hf. right. exact Hi'.
      * intros i1 i2 a H1 H2. apply Hd; right; assumption.
    + intros a Ha Hb. apply in_flat_map in Hb. destruct Hb as [i' [Hi' Ha']].
      apply (Hd i i' a); [left; reflexivity | right; exact Hi' | | exact Ha | exact Ha'].
      intros E. subst. contradiction.
Qed.

Lemma prefsJ_nodup : forall T j, NoDup (prefsJ T j).
Proof.
  induction T as [|T IH]; intros j.
  - simpl. constructor; [intros [] | constructor].
  - cbn [prefsJ]. apply nodup_flat_map.
    + apply seq_NoDup.
    + intros i _. apply nodup_map_cons. apply IH.
    + intros i i' a _ _ Ne Ha Hb.
      apply in_map_iff in Ha. destruct Ha as [l1 [E1 H1]].
      apply in_map_iff in Hb. destruct Hb as [l2 [E2 H2]].
      subst a. injection E2 as E2. subst l2.
      apply prefsJ_spec in H1. apply prefsJ_spec in H2.
      destruct (prefJ_head _ _ _ H1) as [t1 Et1]. destruct (prefJ_head _ _ _ H2) as [t2 Et2].
      rewrite Et1 in Et2. injection Et2 as Ej _. apply Ne. exact Ej.
Qed.

Lemma binom_gt : forall n k, n < k -> binom n k = 0.
Proof.
  induction n as [|n IH]; intros k H; destruct k as [|k]; try lia.
  - reflexivity.
  - rewrite binom_SS. rewrite (IH k) by lia. rewrite (IH (S k)) by lia. reflexivity.
Qed.
Lemma binom_nn : forall n, binom n n = 1.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite binom_SS, IH. rewrite (binom_gt n (S n)) by lia. reflexivity.
Qed.

Fixpoint hock (T j : nat) : nat := match j with 0 => binom (T + 0) 0 | S j' => hock T j' + binom (T + j) j end.
Lemma hockey : forall T j, hock T j = binom (S T + j) j.
Proof.
  intros T. induction j as [|j IH]; simpl.
  - rewrite !binom_0. reflexivity.
  - rewrite IH. replace (T + S j) with (S (T + j)) by lia. rewrite binom_SS. simpl. lia.
Qed.

Fixpoint sumto (g : nat -> nat) (n : nat) : nat := match n with 0 => g 0 | S n' => sumto g n' + g (S n') end.

Lemma sumto_ext : forall g g' n, (forall i, g i = g' i) -> sumto g n = sumto g' n.
Proof. intros g g' n E. induction n as [|n IH]; simpl; [apply E | rewrite IH, E; reflexivity]. Qed.

Lemma hock_sumto : forall T j, hock T j = sumto (fun i => binom (T + i) i) j.
Proof. intros T. induction j as [|j IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma length_flat_map_seq : forall (A : Type) (f : nat -> list A) j,
  length (flat_map f (seq 0 (S j))) = sumto (fun i => length (f i)) j.
Proof.
  intros A f. induction j as [|j IH].
  - simpl. rewrite app_nil_r. reflexivity.
  - rewrite seq_S, flat_map_app, app_length, IH. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma prefsJ_length : forall T j, length (prefsJ T j) = binom (T + j) j.
Proof.
  induction T as [|T IH]; intros j.
  - simpl. rewrite binom_nn. reflexivity.
  - cbn [prefsJ]. rewrite length_flat_map_seq.
    rewrite (sumto_ext _ (fun i => binom (T + i) i)) by (intros i; rewrite map_length; apply IH).
    rewrite <- hock_sumto. apply hockey.
Qed.

Theorem count_to_horizon_several : forall T j, exists L : list (list nat),
  NoDup L /\ (forall l, In l L <-> prefJ T j l) /\ length L = binom (T + j) j.
Proof. intros T j. exists (prefsJ T j). split; [apply prefsJ_nodup | split; [apply prefsJ_spec | apply prefsJ_length]]. Qed.

Theorem history_begins_with_a_stretch_several : forall T x, Hist nat several x -> prefJ T (x 0) (map x (seq 0 (S T))).
Proof.
  induction T as [|T IH]; intros x Hx.
  - simpl. constructor.
  - change (seq 0 (S (S T))) with (0 :: seq 1 (S T)). rewrite <- seq_shift, map_cons, map_map.
    assert (Hs : Hist nat several (fun n => x (S n))) by (intros n; apply Hx).
    specialize (IH (fun n => x (S n)) Hs). cbv beta in IH.
    apply prefJ_next with (i := x 1); [|exact IH].
    destruct (Hx 0) as [E|E]; [rewrite E; lia | unfold several in E; lia].
Qed.

(* Each stretch with several climbs a tick begins a history, so the stretches are exactly the beginnings. *)
Theorem stretch_begins_a_history_several : forall T j l, prefJ T j l ->
  exists x, Hist nat several x /\ x 0 = j /\ map x (seq 0 (S T)) = l.
Proof.
  intros T j l H. induction H as [j | T j i l Hij H IH].
  - exists (fun _ => j). split; [intros n; left; reflexivity | split; reflexivity].
  - destruct IH as [x [Hx [X0 Xl]]].
    exists (fun n => match n with 0 => j | S n' => x n' end). split; [|split].
    + intros [|n]; [| apply Hx]. rewrite X0.
      destruct (Nat.eq_dec i j) as [E|E]; [left; exact E | right; unfold several; lia].
    + reflexivity.
    + change (seq 0 (S (S T))) with (0 :: seq 1 (S T)). rewrite <- seq_shift, map_cons, map_map.
      apply f_equal2; [reflexivity | exact Xl].
Qed.

(* AT MOST. Any list, with no repeats, of beginnings of histories that may climb several places a tick and start
   at j has at most C(T + j, j) entries. *)
Theorem beginnings_several_at_most : forall T j (L : list (list nat)), NoDup L ->
  (forall l, In l L -> exists x, Hist nat several x /\ x 0 = j /\ map x (seq 0 (S T)) = l) ->
  length L <= binom (T + j) j.
Proof.
  intros T j L Hnd HL. rewrite <- (prefsJ_length T j). apply NoDup_incl_length; [exact Hnd |].
  intros l Hl. destruct (HL l Hl) as [x [Hx [X0 Xl]]]. subst l. apply prefsJ_spec. rewrite <- X0.
  apply history_begins_with_a_stretch_several. exact Hx.
Qed.

(* And the count is attained: one list, with no repeats, of exactly those beginnings, of length C(T + j, j). *)
Theorem count_beginnings_several : forall T j, exists L : list (list nat),
  NoDup L /\
  (forall l, In l L <-> exists x, Hist nat several x /\ x 0 = j /\ map x (seq 0 (S T)) = l) /\
  length L = binom (T + j) j.
Proof.
  intros T j. exists (prefsJ T j). split; [apply prefsJ_nodup | split; [| apply prefsJ_length]].
  intros l. rewrite prefsJ_spec. split.
  - apply stretch_begins_a_history_several.
  - intros [x [Hx [X0 Xl]]]. subst l. rewrite <- X0. apply history_begins_with_a_stretch_several. exact Hx.
Qed.
End Horizon.

(* THE CUPS THEMSELVES. A row of cups, true for up. A tick may turn any cups up and never turns one down; a rule about
   which cups may turn together is any relation inside that. The reading is the number of cups still down. *)
Section Cups.
Definition downs (c : list bool) : nat := length (filter negb c).
Definition turns_up (c c' : list bool) : Prop :=
  length c' = length c /\ forall k, nth k c false = true -> nth k c' false = true.
Definition rule_turns_up (R : list bool -> list bool -> Prop) : Prop := forall c c', R c c' -> turns_up c c'.
Definition cup_history (R : list bool -> list bool -> Prop) (c : nat -> list bool) : Prop :=
  forall n, R (c n) (c (S n)).

Lemma turns_up_downs : forall c c', turns_up c c' -> downs c' <= downs c.
Proof.
  induction c as [|a r IH]; intros c' [Hl Hk].
  - destruct c' as [|a' r']; [reflexivity | discriminate].
  - destruct c' as [|a' r']; [discriminate |]. injection Hl as Hl.
    assert (Hr : downs r' <= downs r).
    { apply IH. split; [exact Hl |]. intros k. exact (Hk (S k)). }
    specialize (Hk 0). simpl in Hk. unfold downs in *. simpl.
    destruct a, a'; simpl; [lia | discriminate (Hk eq_refl) | lia | lia].
Qed.

(* The count of cups still down, under any rule, is a history of the row with several climbs a tick. *)
Theorem cup_count_is_a_history : forall R c, rule_turns_up R -> cup_history R c ->
  Hist nat several (fun n => downs (c n)).
Proof.
  intros R c HR Hc n. pose proof (turns_up_downs _ _ (HR _ _ (Hc n))) as Hle.
  destruct (Nat.eq_dec (downs (c (S n))) (downs (c n))) as [E|E]; [left; exact E | right; unfold several; lia].
Qed.

Lemma downs_all_down : forall d, downs (repeat false d) = d.
Proof. induction d as [|d IH]; [reflexivity |]. unfold downs in *. simpl. rewrite IH. reflexivity. Qed.

(* AT MOST, FOR THE CUPS. Whatever rule says which cups may turn together, the different beginnings of the count,
   from d cups down, are at most C(T + d, d). *)
Theorem cup_beginnings_at_most : forall R, rule_turns_up R -> forall T d (L : list (list nat)), NoDup L ->
  (forall l, In l L -> exists c, cup_history R c /\ c 0 = repeat false d /\
     map (fun n => downs (c n)) (seq 0 (S T)) = l) ->
  length L <= binom (T + d) d.
Proof.
  intros R HR T d L Hnd HL. apply beginnings_several_at_most; [exact Hnd |].
  intros l Hl. destruct (HL l Hl) as [c [Hc [C0 Cl]]].
  exists (fun n => downs (c n)). split; [apply (cup_count_is_a_history R); assumption |].
  split; [rewrite C0; apply downs_all_down | exact Cl].
Qed.

(* With every turn allowed, every such beginning occurs: k cups down is the row with its last k cups down. *)
Definition cups_of (d k : nat) : list bool := repeat true (d - k) ++ repeat false k.

Lemma downs_cups_of : forall d k, downs (cups_of d k) = k.
Proof.
  intros d k. unfold downs, cups_of. rewrite filter_app.
  assert (E : forall a, filter negb (repeat true a) = []) by (induction a as [|a IH]; [reflexivity | exact IH]).
  rewrite E. simpl. apply downs_all_down.
Qed.

Lemma nth_cups : forall a b i, nth i (repeat true a ++ repeat false b) false = (i <? a).
Proof.
  induction a as [|a IH]; intros b i.
  - simpl. rewrite nth_repeat. destruct i; reflexivity.
  - destruct i as [|i]; [reflexivity |]. simpl. rewrite IH. reflexivity.
Qed.

Lemma cups_of_turns_up : forall d k k', k' <= k -> k <= d -> turns_up (cups_of d k) (cups_of d k').
Proof.
  intros d k k' Hk Hd. unfold cups_of. split.
  - rewrite !app_length, !repeat_length. lia.
  - intros i. rewrite !nth_cups. intros Hi. apply Nat.ltb_lt in Hi. apply Nat.ltb_lt. lia.
Qed.

Theorem cup_beginnings_all_occur : forall T d l, prefJ T d l ->
  exists c, cup_history turns_up c /\ c 0 = repeat false d /\ map (fun n => downs (c n)) (seq 0 (S T)) = l.
Proof.
  intros T d l Hp. destruct (stretch_begins_a_history_several T d l Hp) as [x [Hx [X0 Xl]]].
  assert (Hdown : forall n, x (S n) <= x n).
  { intros n. destruct (Hx n) as [E|E]; [rewrite E; lia | unfold several in E; lia]. }
  assert (Hle : forall n, x n <= d).
  { induction n as [|n IH]; [rewrite X0; lia | specialize (Hdown n); lia]. }
  exists (fun n => cups_of d (x n)). split; [| split].
  - intros n. apply cups_of_turns_up; [apply Hdown | apply Hle].
  - rewrite X0. unfold cups_of. rewrite Nat.sub_diag. reflexivity.
  - rewrite <- Xl. apply map_ext. intros n. apply downs_cups_of.
Qed.

(* EXACTLY, FOR THE CUPS. With every turn allowed, the different beginnings of the count number C(T + d, d). *)
Theorem cup_count_exact : forall T d, exists L : list (list nat),
  NoDup L /\
  (forall l, In l L <-> exists c, cup_history turns_up c /\ c 0 = repeat false d /\
     map (fun n => downs (c n)) (seq 0 (S T)) = l) /\
  length L = binom (T + d) d.
Proof.
  intros T d. exists (prefsJ T d). split; [apply prefsJ_nodup | split; [| apply prefsJ_length]].
  intros l. rewrite prefsJ_spec. split; [apply cup_beginnings_all_occur |].
  intros [c [Hc [C0 Cl]]]. subst l.
  assert (Hd : downs (c 0) = d) by (rewrite C0; apply downs_all_down).
  rewrite <- Hd. apply (history_begins_with_a_stretch_several T (fun n => downs (c n))).
  apply (cup_count_is_a_history turns_up); [intros a b H; exact H | exact Hc].
Qed.

(* AT MOST ONE CUP A TICK. A tick that turns cups up and lowers the count by at most one. *)
Definition turns_one (c c' : list bool) : Prop := turns_up c c' /\ downs c <= S (downs c').

Theorem cup_count_is_a_history_one : forall R c, (forall a b, R a b -> turns_one a b) -> cup_history R c ->
  Hist nat one (fun n => downs (c n)).
Proof.
  intros R c HR Hc n. destruct (HR _ _ (Hc n)) as [Hu Hs]. pose proof (turns_up_downs _ _ Hu) as Hle.
  destruct (Nat.eq_dec (downs (c (S n))) (downs (c n))) as [E|E]; [left; exact E | right; unfold one; lia].
Qed.

Theorem cup_beginnings_one_at_most : forall R, (forall a b, R a b -> turns_one a b) ->
  forall T d (L : list (list nat)), NoDup L ->
  (forall l, In l L -> exists c, cup_history R c /\ c 0 = repeat false d /\
     map (fun n => downs (c n)) (seq 0 (S T)) = l) ->
  length L <= sumC T d.
Proof.
  intros R HR T d L Hnd HL. rewrite <- (prefs_length T d). apply NoDup_incl_length; [exact Hnd |].
  intros l Hl. destruct (HL l Hl) as [c [Hc [C0 Cl]]]. subst l. apply prefs_spec.
  assert (Hd : downs (c 0) = d) by (rewrite C0; apply downs_all_down).
  rewrite <- Hd. apply (history_begins_with_a_stretch T (fun n => downs (c n))).
  apply (cup_count_is_a_history_one R); assumption.
Qed.

(* EXACTLY, ONE CUP A TICK. With every single turn allowed, the different beginnings of the count number
   C(T,0) + C(T,1) + ... + C(T,d). *)
Theorem cup_count_one_exact : forall T d, exists L : list (list nat),
  NoDup L /\
  (forall l, In l L <-> exists c, cup_history turns_one c /\ c 0 = repeat false d /\
     map (fun n => downs (c n)) (seq 0 (S T)) = l) /\
  length L = sumC T d.
Proof.
  intros T d. exists (prefs T d). split; [apply prefs_nodup | split; [| apply prefs_length]].
  intros l. rewrite prefs_spec. split.
  - intros Hp. destruct (stretch_begins_a_history T d l Hp) as [x [Hx [X0 Xl]]].
    assert (Hdown : forall n, x (S n) <= x n /\ x n <= S (x (S n))).
    { intros n. destruct (Hx n) as [E|E]; [rewrite E; lia | unfold one in E; lia]. }
    assert (Hle : forall n, x n <= d).
    { induction n as [|n IH]; [rewrite X0; lia | specialize (Hdown n); lia]. }
    exists (fun n => cups_of d (x n)). split; [| split].
    + intros n. split; [apply cups_of_turns_up; [apply Hdown | apply Hle] |].
      rewrite !downs_cups_of. apply Hdown.
    + rewrite X0. unfold cups_of. rewrite Nat.sub_diag. reflexivity.
    + rewrite <- Xl. apply map_ext. intros n. apply downs_cups_of.
  - intros [c [Hc [C0 Cl]]]. subst l.
    assert (Hd : downs (c 0) = d) by (rewrite C0; apply downs_all_down).
    rewrite <- Hd. apply (history_begins_with_a_stretch T (fun n => downs (c n))).
    apply (cup_count_is_a_history_one turns_one); [intros a b H; exact H | exact Hc].
Qed.
End Cups.

(* TWO LEVELS. An outer row whose every rung is an inner row of d0 settlings. A place is (outer settlings left,
   inner settlings left). The inner row settles one place at a time; only when it has come to a point (0 left)
   may the outer row take one step, and the inner row starts afresh. *)
Section Levels.
Variable d0 : nat.
Definition hF (p : nat * nat) : nat := fst p * S d0 + snd p.
Definition stepF (p q : nat * nat) : Prop :=
  (fst q = fst p /\ snd p = S (snd q)) \/ (fst p = S (fst q) /\ snd p = 0 /\ snd q = d0).
Definition nextF (p : nat * nat) : nat * nat :=
  match snd p with S b => (fst p, b) | 0 => (pred (fst p), d0) end.

Lemma stepF_lowers : forall p q, stepF p q -> hF q < hF p.
Proof.
  intros [a b] [a' b']. unfold stepF, hF. simpl. intros [[E1 E2]|[E1 [E2 E3]]]; subst; simpl; lia.
Qed.

Lemma nextF_step : forall p j, hF p = S j -> stepF p (nextF p) /\ hF (nextF p) = j.
Proof.
  intros [a b] j. unfold hF, stepF, nextF. simpl. destruct b as [|b]; simpl.
  - destruct a as [|a]; simpl; intros E; [lia|]. split.
    + right. split; [reflexivity | split; reflexivity].
    + lia.
  - intros E. split; [left; split; reflexivity | lia].
Qed.

Definition two_level_peel := peel (nat * nat) hF stepF nextF stepF_lowers nextF_step.
Definition two_level_settled_is_isolated := settled_is_isolated (nat * nat) hF stepF nextF stepF_lowers nextF_step.
Definition two_level_gone_after := gone_after (nat * nat) hF stepF nextF stepF_lowers nextF_step.
Definition two_level_no_certificate := no_certificate (nat * nat) hF stepF nextF nextF_step.

(* Seen from above (keep only the outer place), a two-level history is a history of the outer row. *)
Theorem seen_from_above_is_a_history : forall x, Hist (nat * nat) stepF x -> Hist nat one (fun n => fst (x n)).
Proof.
  intros x Hx n. cbv beta. destruct (Hx n) as [E|[[E1 _]|[E1 _]]].
  - left. rewrite E. reflexivity.
  - left. exact E1.
  - right. unfold one. exact E1.
Qed.

(* The outer row moves only on a point: whenever the outer place changes, the inner row had fully settled. *)
Theorem outer_moves_only_on_a_point : forall x n, Hist (nat * nat) stepF x ->
  fst (x (S n)) <> fst (x n) -> snd (x n) = 0.
Proof.
  intros x n Hx Hne. destruct (Hx n) as [E|[[E1 _]|[_ [E2 _]]]].
  - exfalso. apply Hne. rewrite E. reflexivity.
  - contradiction.
  - exact E2.
Qed.

(* Settled above needs settled below. *)
Theorem settled_above_and_below : forall p, hF p = 0 <-> (fst p = 0 /\ snd p = 0).
Proof.
  intros [a b]. unfold hF. simpl. split.
  - intros E. destruct a as [|a]; simpl in E; [split; [reflexivity | exact E] | lia].
  - intros [-> ->]. reflexivity.
Qed.

(* What is inside: d1 outer settlings over inner rows of d0 make d1 * (d0 + 1) + d0 settlings in all. *)
Theorem two_level_dimension : forall d1, hF (d1, d0) = d1 * S d0 + d0.
Proof. reflexivity. Qed.
End Levels.




Print Assumptions h_step_down.
Print Assumptions h_antitone.
Print Assumptions rests_at_floor.
Print Assumptions iter_h.
Print Assumptions iter_step.
Print Assumptions branch_hist.
Print Assumptions branch_h_ge.
Print Assumptions branch_agree.
Print Assumptions branch_differs.
Print Assumptions peel.
Print Assumptions nothing_above.
Print Assumptions hold_hist.
Print Assumptions hold_agree.
Print Assumptions settled_is_isolated.
Print Assumptions alone_from_that_tick.
Print Assumptions round_of_removal.
Print Assumptions gone_after.
Print Assumptions left_until.
Print Assumptions unsettled_has_twin.
Print Assumptions no_certificate.
Print Assumptions round_one_is_not_standing_alone.
Print Assumptions go_history.
Print Assumptions go_lowers.
Print Assumptions cell_nothing_stands_alone.
Print Assumptions cell_never_peels.
Print Assumptions one_lowers.
Print Assumptions one_next.
Print Assumptions several_lowers.
Print Assumptions several_next.
Print Assumptions line_of_the_ones_below.
Print Assumptions binom_0.
Print Assumptions binom_SS.
Print Assumptions sumC_at_0.
Print Assumptions sumC_0.
Print Assumptions pascal_sum.
Print Assumptions pref_head.
Print Assumptions prefs_spec.
Print Assumptions nodup_map_cons.
Print Assumptions nodup_app.
Print Assumptions prefs_nodup.
Print Assumptions prefs_length.
Print Assumptions count_to_horizon.
Print Assumptions history_begins_with_a_stretch.
Print Assumptions stretch_begins_a_history.
Print Assumptions prefJ_head.
Print Assumptions prefsJ_spec.
Print Assumptions nodup_flat_map.
Print Assumptions prefsJ_nodup.
Print Assumptions binom_gt.
Print Assumptions binom_nn.
Print Assumptions hockey.
Print Assumptions sumto_ext.
Print Assumptions hock_sumto.
Print Assumptions length_flat_map_seq.
Print Assumptions prefsJ_length.
Print Assumptions count_to_horizon_several.
Print Assumptions history_begins_with_a_stretch_several.
Print Assumptions stretch_begins_a_history_several.
Print Assumptions beginnings_several_at_most.
Print Assumptions count_beginnings_several.
Print Assumptions turns_up_downs.
Print Assumptions cup_count_is_a_history.
Print Assumptions downs_all_down.
Print Assumptions cup_beginnings_at_most.
Print Assumptions downs_cups_of.
Print Assumptions nth_cups.
Print Assumptions cups_of_turns_up.
Print Assumptions cup_beginnings_all_occur.
Print Assumptions cup_count_exact.
Print Assumptions cup_count_is_a_history_one.
Print Assumptions cup_beginnings_one_at_most.
Print Assumptions cup_count_one_exact.
Print Assumptions stepF_lowers.
Print Assumptions nextF_step.
Print Assumptions seen_from_above_is_a_history.
Print Assumptions outer_moves_only_on_a_point.
Print Assumptions settled_above_and_below.
Print Assumptions two_level_dimension.
Print Assumptions row_peel.
Print Assumptions row_settled_is_isolated.
Print Assumptions row_gone_after.
Print Assumptions row_left_until.
Print Assumptions row_several_peel.
Print Assumptions two_level_peel.
Print Assumptions two_level_settled_is_isolated.
Print Assumptions two_level_gone_after.
Print Assumptions two_level_no_certificate.

End InsideSpace.

Module LevelUp.
(* THE LEVEL-UP. A machine above standing on a machine below. No axioms, nothing admitted.
   A machine here is: states, moves, a record into an order that no move takes down, a price on every move,
   and the toll (a move that takes the record up costs at least one).
   Below, one yes-or-no reading of the record ("has it settled?") that only goes up.
   The machine above may move only while that reading says yes. *)

Section LevelUp.
(* the machine below *)
Variables (SM MM RM : Type) (stepM : MM -> SM -> SM) (lvM : SM -> RM) (leM : RM -> RM -> Prop) (costM : MM -> nat).
Hypothesis leM_refl : forall a, leM a a.
Hypothesis leM_trans : forall a b c, leM a b -> leM b c -> leM a c.
Hypothesis monoM : forall m s, leM (lvM s) (lvM (stepM m s)).
Hypothesis tollM : forall m s, ~ leM (lvM (stepM m s)) (lvM s) -> 1 <= costM m.
(* the machine above *)
Variables (SN MN RN : Type) (stepN : MN -> SN -> SN) (lvN : SN -> RN) (leN : RN -> RN -> Prop) (costN : MN -> nat).
Hypothesis leN_refl : forall a, leN a a.
Hypothesis leN_trans : forall a b c, leN a b -> leN b c -> leN a c.
Hypothesis monoN : forall n s, leN (lvN s) (lvN (stepN n s)).
Hypothesis tollN : forall n s, ~ leN (lvN (stepN n s)) (lvN s) -> 1 <= costN n.
(* the settled question below *)
Variable top : RM -> bool.
Hypothesis top_up : forall a b, leM a b -> top a = true -> top b = true.

Fixpoint runM (l : list MM) (s : SM) : SM := match l with [] => s | m :: l' => runM l' (stepM m s) end.
Fixpoint totalM (l : list MM) : nat := match l with [] => 0 | m :: l' => costM m + totalM l' end.

(* the two together: a move is a move below, or a move above that does nothing until the one below has settled *)
Inductive MC : Type := inner (m : MM) | outer (n : MN).
Definition stepC (mv : MC) (s : SN * SM) : SN * SM :=
  match mv with
  | inner m => (fst s, stepM m (snd s))
  | outer n => if top (lvM (snd s)) then (stepN n (fst s), snd s) else s
  end.
Definition costC (mv : MC) : nat := match mv with inner m => costM m | outer n => costN n end.
Definition lvC (s : SN * SM) : RN * RM := (lvN (fst s), lvM (snd s)).
Definition leC (a b : RN * RM) : Prop := leN (fst a) (fst b) /\ leM (snd a) (snd b).
Fixpoint runC (l : list MC) (s : SN * SM) : SN * SM := match l with [] => s | mv :: l' => runC l' (stepC mv s) end.
Fixpoint totalC (l : list MC) : nat := match l with [] => 0 | mv :: l' => costC mv + totalC l' end.
Fixpoint inners (l : list MC) : list MM :=
  match l with [] => [] | inner m :: l' => m :: inners l' | outer _ :: l' => inners l' end.
Fixpoint costOut (l : list MC) : nat :=
  match l with [] => 0 | inner _ :: l' => costOut l' | outer n :: l' => costN n + costOut l' end.

(* 1. THE TWO TOGETHER ARE A MACHINE OF THE SAME KIND. *)
Theorem leC_refl : forall a, leC a a.
Proof. intros a. split; [apply leN_refl | apply leM_refl]. Qed.
Theorem leC_trans : forall a b c, leC a b -> leC b c -> leC a c.
Proof. intros a b c [A1 A2] [B1 B2]. split; [eapply leN_trans | eapply leM_trans]; eassumption. Qed.

Theorem record_never_goes_down : forall mv s, leC (lvC s) (lvC (stepC mv s)).
Proof.
  intros [m|n] s; unfold stepC, lvC, leC; simpl.
  - split; [apply leN_refl | apply monoM].
  - destruct (top (lvM (snd s))); simpl; split;
      [apply monoN | apply leM_refl | apply leN_refl | apply leM_refl].
Qed.

Theorem toll_holds : forall mv s, ~ leC (lvC (stepC mv s)) (lvC s) -> 1 <= costC mv.
Proof.
  intros [m|n] s; unfold stepC, lvC, leC; simpl.
  - intros H. apply (tollM m (snd s)). intros B. apply H. split; [apply leN_refl | exact B].
  - destruct (top (lvM (snd s))); simpl; intros H.
    + apply (tollN n (fst s)). intros B. apply H. split; [exact B | apply leM_refl].
    + exfalso. apply H. split; [apply leN_refl | apply leM_refl].
Qed.

Theorem something_settles : forall (sN : SN) sM m, ~ leM (lvM (stepM m sM)) (lvM sM) ->
  ~ leC (lvC (stepC (inner m) (sN, sM))) (lvC (sN, sM)).
Proof. intros sN sM m H [_ B]. simpl in B. exact (H B). Qed.

(* bookkeeping *)
Lemma total_split : forall l, totalC l = totalM (inners l) + costOut l.
Proof. induction l as [|[m|n] l IH]; simpl; lia. Qed.

Lemma snd_run : forall l s, snd (runC l s) = runM (inners l) (snd s).
Proof.
  induction l as [|[m|n] l IH]; intros s; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite IH. destruct (top (lvM (snd s))); reflexivity.
Qed.

Lemma runM_mono : forall l s, leM (lvM s) (lvM (runM l s)).
Proof.
  induction l as [|m l IH]; intros s; simpl.
  - apply leM_refl.
  - eapply leM_trans; [apply monoM | apply IH].
Qed.

Lemma top_stays : forall l s, top (lvM s) = true -> top (lvM (runM l s)) = true.
Proof. intros l s T. exact (top_up _ _ (runM_mono l s) T). Qed.

(* 2. A POINT IS NOT DEAD WHEN IT SHUTS: once the one below has settled it stays settled under every move of the two. *)
Theorem the_point_stays : forall mv s, top (lvM (snd s)) = true -> top (lvM (snd (stepC mv s))) = true.
Proof.
  intros [m|n] s T; unfold stepC; simpl.
  - exact (top_up _ _ (monoM m (snd s)) T).
  - rewrite T. simpl. exact T.
Qed.

(* 3. THE NEXT LEVEL STEPS ON THE SETTLED POINT. While the one below has not settled, the one above does not move. *)
Lemma above_waits : forall l s, top (lvM (snd (runC l s))) = false -> fst (runC l s) = fst s.
Proof.
  induction l as [|mv l IH]; intros s E; simpl in *.
  - reflexivity.
  - rewrite (IH _ E). destruct mv as [m|n]; unfold stepC; simpl.
    + reflexivity.
    + destruct (top (lvM (snd s))) eqn:T; [|reflexivity]. exfalso.
      rewrite snd_run in E. unfold stepC in E. rewrite T in E. simpl in E.
      rewrite (top_stays (inners l) (snd s) T) in E. discriminate.
Qed.

Theorem steps_only_on_a_settled_point : forall l s,
  ~ leN (lvN (fst (runC l s))) (lvN (fst s)) -> top (lvM (snd (runC l s))) = true.
Proof.
  intros l s H. destruct (top (lvM (snd (runC l s)))) eqn:E; [reflexivity|]. exfalso.
  apply H. rewrite (above_waits l s E). apply leN_refl.
Qed.

(* 4. SEEN FROM ABOVE, a run of the two is a run of the one above with waits in it. *)
Theorem seen_from_above : forall mv s,
  fst (stepC mv s) = fst s \/ exists n, fst (stepC mv s) = stepN n (fst s).
Proof.
  intros [m|n] s; unfold stepC; simpl.
  - left. reflexivity.
  - destruct (top (lvM (snd s))); simpl; [right; exists n; reflexivity | left; reflexivity].
Qed.

(* 5. THE TOLL CARRIES UP. *)
Lemma free_below_does_not_rise : forall l s, totalM l = 0 -> ~ ~ leM (lvM (runM l s)) (lvM s).
Proof.
  induction l as [|m l IH]; intros s Z; simpl in *.
  - intros K. apply K. apply leM_refl.
  - assert (Z1 : costM m = 0) by lia. assert (Z2 : totalM l = 0) by lia.
    intros K. apply (IH (stepM m s) Z2). intros A.
    assert (NN : ~ ~ leM (lvM (stepM m s)) (lvM s)).
    { intros K2. pose proof (tollM m s K2). lia. }
    apply NN. intros B. apply K. eapply leM_trans; eassumption.
Qed.

Lemma free_above_does_not_rise : forall l s, costOut l = 0 -> ~ ~ leN (lvN (fst (runC l s))) (lvN (fst s)).
Proof.
  induction l as [|[m|n] l IH]; intros s Z; simpl in *.
  - intros K. apply K. apply leN_refl.
  - exact (IH (fst s, stepM m (snd s)) Z).
  - assert (Z1 : costN n = 0) by lia. assert (Z2 : costOut l = 0) by lia.
    destruct (top (lvM (snd s))) eqn:T.
    + intros K. apply (IH (stepN n (fst s), snd s) Z2). simpl. intros A.
      assert (NN : ~ ~ leN (lvN (stepN n (fst s))) (lvN (fst s))).
      { intros K2. pose proof (tollN n (fst s) K2). lia. }
      apply NN. intros B. apply K. eapply leN_trans; eassumption.
    + exact (IH s Z2).
Qed.

Lemma rise_above_is_paid_above : forall l s,
  ~ leN (lvN (fst (runC l s))) (lvN (fst s)) -> 1 <= costOut l.
Proof.
  intros l s H. destruct (costOut l) eqn:Z; [|lia]. exfalso. exact (free_above_does_not_rise l s Z H).
Qed.

Theorem settling_below_is_paid_below : forall l s,
  top (lvM s) = false -> top (lvM (runM l s)) = true -> 1 <= totalM l.
Proof.
  intros l s F T. destruct (totalM l) eqn:Z; [|lia]. exfalso.
  apply (free_below_does_not_rise l s Z). intros B.
  rewrite (top_up _ _ B T) in F. discriminate.
Qed.

(* Two levels: moving the record above, from a start where the one below has not settled, costs at least two. *)
Theorem two_tolls : forall l s, top (lvM (snd s)) = false ->
  ~ leN (lvN (fst (runC l s))) (lvN (fst s)) -> 2 <= totalC l.
Proof.
  intros l s F H.
  pose proof (rise_above_is_paid_above l s H) as O.
  pose proof (steps_only_on_a_settled_point l s H) as T. rewrite snd_run in T.
  pose proof (settling_below_is_paid_below (inners l) (snd s) F T) as I.
  rewrite total_split. lia.
Qed.

(* AT THE MOMENT OF THE MOVE: one move changes the upper state only on a state where the lower one had already settled. *)
Theorem moves_only_on_a_settled_state : forall mv s, fst (stepC mv s) <> fst s -> top (lvM (snd s)) = true.
Proof.
  intros [m|n] s H; unfold stepC in H; simpl in H.
  - exfalso. apply H. reflexivity.
  - destruct (top (lvM (snd s))) eqn:T; [reflexivity|]. exfalso. apply H. reflexivity.
Qed.
Theorem rises_only_on_a_settled_state : forall mv s,
  ~ leN (lvN (fst (stepC mv s))) (lvN (fst s)) -> top (lvM (snd s)) = true.
Proof. intros mv s H. apply (moves_only_on_a_settled_state mv s). intros E. apply H. rewrite E. apply leN_refl. Qed.

(* SEEN FROM ABOVE, RUN FORM: the upper state after a run of the pair is the upper state after a run of the upper
   machine alone (the upper moves that took effect, in order). *)
Fixpoint runN (l : list MN) (s : SN) : SN := match l with [] => s | n :: l' => runN l' (stepN n s) end.
Theorem run_seen_from_above : forall l s, exists l' : list MN, fst (runC l s) = runN l' (fst s).
Proof.
  induction l as [|mv l IH]; intros s.
  - exists []. reflexivity.
  - simpl. destruct (IH (stepC mv s)) as [l' E].
    destruct (seen_from_above mv s) as [W|[n W]].
    + exists l'. rewrite E, W. reflexivity.
    + exists (n :: l'). rewrite E, W. reflexivity.
Qed.

(* SOME RUN SETTLES IT. *)
Lemma runC_app : forall l1 l2 s, runC (l1 ++ l2) s = runC l2 (runC l1 s).
Proof. induction l1 as [|mv l1 IH]; intros l2 s; simpl; [reflexivity | apply IH]. Qed.
Lemma inner_run : forall l s, runC (map inner l) s = (fst s, runM l (snd s)).
Proof.
  induction l as [|m l IH]; intros s; simpl.
  - destruct s; reflexivity.
  - rewrite IH. reflexivity.
Qed.
Theorem a_settling_run_below_settles_the_pair : forall l sN sM,
  ~ leM (lvM (runM l sM)) (lvM sM) -> ~ leC (lvC (runC (map inner l) (sN, sM))) (lvC (sN, sM)).
Proof. intros l sN sM H [_ B]. apply H. rewrite inner_run in B. exact B. Qed.
(* and the pair can be taken all the way up: settle below, then one move above *)
Theorem the_pair_can_be_settled_to_the_top : forall lM n sN sM,
  top (lvM (runM lM sM)) = true -> ~ leN (lvN (stepN n sN)) (lvN sN) ->
  ~ leN (lvN (fst (runC (map inner lM ++ [outer n]) (sN, sM)))) (lvN sN).
Proof.
  intros lM n sN sM T R. rewrite runC_app, inner_run. simpl. rewrite T. simpl. exact R.
Qed.

(* Any number of levels, one step at a time. If settling the one below, from a given kind of start, costs at least c,
   then making a yes-or-no reading of the record above come true costs at least c + 1. The two together are again a
   machine of the same kind (1 above), with a reading that only goes up, so this applies to them again. *)
Variable c : nat.
Variable startM : SM -> Prop.
Hypothesis settle_cost : forall l s, startM s -> top (lvM (runM l s)) = true -> c <= totalM l.
Variable topN : RN -> bool.
Hypothesis topN_up : forall a b, leN a b -> topN a = true -> topN b = true.

Theorem one_more_level_one_more_toll : forall l s,
  startM (snd s) -> topN (lvN (fst s)) = false -> topN (lvN (fst (runC l s))) = true -> S c <= totalC l.
Proof.
  intros l s St F T.
  assert (R : ~ leN (lvN (fst (runC l s))) (lvN (fst s))).
  { intros B. rewrite (topN_up _ _ B T) in F. discriminate. }
  pose proof (rise_above_is_paid_above l s R) as O.
  pose proof (steps_only_on_a_settled_point l s R) as Tp. rewrite snd_run in Tp.
  pose proof (settle_cost (inners l) (snd s) St Tp) as I.
  rewrite total_split. lia.
Qed.

Theorem reading_above_only_goes_up : forall a b : RN * RM, leC a b -> topN (fst a) = true -> topN (fst b) = true.
Proof. intros a b [A _] T. exact (topN_up _ _ A T). Qed.

End LevelUp.

(* WHAT THE LEVEL ABOVE STANDS ON. Here the upper machine READS the lower record when it moves, and "settled" is the
   stronger kind: a settled lower record can no longer change at all (shut stays shut the way it shut).
   Then everything the upper machine ever read is still exactly what is there at the end of any run. *)
Section Reads.
Variables (SM MM RM : Type) (stepM : MM -> SM -> SM) (lvM : SM -> RM) (leM : RM -> RM -> Prop).
Hypothesis leM_refl : forall a, leM a a.
Hypothesis leM_trans : forall a b c, leM a b -> leM b c -> leM a c.
Hypothesis monoM : forall m s, leM (lvM s) (lvM (stepM m s)).
Variables (SN MN : Type) (stepN : MN -> RM -> SN -> SN).
Variable top : RM -> bool.
Hypothesis top_final : forall a b, top a = true -> leM a b -> b = a.

Inductive MR : Type := innerR (m : MM) | outerR (n : MN).
Definition stepR (mv : MR) (s : SN * SM) : SN * SM :=
  match mv with
  | innerR m => (fst s, stepM m (snd s))
  | outerR n => if top (lvM (snd s)) then (stepN n (lvM (snd s)) (fst s), snd s) else s
  end.
Fixpoint runR (l : list MR) (s : SN * SM) : SN * SM := match l with [] => s | mv :: l' => runR l' (stepR mv s) end.
(* the values the upper machine read, in order *)
Fixpoint reads (l : list MR) (s : SN * SM) : list RM :=
  match l with
  | [] => []
  | innerR m :: l' => reads l' (stepR (innerR m) s)
  | outerR n :: l' => if top (lvM (snd s)) then lvM (snd s) :: reads l' (stepR (outerR n) s)
                      else reads l' (stepR (outerR n) s)
  end.

Lemma lower_only_rises : forall l s, leM (lvM (snd s)) (lvM (snd (runR l s))).
Proof.
  induction l as [|[m|n] l IH]; intros s; simpl.
  - apply leM_refl.
  - eapply leM_trans; [apply monoM | apply (IH (fst s, stepM m (snd s)))].
  - destruct (top (lvM (snd s))); [exact (IH (stepN n (lvM (snd s)) (fst s), snd s)) | exact (IH s)].
Qed.

Theorem a_settled_record_does_not_move : forall l s, top (lvM (snd s)) = true -> lvM (snd (runR l s)) = lvM (snd s).
Proof. intros l s T. exact (top_final _ _ T (lower_only_rises l s)). Qed.

Theorem what_was_read_is_what_is_there : forall l s r, In r (reads l s) -> lvM (snd (runR l s)) = r.
Proof.
  induction l as [|[m|n] l IH]; intros s r H; simpl in *.
  - destruct H.
  - apply IH. exact H.
  - destruct (top (lvM (snd s))) eqn:T.
    + destruct H as [E|H].
      * subst r. apply (a_settled_record_does_not_move l (stepN n (lvM (snd s)) (fst s), snd s)). exact T.
      * apply IH. exact H.
    + apply IH. exact H.
Qed.
End Reads.


Print Assumptions leC_refl.
Print Assumptions leC_trans.
Print Assumptions record_never_goes_down.
Print Assumptions toll_holds.
Print Assumptions something_settles.
Print Assumptions total_split.
Print Assumptions snd_run.
Print Assumptions runM_mono.
Print Assumptions top_stays.
Print Assumptions the_point_stays.
Print Assumptions above_waits.
Print Assumptions steps_only_on_a_settled_point.
Print Assumptions seen_from_above.
Print Assumptions free_below_does_not_rise.
Print Assumptions free_above_does_not_rise.
Print Assumptions rise_above_is_paid_above.
Print Assumptions settling_below_is_paid_below.
Print Assumptions two_tolls.
Print Assumptions moves_only_on_a_settled_state.
Print Assumptions rises_only_on_a_settled_state.
Print Assumptions run_seen_from_above.
Print Assumptions runC_app.
Print Assumptions inner_run.
Print Assumptions a_settling_run_below_settles_the_pair.
Print Assumptions the_pair_can_be_settled_to_the_top.
Print Assumptions one_more_level_one_more_toll.
Print Assumptions reading_above_only_goes_up.
Print Assumptions lower_only_rises.
Print Assumptions a_settled_record_does_not_move.
Print Assumptions what_was_read_is_what_is_there.

End LevelUp.

Module Tower.
(* A TOWER OF ANY HEIGHT. Level 0 is a machine; every level above is a copy that may move only once the level just
   below it has settled. No axioms, nothing admitted.
   Result: from a start where levels 0..k are all unsettled, settling level k costs at least k + 1. *)

Section Tower.
Variables (SM MM RM : Type) (stepM : MM -> SM -> SM) (lvM : SM -> RM) (leM : RM -> RM -> Prop) (costM : MM -> nat).
Hypothesis leM_refl : forall a, leM a a.
Hypothesis leM_trans : forall a b c, leM a b -> leM b c -> leM a c.
Hypothesis monoM : forall m s, leM (lvM s) (lvM (stepM m s)).
Hypothesis tollM : forall m s, ~ leM (lvM (stepM m s)) (lvM s) -> 1 <= costM m.
Variable top : RM -> bool.
Hypothesis top_up : forall a b, leM a b -> top a = true -> top b = true.

Fixpoint runM (l : list MM) (s : SM) : SM := match l with [] => s | m :: l' => runM l' (stepM m s) end.
Fixpoint totalM (l : list MM) : nat := match l with [] => 0 | m :: l' => costM m + totalM l' end.

Lemma runM_mono : forall l s, leM (lvM s) (lvM (runM l s)).
Proof.
  induction l as [|m l IH]; intros s; simpl.
  - apply leM_refl.
  - eapply leM_trans; [apply monoM | apply IH].
Qed.

Lemma top_stays : forall l s, top (lvM s) = true -> top (lvM (runM l s)) = true.
Proof. intros l s T. exact (top_up _ _ (runM_mono l s) T). Qed.

Lemma free_does_not_rise : forall l s, totalM l = 0 -> ~ ~ leM (lvM (runM l s)) (lvM s).
Proof.
  induction l as [|m l IH]; intros s Z; simpl in *.
  - intros K. apply K. apply leM_refl.
  - assert (Z1 : costM m = 0) by lia. assert (Z2 : totalM l = 0) by lia.
    intros K. apply (IH (stepM m s) Z2). intros A.
    assert (NN : ~ ~ leM (lvM (stepM m s)) (lvM s)).
    { intros K2. pose proof (tollM m s K2). lia. }
    apply NN. intros B. apply K. eapply leM_trans; eassumption.
Qed.

Lemma settling_is_paid : forall l s, top (lvM s) = false -> top (lvM (runM l s)) = true -> 1 <= totalM l.
Proof.
  intros l s F T. destruct (totalM l) eqn:Z; [|lia]. exfalso.
  apply (free_does_not_rise l s Z). intros B. rewrite (top_up _ _ B T) in F. discriminate.
Qed.

(* the tower *)
Definition St := nat -> SM.
Definition upd (st : St) (i : nat) (v : SM) : St := fun j => if j =? i then v else st j.
Definition gate (st : St) (i : nat) : bool := match i with 0 => true | S i' => top (lvM (st i')) end.
Definition stepT (mv : nat * MM) (st : St) : St :=
  if gate st (fst mv) then upd st (fst mv) (stepM (snd mv) (st (fst mv))) else st.
Fixpoint runT (l : list (nat * MM)) (st : St) : St := match l with [] => st | mv :: l' => runT l' (stepT mv st) end.
Fixpoint totalT (l : list (nat * MM)) : nat := match l with [] => 0 | mv :: l' => costM (snd mv) + totalT l' end.

(* the moves that actually took effect at level i, and what was charged at level i *)
Fixpoint eff (i : nat) (l : list (nat * MM)) (st : St) : list MM :=
  match l with
  | [] => []
  | mv :: l' => if (fst mv =? i) && gate st (fst mv) then snd mv :: eff i l' (stepT mv st) else eff i l' (stepT mv st)
  end.
Fixpoint costAt (i : nat) (l : list (nat * MM)) : nat :=
  match l with [] => 0 | mv :: l' => (if fst mv =? i then costM (snd mv) else 0) + costAt i l' end.
Fixpoint sumAt (k : nat) (l : list (nat * MM)) : nat :=
  match k with 0 => costAt 0 l | S k' => sumAt k' l + costAt (S k') l end.

(* the tower is a machine of the same kind: its record (one reading per level) never goes down, and the toll holds *)
Definition leT (a b : nat -> RM) : Prop := forall i, leM (a i) (b i).
Definition lvT (st : St) : nat -> RM := fun i => lvM (st i).

Theorem tower_record_never_goes_down : forall mv st, leT (lvT st) (lvT (stepT mv st)).
Proof.
  intros [i m] st j. unfold lvT, stepT. simpl. destruct (gate st i); [|apply leM_refl].
  unfold upd. destruct (Nat.eqb_spec j i) as [E|E]; [subst; apply monoM | apply leM_refl].
Qed.

Theorem tower_toll_holds : forall mv st, ~ leT (lvT (stepT mv st)) (lvT st) -> 1 <= costM (snd mv).
Proof.
  intros [i m] st H. simpl. unfold lvT, stepT in H. simpl in H. destruct (gate st i).
  - apply (tollM m (st i)). intros B. apply H. intros j. unfold upd.
    destruct (Nat.eqb_spec j i) as [E|E]; [subst; exact B | apply leM_refl].
  - exfalso. apply H. intros j. apply leM_refl.
Qed.

(* each level runs its own machine on the moves that took effect there *)
Lemma level_run : forall l st i, runT l st i = runM (eff i l st) (st i).
Proof.
  induction l as [|[j m] l IH]; intros st i; simpl.
  - reflexivity.
  - rewrite IH. unfold stepT. simpl.
    destruct (Nat.eqb_spec j i) as [E|E]; simpl.
    + subst j. destruct (gate st i); simpl.
      * unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * reflexivity.
    + destruct (gate st j); simpl.
      * unfold upd. destruct (Nat.eqb_spec i j) as [E2|E2]; [exfalso; apply E; symmetry; exact E2 | reflexivity].
      * reflexivity.
Qed.

Lemma eff_cost : forall i l st, totalM (eff i l st) <= costAt i l.
Proof.
  intros i. induction l as [|[j m] l IH]; intros st; simpl.
  - lia.
  - pose proof (IH (stepT (j, m) st)) as I.
    destruct (Nat.eqb_spec j i) as [E|E]; simpl.
    + destruct (gate st j); simpl; lia.
    + lia.
Qed.

(* A POINT IS NOT DEAD: once a level has settled it stays settled for the rest of any run of the tower. *)
Theorem tower_point_stays : forall l st i, top (lvM (st i)) = true -> top (lvM (runT l st i)) = true.
Proof. intros l st i T. rewrite level_run. apply top_stays. exact T. Qed.

(* THE NEXT LEVEL STEPS ON THE SETTLED POINT: while level i is unsettled at the end, level i + 1 never moved. *)
Lemma nothing_took_effect_above : forall l st i, top (lvM (runT l st i)) = false -> eff (S i) l st = [].
Proof.
  induction l as [|[j m] l IH]; intros st i E.
  - reflexivity.
  - simpl. simpl in E. rewrite (IH _ _ E).
    destruct (Nat.eqb_spec j (S i)) as [J|J]; simpl; [|reflexivity].
    subst j. simpl. destruct (top (lvM (st i))) eqn:T; [|reflexivity]. exfalso.
    pose proof (tower_point_stays ((S i, m) :: l) st i T) as K. simpl in K. rewrite K in E. discriminate.
Qed.

Theorem tower_waits : forall l st i, top (lvM (runT l st i)) = false -> runT l st (S i) = st (S i).
Proof. intros l st i E. rewrite level_run. rewrite (nothing_took_effect_above l st i E). reflexivity. Qed.

Theorem settled_above_means_settled_below : forall l st i,
  top (lvM (st (S i))) = false -> top (lvM (runT l st (S i))) = true -> top (lvM (runT l st i)) = true.
Proof.
  intros l st i F T. destruct (top (lvM (runT l st i))) eqn:E; [reflexivity|]. exfalso.
  rewrite (tower_waits l st i E) in T. rewrite T in F. discriminate.
Qed.

(* every level that settles pays at its own level *)
Lemma level_pays : forall l st i, top (lvM (st i)) = false -> top (lvM (runT l st i)) = true -> 1 <= costAt i l.
Proof.
  intros l st i F T. rewrite level_run in T.
  pose proof (settling_is_paid (eff i l st) (st i) F T). pose proof (eff_cost i l st). lia.
Qed.

(* what is charged level by level is no more than the whole bill *)
Fixpoint hsum (k j c : nat) : nat :=
  match k with 0 => if j =? 0 then c else 0 | S k' => hsum k' j c + (if j =? S k' then c else 0) end.
Lemma hsum_val : forall k j c, hsum k j c = if j <=? k then c else 0.
Proof.
  induction k as [|k IH]; intros j c; simpl.
  - destruct (Nat.eqb_spec j 0); destruct (Nat.leb_spec j 0); try lia; reflexivity.
  - rewrite IH. destruct (Nat.leb_spec j k); destruct (Nat.eqb_spec j (S k)); destruct (Nat.leb_spec j (S k)); lia.
Qed.
Lemma sumAt_cons : forall k mv l, sumAt k (mv :: l) = hsum k (fst mv) (costM (snd mv)) + sumAt k l.
Proof. induction k as [|k IH]; intros mv l; simpl; [reflexivity | rewrite IH; lia]. Qed.
Lemma sumAt_le : forall k l, sumAt k l <= totalT l.
Proof.
  intros k. induction l as [|mv l IH].
  - induction k as [|k IHk]; simpl in *; lia.
  - rewrite sumAt_cons. simpl. rewrite hsum_val. destruct (fst mv <=? k); lia.
Qed.

(* THE TOLL CARRIES UP, ANY HEIGHT. *)
Theorem every_level_pays : forall k l st, (forall i, i <= k -> top (lvM (st i)) = false) ->
  top (lvM (runT l st k)) = true -> S k <= sumAt k l.
Proof.
  induction k as [|k IH]; intros l st F T.
  - simpl. apply (level_pays l st 0 (F 0 (le_n 0)) T).
  - simpl.
    pose proof (level_pays l st (S k) (F (S k) (le_n _)) T) as Top.
    pose proof (settled_above_means_settled_below l st k (F (S k) (le_n _)) T) as Below.
    assert (F' : forall i, i <= k -> top (lvM (st i)) = false) by (intros i Hi; apply F; lia).
    pose proof (IH l st F' Below). lia.
Qed.

Theorem tower_cost : forall k l st, (forall i, i <= k -> top (lvM (st i)) = false) ->
  top (lvM (runT l st k)) = true -> S k <= totalT l.
Proof. intros k l st F T. pose proof (every_level_pays k l st F T). pose proof (sumAt_le k l). lia. Qed.

(* and when the top of the tower has settled, every level under it has *)
Theorem all_settled_below : forall k l st, (forall i, i <= k -> top (lvM (st i)) = false) ->
  top (lvM (runT l st k)) = true -> forall i, i <= k -> top (lvM (runT l st i)) = true.
Proof.
  induction k as [|k IH]; intros l st F T i Hi.
  - assert (i = 0) by lia. subst. exact T.
  - destruct (Nat.eq_dec i (S k)) as [E|E]; [subst; exact T|].
    apply IH; [intros j Hj; apply F; lia | | lia].
    apply settled_above_means_settled_below; [apply F; lia | exact T].
Qed.
(* at least one AT EACH level *)
Theorem each_level_pays_one : forall k l st, (forall i, i <= k -> top (lvM (st i)) = false) ->
  top (lvM (runT l st k)) = true -> forall i, i <= k -> 1 <= costAt i l.
Proof. intros k l st F T i Hi. apply (level_pays l st i (F i Hi)). exact (all_settled_below k l st F T i Hi). Qed.

Theorem leT_refl : forall a, leT a a.
Proof. intros a i. apply leM_refl. Qed.
Theorem leT_trans : forall a b c, leT a b -> leT b c -> leT a c.
Proof. intros a b c A B i. eapply leM_trans; [apply A | apply B]. Qed.

(* SOME RUN SETTLES THE TOWER. If one run l0 settles the machine from s0, then running l0 at level 0, then at level 1,
   and so on, settles every level up to k. So the starting conditions of tower_cost can be met. *)
Lemma runT_app : forall l1 l2 st, runT (l1 ++ l2) st = runT l2 (runT l1 st).
Proof. induction l1 as [|mv l1 IH]; intros l2 st; simpl; [reflexivity | apply IH]. Qed.

Lemma gate_after_own_move : forall st j v, gate (upd st j v) j = gate st j.
Proof.
  intros st [|j] v; simpl; [reflexivity|]. unfold upd.
  destruct (Nat.eqb_spec j (S j)) as [E|E]; [lia | reflexivity].
Qed.

Lemma run_one_level : forall l0 st j, gate st j = true ->
  forall i, runT (map (pair j) l0) st i = if i =? j then runM l0 (st j) else st i.
Proof.
  induction l0 as [|m l0 IH]; intros st j G i; simpl.
  - destruct (i =? j) eqn:E; [apply Nat.eqb_eq in E; subst; reflexivity | reflexivity].
  - unfold stepT. simpl. rewrite G.
    rewrite (IH (upd st j (stepM m (st j))) j) by (rewrite gate_after_own_move; exact G).
    unfold upd. rewrite Nat.eqb_refl. destruct (i =? j); reflexivity.
Qed.

Fixpoint climb (l0 : list MM) (k : nat) : list (nat * MM) :=
  match k with 0 => map (pair 0) l0 | S k' => climb l0 k' ++ map (pair (S k')) l0 end.

Lemma climb_reaches : forall l0 s0, top (lvM (runM l0 s0)) = true ->
  forall k i, runT (climb l0 k) (fun _ => s0) i = if i <=? k then runM l0 s0 else s0.
Proof.
  intros l0 s0 T. induction k as [|k IH]; intros i; simpl.
  - rewrite (run_one_level l0 (fun _ => s0) 0 eq_refl).
    destruct (Nat.eqb_spec i 0); destruct (Nat.leb_spec i 0); try lia; reflexivity.
  - rewrite runT_app.
    assert (G : gate (runT (climb l0 k) (fun _ => s0)) (S k) = true).
    { simpl. rewrite IH. rewrite Nat.leb_refl. exact T. }
    rewrite (run_one_level l0 _ (S k) G). rewrite !IH.
    destruct (Nat.eqb_spec i (S k)); destruct (Nat.leb_spec i k); destruct (Nat.leb_spec i (S k));
      destruct (Nat.leb_spec (S k) k); try lia; reflexivity.
Qed.

Theorem tower_can_settle : forall l0 s0 k, top (lvM (runM l0 s0)) = true ->
  top (lvM (runT (climb l0 k) (fun _ => s0) k)) = true.
Proof. intros l0 s0 k T. rewrite (climb_reaches l0 s0 T). rewrite Nat.leb_refl. exact T. Qed.

Lemma totalT_app : forall l1 l2, totalT (l1 ++ l2) = totalT l1 + totalT l2.
Proof. induction l1 as [|mv l1 IH]; intros l2; simpl; [reflexivity | rewrite IH; lia]. Qed.
Lemma totalT_level : forall l0 j, totalT (map (pair j) l0) = totalM l0.
Proof. induction l0 as [|m l0 IH]; intros j; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.
(* and that run costs exactly (k + 1) times what settling the machine once costs: the bound k + 1 is reached when that is 1 *)
Theorem climb_cost : forall l0 k, totalT (climb l0 k) = S k * totalM l0.
Proof.
  intros l0. induction k as [|k IH]; simpl.
  - rewrite totalT_level. lia.
  - rewrite totalT_app, totalT_level, IH. simpl. lia.
Qed.
End Tower.



Print Assumptions runM_mono.
Print Assumptions top_stays.
Print Assumptions free_does_not_rise.
Print Assumptions settling_is_paid.
Print Assumptions tower_record_never_goes_down.
Print Assumptions tower_toll_holds.
Print Assumptions level_run.
Print Assumptions eff_cost.
Print Assumptions tower_point_stays.
Print Assumptions nothing_took_effect_above.
Print Assumptions tower_waits.
Print Assumptions settled_above_means_settled_below.
Print Assumptions level_pays.
Print Assumptions hsum_val.
Print Assumptions sumAt_cons.
Print Assumptions sumAt_le.
Print Assumptions every_level_pays.
Print Assumptions tower_cost.
Print Assumptions all_settled_below.
Print Assumptions each_level_pays_one.
Print Assumptions leT_refl.
Print Assumptions leT_trans.
Print Assumptions runT_app.
Print Assumptions gate_after_own_move.
Print Assumptions run_one_level.
Print Assumptions climb_reaches.
Print Assumptions tower_can_settle.
Print Assumptions totalT_app.
Print Assumptions totalT_level.
Print Assumptions climb_cost.

End Tower.

Import InsideSpace LevelUp Tower.
(* JOINED. Ties the three parts above together. No axioms, nothing admitted.
   1. The next level steps only on a POINT: with a record of InsideSpace's kind below, the upper record can rise only
      if the lower record's history is a point standing alone in the space of histories.
   2. The pair is again a machine the level-up applies to: carried out for a third machine (three levels, three tolls).
   3. Not vacuous, and the bounds are reached. *)

Section Bridge.
Variable P : Type. Variable h : P -> nat. Variable step : P -> P -> Prop. Variable next : P -> P.
Hypothesis step_lowers : forall v u, step v u -> h u < h v.
Hypothesis next_step : forall v j, h v = S j -> step v (next v) /\ h (next v) = j.
Variables (SN MN RN : Type) (stepN : MN -> SN -> SN) (lvN : SN -> RN) (leN : RN -> RN -> Prop).
Hypothesis leN_refl : forall a, leN a a.

(* the lower machine: the record itself, with one move ("go": take the next place if there is one, else stay);
   higher in its order = fewer settlings left; "settled" = none left *)
Definition stepG (_ : unit) (v : P) : P := go P h next v.
Definition leG (a b : nat) : Prop := b <= a.
Definition topG (a : nat) : bool := a =? 0.
Lemma leG_refl : forall a, leG a a. Proof. intros a. unfold leG. lia. Qed.
Lemma leG_trans : forall a b c, leG a b -> leG b c -> leG a c. Proof. unfold leG. intros. lia. Qed.
Lemma monoG : forall m v, leG (h v) (h (stepG m v)).
Proof. intros m v. unfold leG, stepG. apply (go_lowers P h step next next_step). Qed.
Lemma topG_up : forall a b, leG a b -> topG a = true -> topG b = true.
Proof. unfold leG, topG. intros a b L T. apply Nat.eqb_eq in T. apply Nat.eqb_eq. lia. Qed.

Lemma run_is_iter : forall (l : list unit) v, LevelUp.runM P unit stepG l v = Nat.iter (length l) (go P h next) v.
Proof.
  induction l as [|m l IH]; intros v; simpl.
  - reflexivity.
  - rewrite IH. unfold stepG. rewrite <- Nat.iter_succ_r. reflexivity.
Qed.

(* In any run of the pair in which the upper record has risen: the lower record has taken t steps, t being
   the lower moves in the run; it is then at a place with nothing above it; and from that tick its history
   stands alone: any history that agrees with it up to tick t is the same history. *)
Theorem the_next_level_steps_only_on_a_point : forall (l : list (MC unit MN)) (s : SN * P),
  ~ leN (lvN (fst (runC P unit nat stepG h SN MN stepN topG l s))) (lvN (fst s)) ->
  let x := fun n => Nat.iter n (go P h next) (snd s) in
  let t := length (inners unit MN l) in
  snd (runC P unit nat stepG h SN MN stepN topG l s) = x t /\
  h (x t) = 0 /\
  (forall y, Hist P step y -> agree P t x y -> eqh P x y).
Proof.
  intros l s H x t.
  pose proof (steps_only_on_a_settled_point P unit nat stepG h leG leG_refl leG_trans monoG
                SN MN RN stepN lvN leN leN_refl topG topG_up l s H) as T.
  rewrite snd_run in T. rewrite run_is_iter in T. unfold topG in T. apply Nat.eqb_eq in T.
  split; [rewrite snd_run; rewrite run_is_iter; reflexivity|].
  split; [exact T|].
  intros y Hy Ag.
  exact (alone_from_that_tick P h step step_lowers x t
           (go_history P h step next next_step (snd s)) T y Hy Ag).
Qed.

(* So that history stands alone. (Read by itself this last line holds for any start, since the one-move
   record always climbs to a place with nothing above it; the theorem above is the one that carries the tick.) *)
Corollary the_history_below_stands_alone : forall (l : list (MC unit MN)) (s : SN * P),
  ~ leN (lvN (fst (runC P unit nat stepG h SN MN stepN topG l s))) (lvN (fst s)) ->
  isolated P step (fun n => Nat.iter n (go P h next) (snd s)).
Proof.
  intros l s H. destruct (the_next_level_steps_only_on_a_point l s H) as [_ [_ A]].
  exists (length (inners unit MN l)). exact A.
Qed.
End Bridge.

Section ThreeLevels.
Variables (SM MM RM : Type) (stepM : MM -> SM -> SM) (lvM : SM -> RM) (leM : RM -> RM -> Prop) (costM : MM -> nat).
Hypothesis leM_refl : forall a, leM a a.
Hypothesis leM_trans : forall a b c, leM a b -> leM b c -> leM a c.
Hypothesis monoM : forall m s, leM (lvM s) (lvM (stepM m s)).
Hypothesis tollM : forall m s, ~ leM (lvM (stepM m s)) (lvM s) -> 1 <= costM m.
Variables (SN MN RN : Type) (stepN : MN -> SN -> SN) (lvN : SN -> RN) (leN : RN -> RN -> Prop) (costN : MN -> nat).
Hypothesis leN_refl : forall a, leN a a.
Hypothesis leN_trans : forall a b c, leN a b -> leN b c -> leN a c.
Hypothesis monoN : forall n s, leN (lvN s) (lvN (stepN n s)).
Hypothesis tollN : forall n s, ~ leN (lvN (stepN n s)) (lvN s) -> 1 <= costN n.
Variable top : RM -> bool.
Hypothesis top_up : forall a b, leM a b -> top a = true -> top b = true.
Variables (SP MP RP : Type) (stepP : MP -> SP -> SP) (lvP : SP -> RP) (leP : RP -> RP -> Prop) (costP : MP -> nat).
Hypothesis leP_refl : forall a, leP a a.
Hypothesis leP_trans : forall a b c, leP a b -> leP b c -> leP a c.
Hypothesis tollP : forall n s, ~ leP (lvP (stepP n s)) (lvP s) -> 1 <= costP n.
Variable topN : RN -> bool.
Hypothesis topN_up : forall a b, leN a b -> topN a = true -> topN b = true.
Variable topP : RP -> bool.
Hypothesis topP_up : forall a b, leP a b -> topP a = true -> topP b = true.

Local Notation stepC' := (stepC SM MM RM stepM lvM SN MN stepN top).
Local Notation runC' := (runC SM MM RM stepM lvM SN MN stepN top).
Local Notation lvC' := (lvC SM RM lvM SN RN lvN).
Local Notation leC' := (leC RM leM RN leN).
Local Notation costC' := (costC MM costM MN costN).

Lemma runM_is_runC : forall l s, LevelUp.runM (SN * SM) (MC MM MN) stepC' l s = runC' l s.
Proof. induction l as [|mv l IH]; intros s; simpl; [reflexivity | apply IH]. Qed.
Lemma totalM_is_totalC : forall l, LevelUp.totalM (MC MM MN) costC' l = totalC MM costM MN costN l.
Proof. induction l as [|mv l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma settle0 : forall l s, top (lvM s) = false -> top (lvM (LevelUp.runM SM MM stepM l s)) = true ->
  1 <= LevelUp.totalM MM costM l.
Proof.
  intros l s F T.
  eapply LevelUp.settling_below_is_paid_below with (leM := leM) (lvM := lvM) (top := top) (stepM := stepM) (s := s); eauto.
Qed.

Definition topPair (a : RN * RM) : bool := topN (fst a).
Definition startPair (s : SN * SM) : Prop := top (lvM (snd s)) = false /\ topN (lvN (fst s)) = false.

Lemma settle1 : forall l s, startPair s ->
  topPair (lvC' (LevelUp.runM (SN * SM) (MC MM MN) stepC' l s)) = true -> 2 <= LevelUp.totalM (MC MM MN) costC' l.
Proof.
  intros l s [F1 F2] T. rewrite runM_is_runC in T. rewrite totalM_is_totalC.
  exact (one_more_level_one_more_toll SM MM RM stepM lvM leM costM leM_refl leM_trans monoM
           SN MN RN stepN lvN leN costN leN_refl leN_trans tollN top top_up
           1 (fun s => top (lvM s) = false) settle0 topN topN_up l s F1 F2 T).
Qed.

(* three DIFFERENT machines, each standing on the one below *)
Theorem three_levels_three_tolls : forall (l : list (MC (MC MM MN) MP)) (s : SP * (SN * SM)),
  top (lvM (snd (snd s))) = false -> topN (lvN (fst (snd s))) = false -> topP (lvP (fst s)) = false ->
  topP (lvP (fst (runC (SN * SM) (MC MM MN) (RN * RM) stepC' lvC' SP MP stepP topPair l s))) = true ->
  3 <= totalC (MC MM MN) costC' MP costP l.
Proof.
  intros l s F1 F2 F3 T.
  exact (one_more_level_one_more_toll (SN * SM) (MC MM MN) (RN * RM) stepC' lvC' leC' costC'
           (leC_refl RM leM leM_refl RN leN leN_refl) (leC_trans RM leM leM_trans RN leN leN_trans)
           (record_never_goes_down SM MM RM stepM lvM leM leM_refl monoM SN MN RN stepN lvN leN leN_refl monoN top)
           SP MP RP stepP lvP leP costP leP_refl leP_trans tollP
           topPair (reading_above_only_goes_up RM leM RN leN topN topN_up)
           2 startPair settle1 topP topP_up l s (conj F1 F2) F3 T).
Qed.
End ThreeLevels.

(* NOT VACUOUS, AND TIGHT. A counter that a paid move raises; "settled" = has reached 1. *)
Definition stepK (m : bool) (s : nat) : nat := if m then S s else s.
Definition costK (m : bool) : nat := if m then 1 else 0.
Definition topK (r : nat) : bool := 1 <=? r.
Lemma monoK : forall m s, s <= stepK m s. Proof. intros [|] s; simpl; lia. Qed.
Lemma tollK : forall m s, ~ stepK m s <= s -> 1 <= costK m. Proof. intros [|] s; simpl; lia. Qed.
Lemma topK_up : forall a b, a <= b -> topK a = true -> topK b = true.
Proof. unfold topK. intros a b L T. apply Nat.leb_le in T. apply Nat.leb_le. lia. Qed.

Definition two_tolls_K := LevelUp.two_tolls nat bool nat stepK (fun s => s) le costK Nat.le_refl Nat.le_trans monoK tollK
   nat bool nat stepK (fun s => s) le costK Nat.le_refl Nat.le_trans tollK topK topK_up.

Definition good : list (MC bool bool) := [inner bool bool true; outer bool bool true].
Theorem premises_met_and_bound_reached :
  topK (snd (0, 0)) = false /\
  ~ (fst (runC nat bool nat stepK (fun s => s) nat bool stepK topK good (0, 0)) <= fst (0, 0)) /\
  totalC bool costK bool costK good = 2.
Proof. split; [reflexivity | split; [simpl; lia | reflexivity]]. Qed.

(* "settled" in the level-up (the reading top) is not "at rest": top holds at 1 and the paid move still raises the record *)
Theorem settled_yet_still_rising : topK 1 = true /\ ~ stepK true 1 <= 1.
Proof. split; [reflexivity | simpl; lia]. Qed.

(* an upper move made too early changes nothing and is still charged *)
Theorem a_blocked_move_is_charged :
  stepC nat bool nat stepK (fun s => s) nat bool stepK topK (outer bool bool true) (0, 0) = (0, 0) /\
  costC bool costK bool costK (outer bool bool true) = 1.
Proof. split; reflexivity. Qed.

Theorem tower_bound_reached :
  topK (Tower.runT nat bool nat stepK (fun s => s) topK [(0, true); (1, true)] (fun _ => 0) 1) = true /\
  Tower.totalT bool costK [(0, true); (1, true)] = 2.
Proof. split; reflexivity. Qed.

Print Assumptions the_next_level_steps_only_on_a_point.
Print Assumptions the_history_below_stands_alone.
Print Assumptions run_is_iter.
Print Assumptions monoG.
Print Assumptions topG_up.
Print Assumptions three_levels_three_tolls.
Print Assumptions settle1.
Print Assumptions two_tolls_K.
Print Assumptions premises_met_and_bound_reached.
Print Assumptions settled_yet_still_rising.
Print Assumptions a_blocked_move_is_charged.
Print Assumptions tower_bound_reached.

(* ============================================================================================ *)
Module Compose.
(* Do Thiele machines compose, in a line and side by side, with laws?
   Standard library only. No axioms, nothing admitted.

   A machine here: states, moves, a record read off the state, an order on the record, a price on each move,
   and one yes/no reading of the record (the reading something standing on it would wait for).

   stack N M     N stands on M: a move of N does what it says only while M's reading says yes; otherwise it changes
                 nothing and is still charged. The stack's own reading: both levels say yes.
   stackU N M    the same, but the stack's reading is the upper level's alone.
   stackG N M g  the same, but every move of N has its own reading g of M's record to wait for.
   tens A B      side by side, neither waiting on the other. Reading: both say yes.   tensE: either says yes.
   One           one state, no moves, reading always yes.

   Iso X Y       the same machine up to renaming states and moves: steps, prices, the order of the records as read
                 off the states, and the reading all agree. *)

Record Mach := mk { St : Type; Mv : Type; Rc : Type;
  step : Mv -> St -> St; lv : St -> Rc; le : Rc -> Rc -> Prop; cost : Mv -> nat; top : Rc -> bool }.

Definition Thiele (X : Mach) : Prop :=
  (forall a, le X a a) /\
  (forall a b c, le X a b -> le X b c -> le X a c) /\
  (forall m s, le X (lv X s) (lv X (step X m s))) /\
  (forall m s, ~ le X (lv X (step X m s)) (lv X s) -> 1 <= cost X m) /\
  (forall a b, le X a b -> top X a = true -> top X b = true).

Definition stackG (N M : Mach) (gate : Mv N -> Rc M -> bool) : Mach :=
  mk (St N * St M) (Mv M + Mv N) (Rc N * Rc M)
     (fun mv s => match mv with
        | inl m => (fst s, step M m (snd s))
        | inr n => if gate n (lv M (snd s)) then (step N n (fst s), snd s) else s end)
     (fun s => (lv N (fst s), lv M (snd s)))
     (fun a b => le N (fst a) (fst b) /\ le M (snd a) (snd b))
     (fun mv => match mv with inl m => cost M m | inr n => cost N n end)
     (fun r => top N (fst r) && top M (snd r)).

Definition stack (N M : Mach) : Mach := stackG N M (fun _ r => top M r).

Definition stackU (N M : Mach) : Mach :=
  mk (St N * St M) (Mv M + Mv N) (Rc N * Rc M)
     (fun mv s => match mv with
        | inl m => (fst s, step M m (snd s))
        | inr n => if top M (lv M (snd s)) then (step N n (fst s), snd s) else s end)
     (fun s => (lv N (fst s), lv M (snd s)))
     (fun a b => le N (fst a) (fst b) /\ le M (snd a) (snd b))
     (fun mv => match mv with inl m => cost M m | inr n => cost N n end)
     (fun r => top N (fst r)).

Definition tensW (both : bool) (A B : Mach) : Mach :=
  mk (St A * St B) (Mv A + Mv B) (Rc A * Rc B)
     (fun mv s => match mv with
        | inl a => (step A a (fst s), snd s)
        | inr b => (fst s, step B b (snd s)) end)
     (fun s => (lv A (fst s), lv B (snd s)))
     (fun a b => le A (fst a) (fst b) /\ le B (snd a) (snd b))
     (fun mv => match mv with inl a => cost A a | inr b => cost B b end)
     (fun r => if both then top A (fst r) && top B (snd r) else top A (fst r) || top B (snd r)).
Definition tens := tensW true.
Definition tensE := tensW false.

Definition One : Mach :=
  mk unit Empty_set unit (fun _ s => s) (fun s => s) (fun _ _ => True)
     (fun mv => match mv with end) (fun _ => true).

Definition Iso (X Y : Mach) : Prop :=
  exists (f : St X -> St Y) (g : St Y -> St X) (fm : Mv X -> Mv Y) (gm : Mv Y -> Mv X),
    (forall s, g (f s) = s) /\ (forall t, f (g t) = t) /\
    (forall m, gm (fm m) = m) /\ (forall n, fm (gm n) = n) /\
    (forall m s, f (step X m s) = step Y (fm m) (f s)) /\
    (forall m, cost X m = cost Y (fm m)) /\
    (forall s s', le X (lv X s) (lv X s') <-> le Y (lv Y (f s)) (lv Y (f s'))) /\
    (forall s, top X (lv X s) = top Y (lv Y (f s))).

Fixpoint run (X : Mach) (l : list (Mv X)) (s : St X) : St X :=
  match l with [] => s | m :: l' => run X l' (step X m s) end.
Fixpoint total (X : Mach) (l : list (Mv X)) : nat :=
  match l with [] => 0 | m :: l' => cost X m + total X l' end.

Lemma run_cons : forall (Z : Mach) m l s, run Z (m :: l) s = run Z l (step Z m s).
Proof. reflexivity. Qed.
Lemma total_cons : forall (Z : Mach) m l, total Z (m :: l) = cost Z m + total Z l.
Proof. reflexivity. Qed.

Ltac open := unfold stack, stackU, stackG, tens, tensE, tensW, One in *; simpl in *.
Ltac parts := repeat match goal with
  | s : (_ * _)%type |- _ => destruct s
  | m : (_ + _)%type |- _ => destruct m
  | u : unit |- _ => destruct u
  | e : Empty_set |- _ => destruct e
  end; simpl in *.
Ltac cases := repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?
  | |- context [?a && ?b] => destruct a eqn:?; simpl
  | |- context [?a || ?b] => destruct a eqn:?; simpl
  end; simpl in *.
Ltac hyps := repeat match goal with
  | H : context [?a && ?b] |- _ => destruct a eqn:?; simpl in H
  | H : context [?a || ?b] |- _ => destruct a eqn:?; simpl in H
  end.
Ltac crush := intros; open; parts; cases; try reflexivity; try tauto; try congruence; try (intuition; fail);
  hyps; try reflexivity; try congruence; try tauto.

(* ---------------------------------------------------------------- they are machines again *)
Theorem stackG_is_a_machine : forall N M gate, Thiele N -> Thiele M -> Thiele (stackG N M gate).
Proof.
  intros N M gate (rN & tN & mN & pN & uN) (rM & tM & mM & pM & uM). unfold Thiele. open.
  split; [intros [a b]; simpl; split; auto|].
  split; [intros [a b] [c d] [e f] [H1 H2] [H3 H4]; simpl in *; split; eauto|].
  split.
  { intros [m|n] [sN sM]; simpl; [split; auto|].
    destruct (gate n (lv M sM)); simpl; split; auto. }
  split.
  { intros [m|n] [sN sM]; simpl; intro H.
    - apply (pM m sM). intro Q. apply H. split; auto.
    - destruct (gate n (lv M sM)); simpl in H.
      + apply (pN n sN). intro Q. apply H. split; auto.
      + exfalso. apply H. split; auto. }
  intros [a b] [c d] [H1 H2]; simpl in *. rewrite !andb_true_iff. intros [P Q]. split; eauto.
Qed.

Theorem stack_is_a_machine : forall N M, Thiele N -> Thiele M -> Thiele (stack N M).
Proof. intros. apply stackG_is_a_machine; assumption. Qed.

Theorem side_by_side_is_a_machine : forall both A B, Thiele A -> Thiele B -> Thiele (tensW both A B).
Proof.
  intros both A B (rA & tA & mA & pA & uA) (rB & tB & mB & pB & uB). unfold Thiele. open.
  split; [intros [a b]; simpl; split; auto|].
  split; [intros [a b] [c d] [e f] [H1 H2] [H3 H4]; simpl in *; split; eauto|].
  split; [intros [m|n] [sA sB]; simpl; split; auto|].
  split.
  { intros [m|n] [sA sB]; simpl; intro H.
    - apply (pA m sA). intro Q. apply H. split; auto.
    - apply (pB n sB). intro Q. apply H. split; auto. }
  intros [a b] [c d] [H1 H2]; simpl in *. destruct both.
  - rewrite !andb_true_iff. intros [P Q]. split; eauto.
  - rewrite !orb_true_iff. intros [P|Q]; [left|right]; eauto.
Qed.

(* ---------------------------------------------------------------- the unit *)
Theorem one_under_changes_nothing : forall N, Iso (stack N One) N.
Proof.
  intro N. unfold Iso.
  exists (fun s => fst s), (fun t => (t, tt)), (fun mv : Empty_set + Mv N => match mv with inl e => match e with end | inr n => n end),
         (fun n => inr n).
  repeat split; crush.
Qed.

Theorem one_on_top_changes_nothing : forall M, Iso (stack One M) M.
Proof.
  intro M. unfold Iso.
  exists (fun s => snd s), (fun t => (tt, t)), (fun mv : Mv M + Empty_set => match mv with inl m => m | inr e => match e with end end),
         (fun m => inl m).
  repeat split; crush.
Qed.

(* ---------------------------------------------------------------- joining order *)
Theorem joining_order_does_not_matter : forall P N M, Iso (stack P (stack N M)) (stack (stack P N) M).
Proof.
  intros P N M. unfold Iso.
  exists (fun s => ((fst s, fst (snd s)), snd (snd s))),
         (fun t => (fst (fst t), (snd (fst t), snd t))),
         (fun mv => match mv with
            | inl (inl m) => inl m | inl (inr n) => inr (inl n) | inr p => inr (inr p) end),
         (fun mv => match mv with
            | inl m => inl (inl m) | inr (inl n) => inl (inr n) | inr (inr p) => inr p end).
  repeat split; crush.
Qed.

(* ---------------------------------------------------------------- side by side: order, grouping, unit *)
Theorem side_by_side_either_way_round : forall A B, Iso (tens A B) (tens B A).
Proof.
  intros A B. unfold Iso.
  exists (fun s => (snd s, fst s)), (fun t => (snd t, fst t)),
         (fun mv => match mv with inl a => inr a | inr b => inl b end),
         (fun mv => match mv with inl b => inr b | inr a => inl a end).
  repeat split; crush.
Qed.

Theorem side_by_side_grouping_does_not_matter : forall A B C, Iso (tens A (tens B C)) (tens (tens A B) C).
Proof.
  intros A B C. unfold Iso.
  exists (fun s => ((fst s, fst (snd s)), snd (snd s))),
         (fun t => (fst (fst t), (snd (fst t), snd t))),
         (fun mv => match mv with
            | inl a => inl (inl a) | inr (inl b) => inl (inr b) | inr (inr c) => inr c end),
         (fun mv => match mv with
            | inl (inl a) => inl a | inl (inr b) => inr (inl b) | inr c => inr (inr c) end).
  repeat split; crush.
Qed.

Theorem one_beside_changes_nothing : forall A, Iso (tens A One) A.
Proof.
  intro A. unfold Iso.
  exists (fun s => fst s), (fun t => (t, tt)), (fun mv : Mv A + Empty_set => match mv with inl a => a | inr e => match e with end end),
         (fun a => inl a).
  repeat split; crush.
Qed.

(* ---------------------------------------------------------------- interchange *)
Section Interchange.
Variables A1 A2 B1 B2 : Mach.
(* two stacks side by side, against a pair standing on a pair *)
Definition X := tens (stack A2 A1) (stack B2 B1).
Definition Y := stack (tens A2 B2) (tens A1 B1).
Definition YE := stack (tens A2 B2) (tensE A1 B1).

Definition phi (s : (St A2 * St B2) * (St A1 * St B1)) : (St A2 * St A1) * (St B2 * St B1) :=
  ((fst (fst s), fst (snd s)), (snd (fst s), snd (snd s))).
Definition psi (s : (St A2 * St A1) * (St B2 * St B1)) : (St A2 * St B2) * (St A1 * St B1) :=
  ((fst (fst s), fst (snd s)), (snd (fst s), snd (snd s))).
Definition mu (m : (Mv A1 + Mv B1) + (Mv A2 + Mv B2)) : (Mv A1 + Mv A2) + (Mv B1 + Mv B2) :=
  match m with
  | inl (inl a1) => inl (inl a1) | inl (inr b1) => inr (inl b1)
  | inr (inl a2) => inl (inr a2) | inr (inr b2) => inr (inr b2) end.
Definition nu (m : (Mv A1 + Mv A2) + (Mv B1 + Mv B2)) : (Mv A1 + Mv B1) + (Mv A2 + Mv B2) :=
  match m with
  | inl (inl a1) => inl (inl a1) | inl (inr a2) => inr (inl a2)
  | inr (inl b1) => inl (inr b1) | inr (inr b2) => inr (inr b2) end.

(* every step of the pair on the pair is the same step of the two stacks, or it was held back *)
Theorem interchange_goes_one_way : forall (m : Mv Y) (s : St Y),
  phi (step Y m s) = step X (mu m) (phi s) \/ step Y m s = s.
Proof. unfold X, Y, phi, mu. crush. Qed.

Theorem lower_moves_agree : forall (m : Mv (tens A1 B1)) (s : St Y),
  phi (step Y (inl m) s) = step X (mu (inl m)) (phi s).
Proof. unfold X, Y, phi, mu. crush. Qed.

Theorem they_agree_once_both_below_say_yes : forall (m : Mv Y) (s : St Y),
  top (tens A1 B1) (lv (tens A1 B1) (snd s)) = true -> phi (step Y m s) = step X (mu m) (phi s).
Proof. unfold X, Y, phi, mu. intros m s. open. parts; intro H; rewrite ?H; try reflexivity;
  apply andb_true_iff in H; destruct H as [H1 H2]; rewrite ?H1, ?H2; reflexivity. Qed.

Lemma mu_keeps_the_price : forall m : Mv Y, cost X (mu m) = cost Y m.
Proof. unfold X, Y, mu. crush. Qed.

(* so whatever the pair on the pair can reach, the two stacks reach too, for no more *)
Theorem runs_go_one_way : forall (l : list (Mv Y)) (s : St Y),
  exists l' : list (Mv X), phi (run Y l s) = run X l' (phi s) /\ total X l' <= total Y l.
Proof.
  induction l as [|m l IH]; intro s.
  - exists []. split; [reflexivity | simpl; lia].
  - destruct (interchange_goes_one_way m s) as [E|E].
    + destruct (IH (step Y m s)) as [l' [R C]]. exists (mu m :: l'). split.
      * rewrite !run_cons. rewrite <- E. exact R.
      * rewrite !total_cons, mu_keeps_the_price. lia.
    + destruct (IH s) as [l' [R C]]. exists l'. split.
      * rewrite run_cons, E. exact R.
      * rewrite total_cons. lia.
Qed.

(* with "either says yes" as the reading of the pair below, it goes the other way *)
Theorem with_either_it_goes_the_other_way : forall (m : Mv X) (s : St X),
  psi (step X m s) = step YE (nu m) (psi s) \/ step X m s = s.
Proof. unfold X, YE, psi, nu. crush. Qed.

(* a reading for each move puts it right: then the two are the same machine *)
Theorem with_a_reading_for_each_move_they_are_the_same : forall gA gB,
  Iso (tens (stackG A2 A1 gA) (stackG B2 B1 gB))
      (stackG (tens A2 B2) (tens A1 B1)
              (fun mv r => match mv with inl a2 => gA a2 (fst r) | inr b2 => gB b2 (snd r) end)).
Proof.
  intros gA gB. unfold Iso. exists psi, phi, nu, mu. unfold psi, phi, nu, mu.
  repeat split; crush.
Qed.
End Interchange.

(* ---------------------------------------------------------------- the cup, and the places where the laws break *)
Definition Cup : Mach := mk bool unit bool (fun _ _ => true) (fun s => s) Bool.le (fun _ => 1) (fun r => r).

Theorem the_cup_is_a_machine : Thiele Cup.
Proof.
  unfold Thiele, Cup; simpl. repeat split.
  - intros []; simpl; auto.
  - intros [] [] []; simpl; auto; discriminate.
  - intros _ []; simpl; auto.
  - intros; lia.
  - intros [] []; simpl; auto; discriminate.
Qed.

(* interchange is not an equality: one cup below is up, the other is down, and an upper cup is tried *)
Theorem interchange_is_not_an_equality :
  exists (m : Mv (Y Cup Cup Cup Cup)) (s : St (Y Cup Cup Cup Cup)),
    phi Cup Cup Cup Cup (step (Y Cup Cup Cup Cup) m s) <> step (X Cup Cup Cup Cup) (mu Cup Cup Cup Cup m) (phi Cup Cup Cup Cup s).
Proof. exists (inr (inl tt)), ((false, false), (true, false)). simpl. discriminate. Qed.

(* and the two stacks reach a place the pair on the pair never does *)
Definition all_down : St (Y Cup Cup Cup Cup) := ((false, false), (false, false)).
Definition held (s : St (Y Cup Cup Cup Cup)) : Prop :=
  (fst (fst s) = true \/ snd (fst s) = true) -> (fst (snd s) = true /\ snd (snd s) = true).

Lemma held_is_kept : forall l s, held s -> held (run (Y Cup Cup Cup Cup) l s).
Proof.
  induction l as [|m l IH]; intros s H; [exact H|]. simpl. apply IH. clear IH.
  destruct s as [[a2 b2] [a1 b1]]. unfold held in *. simpl in *.
  destruct m as [[[]|[]]|[[]|[]]]; destruct a1, b1, a2, b2; simpl in *; intuition; discriminate.
Qed.

Theorem the_two_stacks_get_there :
  run (X Cup Cup Cup Cup) [inl (inl tt); inl (inr tt)] (phi Cup Cup Cup Cup all_down)
  = phi Cup Cup Cup Cup ((true, false), (true, false)).
Proof. reflexivity. Qed.

Theorem the_pair_on_the_pair_never_does : forall l,
  run (Y Cup Cup Cup Cup) l all_down <> ((true, false), (true, false)).
Proof.
  intros l E. pose proof (held_is_kept l all_down) as H.
  rewrite E in H. unfold held in H. simpl in H.
  assert (K : false = true \/ false = true -> false = true /\ false = true) by (intros [Q|Q]; discriminate).
  destruct (H K (or_introl eq_refl)) as [_ Q]. discriminate.
Qed.

(* said for every run: in the pair on the pair, an upper cup is never up while a lower cup on either side is down *)
Theorem nothing_above_is_up_until_both_below_are : forall l,
  fst (fst (run (Y Cup Cup Cup Cup) l all_down)) = true \/ snd (fst (run (Y Cup Cup Cup Cup) l all_down)) = true ->
  fst (snd (run (Y Cup Cup Cup Cup) l all_down)) = true /\ snd (snd (run (Y Cup Cup Cup Cup) l all_down)) = true.
Proof.
  intro l. apply (held_is_kept l all_down). unfold held, all_down. simpl. intros [Q|Q]; discriminate.
Qed.

(* with "either", the other inequality: a lower cup on the far side is up, and the near upper cup is tried *)
Theorem with_either_it_is_not_an_equality_either :
  exists (m : Mv (X Cup Cup Cup Cup)) (s : St (X Cup Cup Cup Cup)),
    psi Cup Cup Cup Cup (step (X Cup Cup Cup Cup) m s) <> step (YE Cup Cup Cup Cup) (nu Cup Cup Cup Cup m) (psi Cup Cup Cup Cup s).
Proof. exists (inl (inr tt)), ((false, false), (false, true)). simpl. discriminate. Qed.

(* the unit law needs the stack to read "both levels yes": with the upper reading alone, One on a cup is not the cup *)
Theorem with_the_upper_reading_alone_one_on_top_is_not_nothing : ~ Iso (stackU One Cup) Cup.
Proof.
  intros (f & g & fm & gm & gf & fg & _ & _ & _ & _ & _ & T).
  pose proof (T (tt, false)) as T1. pose proof (T (tt, true)) as T2. simpl in T1, T2.
  assert (E : f (tt, false) = f (tt, true)) by (rewrite <- T1, <- T2; reflexivity).
  pose proof (gf (tt, false)) as G1. pose proof (gf (tt, true)) as G2.
  rewrite E in G1. rewrite G1 in G2. discriminate.
Qed.

(* ---------------------------------------------------------------- "some run settles it" *)
Definition Settles (X : Mach) : Prop := exists l s, ~ le X (lv X (run X l s)) (lv X s).

Lemma a_run_below : forall N M gate (l : list (Mv M)) (sN : St N) (sM : St M),
  run (stackG N M gate) (map (fun m => inl m) l) (sN, sM) = (sN, run M l sM).
Proof. induction l as [|m l IH]; intros sN sM; [reflexivity|]. simpl. apply IH. Qed.

Lemma a_run_on_one_side : forall both A B (l : list (Mv A)) (sA : St A) (sB : St B),
  run (tensW both A B) (map (fun a => inl a) l) (sA, sB) = (run A l sA, sB).
Proof. induction l as [|m l IH]; intros sA sB; [reflexivity|]. simpl. apply IH. Qed.

(* a stack has a run that settles it as soon as the machine below has one (and the one above has a state at all) *)
Theorem a_stack_settles : forall N M gate, Settles M -> (exists sN : St N, True) -> Settles (stackG N M gate).
Proof.
  intros N M gate (l & s & H) (sN & _). exists (map (fun m => inl m) l), (sN, s).
  rewrite a_run_below. simpl. intros [_ Q]. apply H. exact Q.
Qed.

Theorem side_by_side_settles : forall both A B, Settles A -> (exists sB : St B, True) -> Settles (tensW both A B).
Proof.
  intros both A B (l & s & H) (sB & _). exists (map (fun a => inl a) l), (s, sB).
  rewrite a_run_on_one_side. simpl. intros [Q _]. apply H. exact Q.
Qed.

Lemma a_run_on_the_other_side : forall both A B (l : list (Mv B)) (sA : St A) (sB : St B),
  run (tensW both A B) (map (fun b => inr b) l) (sA, sB) = (sA, run B l sB).
Proof. induction l as [|m l IH]; intros sA sB; [reflexivity|]. simpl. apply IH. Qed.

Theorem side_by_side_settles_right : forall both A B, Settles B -> (exists sA : St A, True) -> Settles (tensW both A B).
Proof.
  intros both A B (l & s & H) (sA & _). exists (map (fun b => inr b) l), (sA, s).
  rewrite a_run_on_the_other_side. simpl. intros [_ Q]. apply H. exact Q.
Qed.

(* the do-nothing machine settles nothing: it keeps the toll and the order, but no run of it raises anything *)
Theorem the_unit_settles_nothing : ~ Settles One.
Proof. intros (l & s & H). apply H. simpl. exact I. Qed.

(* standing on is not symmetric: a cup on a machine that never says yes can never turn; that machine on a cup can *)
Definition Never : Mach :=
  mk unit Empty_set unit (fun _ s => s) (fun s => s) (fun _ _ => True)
     (fun mv => match mv with end) (fun _ => false).

Theorem standing_on_is_not_symmetric : ~ Iso (stack Never Cup) (stack Cup Never).
Proof.
  intros (f & g & fm & gm & gf & _ & _ & _ & C & _).
  pose proof (C (inl tt) (tt, false)) as E.
  assert (S : forall (mv : Mv (stack Cup Never)) (t : St (stack Cup Never)), step (stack Cup Never) mv t = t).
  { intros [e|u] t; [destruct e | reflexivity]. }
  rewrite S in E. simpl in E.
  pose proof (gf (tt, true)) as G1. pose proof (gf (tt, false)) as G2.
  rewrite E in G1. rewrite G2 in G1. discriminate.
Qed.

Print Assumptions a_stack_settles.
Print Assumptions side_by_side_settles.
Print Assumptions side_by_side_settles_right.
Print Assumptions the_unit_settles_nothing.
Print Assumptions standing_on_is_not_symmetric.
Print Assumptions stackG_is_a_machine.
Print Assumptions side_by_side_is_a_machine.
Print Assumptions one_under_changes_nothing.
Print Assumptions one_on_top_changes_nothing.
Print Assumptions joining_order_does_not_matter.
Print Assumptions side_by_side_either_way_round.
Print Assumptions side_by_side_grouping_does_not_matter.
Print Assumptions one_beside_changes_nothing.
Print Assumptions interchange_goes_one_way.
Print Assumptions they_agree_once_both_below_say_yes.
Print Assumptions runs_go_one_way.
Print Assumptions with_either_it_goes_the_other_way.
Print Assumptions with_a_reading_for_each_move_they_are_the_same.
Print Assumptions the_cup_is_a_machine.
Print Assumptions interchange_is_not_an_equality.
Print Assumptions the_two_stacks_get_there.
Print Assumptions the_pair_on_the_pair_never_does.
Print Assumptions nothing_above_is_up_until_both_below_are.
Print Assumptions with_either_it_is_not_an_equality_either.
Print Assumptions with_the_upper_reading_alone_one_on_top_is_not_nothing.
End Compose.

(* ============================================================================================ *)
Module ComposeBridge.
Import Compose.
(* The stack of Compose.v is the pair of LevelUp.v, move for move, so what LevelUp.v proves of the pair holds of the stack.
   Standard library only. No axioms, nothing admitted. *)

Section Bridge.
Variables N M : Mach.

Definition as_pair_move (mv : Mv M + Mv N) : MC (Mv M) (Mv N) :=
  match mv with inl m => inner (Mv M) (Mv N) m | inr n => outer (Mv M) (Mv N) n end.

Theorem same_step : forall (mv : Mv (stack N M)) (s : St (stack N M)),
  step (stack N M) mv s = stepC (St M) (Mv M) (Rc M) (step M) (lv M) (St N) (Mv N) (step N) (top M) (as_pair_move mv) s.
Proof. intros [m|n] s; reflexivity. Qed.

Theorem same_record : forall s : St (stack N M),
  lv (stack N M) s = lvC (St M) (Rc M) (lv M) (St N) (Rc N) (lv N) s.
Proof. reflexivity. Qed.

Theorem same_order : forall a b : Rc (stack N M),
  le (stack N M) a b <-> leC (Rc M) (le M) (Rc N) (le N) a b.
Proof. intros a b. unfold leC. simpl. tauto. Qed.

Theorem same_price : forall mv : Mv (stack N M),
  cost (stack N M) mv = costC (Mv M) (cost M) (Mv N) (cost N) (as_pair_move mv).
Proof. intros [m|n]; reflexivity. Qed.

Theorem same_runs : forall (l : list (Mv (stack N M))) (s : St (stack N M)),
  run (stack N M) l s = runC (St M) (Mv M) (Rc M) (step M) (lv M) (St N) (Mv N) (step N) (top M) (map as_pair_move l) s.
Proof. induction l as [|mv l IH]; intro s; [reflexivity|]. simpl. rewrite <- same_step. apply IH. Qed.

Theorem same_total : forall l : list (Mv (stack N M)),
  total (stack N M) l = totalC (Mv M) (cost M) (Mv N) (cost N) (map as_pair_move l).
Proof. induction l as [|mv l IH]; [reflexivity|]. simpl. rewrite <- IH. destruct mv; reflexivity. Qed.

(* the stack's own reading is the one thing Compose.v adds: both levels say yes *)
Theorem the_reading_of_a_stack : forall s : St (stack N M),
  top (stack N M) (lv (stack N M) s) = top N (lv N (fst s)) && top M (lv M (snd s)).
Proof. reflexivity. Qed.

(* two of LevelUp.v's results, carried over *)
Corollary the_point_stays_in_a_stack : Thiele M -> forall (mv : Mv (stack N M)) (s : St (stack N M)),
  top M (lv M (snd s)) = true -> top M (lv M (snd (step (stack N M) mv s))) = true.
Proof.
  intros (rM & tM & mM & pM & uM) mv s H. rewrite same_step.
  exact (the_point_stays (St M) (Mv M) (Rc M) (step M) (lv M) (le M) mM (St N) (Mv N) (step N) (top M) uM
           (as_pair_move mv) s H).
Qed.

Corollary two_tolls_in_a_stack : Thiele N -> Thiele M -> forall (l : list (Mv (stack N M))) (s : St (stack N M)),
  top M (lv M (snd s)) = false -> ~ le N (lv N (fst (run (stack N M) l s))) (lv N (fst s)) ->
  2 <= total (stack N M) l.
Proof.
  intros (rN & tN & mN & pN & uN) (rM & tM & mM & pM & uM) l s H1 H2.
  rewrite same_total. rewrite same_runs in H2.
  exact (two_tolls (St M) (Mv M) (Rc M) (step M) (lv M) (le M) (cost M) rM tM mM pM
           (St N) (Mv N) (Rc N) (step N) (lv N) (le N) (cost N) rN tN pN (top M) uM (map as_pair_move l) s H1 H2).
Qed.
End Bridge.

Print Assumptions same_step.
Print Assumptions same_runs.
Print Assumptions same_total.
Print Assumptions the_point_stays_in_a_stack.
Print Assumptions two_tolls_in_a_stack.
End ComposeBridge.

Module Handoff.
Section ObservedPair.
(* D is the nonempty, forward-closed family under study. A records the action
   and its visible result, including any visible price or elapsed time. *)
Context {D U A O : Type}.
Variable sample : D.
Variable step : D * U -> A -> D * U -> Prop.
Variable observe : D * U -> O.
Variable upper : U -> A -> U -> Prop.
Variable read_upper : U -> O.
Definition fibre (s t : D * U) := snd s = snd t.
Definition matches_buttons := forall d u a v,
  (exists e, step (d,u) a (e,v)) <-> upper u a v.
Definition matches_readings := forall d u, observe (d,u) = read_upper u.
Definition bisimulation (rel : D * U -> D * U -> Prop) :=
  forall s t, rel s t ->
    observe s = observe t /\
    (forall a s', step s a s' -> exists t', step t a t' /\ rel s' t') /\
    (forall a t', step t a t' -> exists s', step s a s' /\ rel s' t').

Theorem one_upstairs_point : matches_readings -> matches_buttons ->
  bisimulation fibre.
Proof.
  intros Hread Hstep [d u] [e v] Heq. unfold fibre in Heq; simpl in Heq; subst v.
  split; [now rewrite !Hread|]. split.
  - intros a [f w] H. destruct (proj2 (Hstep e u a w)) as [g Hmatch].
    + apply (proj1 (Hstep d u a w)). now exists f.
    + exists (g,w). split; [assumption|reflexivity].
  - intros a [f w] H. destruct (proj2 (Hstep d u a w)) as [g Hmatch].
    + apply (proj1 (Hstep e u a w)). now exists f.
    + exists (g,w). split; [assumption|reflexivity].
Qed.

Theorem every_upper_name_occurs : forall u : U, exists s : D * U, snd s = u.
Proof. intro u. now exists (sample,u). Qed.

(* Conversely a matching on the fibres forces equality of projected moves. *)
Theorem a_visible_landing_cannot_differ : bisimulation fibre ->
  forall d e u a v, (exists f, step (d,u) a (f,v)) -> exists g, step (e,u) a (g,v).
Proof.
  intros H d e u a v [f Hmove].
  destruct (H (d,u) (e,u) eq_refl) as [_ [forth _]].
  destruct (forth a (f,v) Hmove) as [[g w] [Hm Heq]].
  unfold fibre in Heq; simpl in Heq; subst w. now exists g.
Qed.
End ObservedPair.

Section Clean.
Context {D E : Type}.
Variable reset : D -> D * E.
Hypothesis lossless : forall x y, reset x = reset y -> x = y.
Variable blank : D.
Hypothesis cleaned : forall x, fst (reset x) = blank.
Theorem outside_recovers_card : forall x y,
  snd (reset x) = snd (reset y) -> x = y.
Proof.
  intros x y H. apply lossless. specialize (cleaned x) as Hx.
  specialize (cleaned y) as Hy. destruct (reset x), (reset y). simpl in *. congruence.
Qed.

Theorem clean_handoff_needs_every_finish : forall cards : list D, NoDup cards ->
  NoDup (map (fun d => snd (reset d)) cards) /\
  length (map (fun d => snd (reset d)) cards) = length cards.
Proof.
  intros cards H. split; [|apply map_length].
  induction H; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin as [y [Heq Hy]].
  apply outside_recovers_card in Heq. now subst.
Qed.
End Clean.
End Handoff.
