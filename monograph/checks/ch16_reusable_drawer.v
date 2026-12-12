(* SCOPE NOTE: standalone proof scope. For Claim 63f the board supplies the
   incoming arrows and a positive cap on arrivals per drawer setting. The
   room bounds follow by counting those arrivals at each tick. *)
(* The minimum persistent room at a visible stop with a supplied tick. *)
From Coq Require Import List Arith Lia.
Import ListNotations.

Module ReusableDrawer.
Definition rounded_room arrivals k := (arrivals + (k - 1)) / k.

Theorem rounded_room_spec a k w : 0 < k ->
  (rounded_room a k <= w <-> a <= k * w).
Proof.
  intros H. unfold rounded_room.
  pose proof (Nat.div_mod (a+(k-1)) k ltac:(lia)).
  pose proof (Nat.mod_upper_bound (a+(k-1)) k ltac:(lia)). split; nia.
Qed.

(* Consecutive arrival ranks in one bucket have distinct offsets below k.
   This realizes the minimum, including a partially filled last bucket. *)
Theorem numbered_arrival_fits a k i : 0 < k -> i < a ->
  i / k < rounded_room a k /\ i mod k < k /\
  k * (i / k) + i mod k = i.
Proof.
  intros Hk Hi.
  pose proof (proj1 (rounded_room_spec a k _ Hk) (Nat.le_refl _)) as fit.
  pose proof (Nat.div_mod i k ltac:(lia)).
  pose proof (Nat.mod_upper_bound i k ltac:(lia)).
  repeat split; nia.
Qed.

Lemma one_extra_arrow k x : 0 < k -> 0 < x ->
  x < rounded_room ((k+1)*x) k.
Proof.
  intros K X. destruct (Nat.lt_ge_cases x (rounded_room ((k+1)*x) k)); auto.
  assert (B : rounded_room ((k+1)*x) k <= x) by lia.
  apply (proj1 (rounded_room_spec _ _ _ K)) in B. nia.
Qed.

Fixpoint shut (k n : nat) := match n with
  | 0 => 0 | S t => rounded_room (2 * shut k t + 1) k end.

Theorem latch_lossless n : S (shut 1 n) = 2 ^ n.
Proof. induction n; [reflexivity|].
  change (S (rounded_room (2*shut 1 n+1) 1) = 2^(S n)).
  unfold rounded_room. rewrite Nat.div_1_r, Nat.pow_succ_r'. simpl Nat.sub. lia.
Qed.

Theorem latch_pairs n : shut 2 n = n.
Proof. induction n; [reflexivity|].
  change (rounded_room (2*shut 2 n+1) 2 = S n). rewrite IHn.
  pose proof (proj1 (rounded_room_spec (2*n+1) 2 _ ltac:(lia)) (Nat.le_refl _)).
  pose proof (proj2 (rounded_room_spec (2*n+1) 2 (S n) ltac:(lia)) ltac:(lia)). lia.
Qed.

Theorem latch_triples k n : 3 <= k -> shut k (S n) = 1.
Proof.
  intros K. induction n as [|n IH].
  - change (rounded_room 1 k = 1).
    pose proof (proj1 (rounded_room_spec 1 k _ ltac:(lia)) (Nat.le_refl _)).
    pose proof (proj2 (rounded_room_spec 1 k 1 ltac:(lia)) ltac:(lia)). nia.
  - change (rounded_room (2*shut k (S n)+1) k = 1).
    rewrite IH. change (rounded_room 3 k = 1).
    pose proof (proj1 (rounded_room_spec 3 k _ ltac:(lia)) (Nat.le_refl _)).
    pose proof (proj2 (rounded_room_spec 3 k 1 ltac:(lia)) ltac:(lia)). nia.
Qed.
Section Board.
Context {Stop : Type}.
Variable into : Stop -> list Stop. (* A repeated predecessor is a separate arrow. *)
Variable k : nat.
Hypothesis positive : 0 < k.
Definition counts := Stop -> nat.
Fixpoint arrivals (r : counts) (preds : list Stop) : nat :=
  match preds with [] => 0 | x :: xs => r x + arrivals r xs end.
Definition step (r : counts) v := rounded_room (arrivals r (into v)) k.

Lemma arrivals_monotone a b : (forall v, a v <= b v) ->
  forall p, arrivals a p <= arrivals b p.
Proof. intros H p. induction p as [|v p IH]; simpl; [lia|specialize (H v); lia]. Qed.

Lemma step_fits r v : arrivals r (into v) <= k * step r v.
Proof. apply (proj1 (rounded_room_spec _ _ _ positive)). reflexivity. Qed.

Fixpoint run (r : counts) n : counts :=
  match n with 0 => r | S t => step (run r t) end.

Theorem least_room_at_each_tick r (actual : nat -> counts) :
  (forall v, r v <= actual 0 v) ->
  (forall t v, arrivals (actual t) (into v) <= k * actual (S t) v) ->
  forall t v, run r t v <= actual t v.
Proof.
  intros Hstart Hcap t. induction t as [|t IH]; [exact Hstart|].
  intro v. apply (proj2 (rounded_room_spec _ _ _ positive)).
  eapply Nat.le_trans; [apply arrivals_monotone; exact IH|apply Hcap].
Qed.

Theorem covers_every_tick r cover :
  (forall v, r v <= cover v) ->
  (forall v, arrivals cover (into v) <= k * cover v) ->
  forall t v, run r t v <= cover v.
Proof. intros H C. apply (least_room_at_each_tick r (fun _ => cover)); auto. Qed.

Fixpoint total (f : nat -> nat) n :=
  match n with 0 => 0 | S t => total f t + f t end.

Lemma arrivals_add a b p :
  arrivals (fun v => a v + b v) p = arrivals a p + arrivals b p.
Proof. induction p; simpl; lia. Qed.

Lemma total_arrivals (r : nat -> counts) n p :
  arrivals (fun v => total (fun t => r t v) n) p =
  total (fun t => arrivals (r t) p) n.
Proof.
  induction n as [|n IH]; simpl.
  - induction p; simpl; auto.
  - rewrite arrivals_add, IH. reflexivity.
Qed.

Lemma shift_total f n :
  total (fun t => f (S t)) n + f 0 = total f n + f n.
Proof. induction n; simpl; lia. Qed.

Theorem cycle_totals_cover (r : nat -> counts) n :
  (forall t v, arrivals (r t) (into v) <= k * r (S t) v) ->
  (forall v, r n v = r 0 v) ->
  forall v, arrivals (fun u => total (fun t => r t u) n) (into v)
            <= k * total (fun t => r t v) n.
Proof.
  intros Hcap Hreturns v. rewrite total_arrivals.
  assert (H : forall m, total (fun t => arrivals (r t) (into v)) m
                        <= k * total (fun t => r (S t) v) m).
  { intro m. induction m as [|m IH]; simpl; [lia|].
    specialize (Hcap m v). rewrite Nat.mul_add_distr_l. lia. }
  specialize (H n). pose proof (shift_total (fun t => r t v) n) as T.
  specialize (Hreturns v).
  assert (total (fun t => r (S t) v) n = total (fun t => r t v) n) by lia.
  now rewrite H0 in H.
Qed.
(* Constructive pigeonhole on finite snapshots. The bound is on drawer
   settings in addition to the visible stop and the supplied clock. *)
Fixpoint snapshots (width places : nat) : list (list nat) :=
  match places with
  | 0 => [[]]
  | S n => flat_map (fun x => map (cons x) (snapshots width n)) (seq 0 (S width))
  end.

Lemma listed_snapshot (w : nat) f : (forall v : Stop, f v <= w) ->
  forall places, In (map f places) (snapshots w (length places)).
Proof.
  intros H places. induction places as [|v rest IH]; simpl; [auto|].
  change (In (f v :: map f rest)
    (flat_map (fun x => map (cons x) (snapshots w (length rest))) (seq 0 (S w)))).
  apply in_flat_map. exists (f v). split; [apply in_seq; specialize (H v); lia|].
  now apply in_map.
Qed.

Lemma scan_snapshots (f : nat -> list nat) n : forall a,
  NoDup (map f (seq a n)) \/ exists i j, i < j /\ f i = f j.
Proof.
  induction n as [|n IH]; intro a; simpl; [left; constructor|].
  destruct (in_dec (list_eq_dec Nat.eq_dec) (f a) (map f (seq (S a) n))) as [E|E].
  - apply in_map_iff in E as [j [J H]]. apply in_seq in H. right.
    exists a, j. split; [lia|symmetry; exact J].
  - destruct (IH (S a)) as [N|D]; [left; constructor; assumption|now right].
Qed.

Lemma same_snapshot (f g : counts) places :
  map f places = map g places -> forall v, In v places -> f v = g v.
Proof.
  induction places as [|x xs IH]; simpl; intros E v V; [contradiction|].
  inversion E. destruct V as [<-|V]; [congruence|eapply IH; eauto].
Qed.

Lemma summand_below_total f : forall n t, t < n -> f t <= total f n.
Proof.
  induction n; intros t H; [lia|]. simpl. destruct (Nat.eq_dec t n) as [->|D];
    [lia|specialize (IHn t ltac:(lia)); lia].
Qed.

Lemma listed_below_sum f v : forall places, In v places -> f v <= arrivals f places.
Proof.
  induction places as [|x xs IH]; simpl; [tauto|].
  intros [<-|H]; [lia|specialize (IH H); lia].
Qed.

Theorem bounded_exactly_when_eventually_covered r (places : list Stop)
    (all_listed : forall v, In v places) :
  (exists w, forall t v, run r t v <= w) <->
  (exists a (cover : counts), (forall v, run r a v <= cover v) /\
    (forall v, arrivals cover (into v) <= k * cover v)).
Proof.
  split.
  - intros [w H]. set (f := fun t => map (run r t) places).
    set (options := snapshots w (length places)).
    destruct (scan_snapshots f (S (length options)) 0) as [N|[i [j [IJ E]]]].
    + exfalso. assert (L : incl (map f (seq 0 (S (length options)))) options).
      { intros x IN. apply in_map_iff in IN as [t [<- _]]. apply listed_snapshot, H. }
      pose proof (NoDup_incl_length N L). rewrite map_length, seq_length in H0. lia.
    + set (states := fun t => run r (i+t)).
      exists i, (fun v => total (fun t => states t v) (j-i)). split.
      * intro v. pose proof (summand_below_total (fun t => states t v)
                             (j-i) 0 ltac:(lia)) as M.
        unfold states in *. now rewrite Nat.add_0_r in M.
      * apply cycle_totals_cover.
        -- intros t v. unfold states. rewrite Nat.add_succ_r. apply step_fits.
        -- intro v. unfold states. replace (i+(j-i)) with j by lia.
           rewrite Nat.add_0_r. symmetry. eapply same_snapshot; [exact E|apply all_listed].
  - intros [a [c [H C]]].
    exists (arrivals c places + total (fun t => arrivals (run r t) places) a).
    intros t v. destruct (Nat.lt_ge_cases t a) as [early|late].
    + pose proof (summand_below_total _ _ _ early :
          arrivals (run r t) places <= total (fun i => arrivals (run r i) places) a).
      pose proof (listed_below_sum (run r t) v places (all_listed v)). lia.
    + assert (L : forall d u, run r (a+d) u <= c u).
      { induction d as [|d IH]; intro u; [now rewrite Nat.add_0_r|].
        rewrite Nat.add_succ_r. apply (proj2 (rounded_room_spec _ _ _ positive)).
        eapply Nat.le_trans; [apply arrivals_monotone; exact IH|apply C]. }
      replace t with (a+(t-a)) by lia. specialize (L (t-a) v).
      pose proof (listed_below_sum c v places (all_listed v)). lia.
Qed.

Lemma suffix_cover r a c :
  (forall v, run r a v <= c v) ->
  (forall v, arrivals c (into v) <= k * c v) ->
  forall d v, run r (a+d) v <= c v.
Proof.
  intros H C d. induction d as [|d IH]; intro v; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r. apply (proj2 (rounded_room_spec _ _ _ positive)).
  eapply Nat.le_trans; [apply arrivals_monotone; exact IH|apply C].
Qed.

Lemma arrivals_scale c m p :
  arrivals (fun v => m * c v) p = m * arrivals c p.
Proof. induction p; simpl; [lia|rewrite IHp; nia]. Qed.

Lemma arrivals_zero c p : (forall v, In v p -> c v = 0) -> arrivals c p = 0.
Proof. induction p as [|v p IH]; simpl; intros H; auto.
  rewrite H by auto. apply IH; auto. Qed.

(* The ringed stops are specified by their three elementary graph properties.
   The argument in print identifies them as the descendants of reachable cycles. *)
Theorem persistent_weights_test r (places : list Stop) (all_listed : forall v, In v places)
    (live : Stop -> bool)
    (after_transient : exists n, forall v, live v = false -> run r n v = 0)
    (can_arrive_late : forall v, live v = true ->
       forall a, exists t, a <= t /\ 0 < run r t v)
    (closed_live : forall v u, In u (into v) -> live u = true -> live v = true) :
    (exists w, forall t v, run r t v <= w) <->
    (exists weights : counts, (forall v, live v = true <-> 0 < weights v) /\
       (forall v, arrivals weights (into v) <= k * weights v)).
Proof.
  rewrite (bounded_exactly_when_eventually_covered r places all_listed). split.
  - intros [a [c [H C]]]. set (weights := fun v => if live v then c v else 0).
    exists weights. split.
    + intro v. unfold weights. destruct (live v) eqn:E; [|split; [discriminate|lia]].
      split; [|auto]. intros _. destruct (can_arrive_late v E a) as [t [T P]].
      pose proof (suffix_cover r a c H C (t-a) v) as B.
      replace (a+(t-a)) with t in B by lia. lia.
    + intro v. unfold weights at 2. destruct (live v) eqn:E.
      * eapply Nat.le_trans; [apply arrivals_monotone|apply C].
        intro u. unfold weights. destruct (live u); lia.
      * rewrite arrivals_zero; [lia|]. intros u U. unfold weights.
        destruct (live u) eqn:L; auto. pose proof (closed_live v u U L). congruence.
  - intros [w [L C]]. destruct after_transient as [n H].
    set (m := arrivals (run r n) places).
    exists n, (fun v => m * w v). split.
    + intro v. destruct (live v) eqn:E.
      * pose proof (proj1 (L v) E). pose proof (listed_below_sum (run r n) v places
          (all_listed v)). unfold m; nia.
      * rewrite H by assumption. lia.
    + intro v. rewrite arrivals_scale. specialize (C v). nia.
Qed.

End Board.
End ReusableDrawer.
Print Assumptions ReusableDrawer.least_room_at_each_tick.
Print Assumptions ReusableDrawer.covers_every_tick.
Print Assumptions ReusableDrawer.cycle_totals_cover.
Print Assumptions ReusableDrawer.numbered_arrival_fits.
Print Assumptions ReusableDrawer.bounded_exactly_when_eventually_covered.
Print Assumptions ReusableDrawer.persistent_weights_test.
Print Assumptions ReusableDrawer.one_extra_arrow.
Print Assumptions ReusableDrawer.latch_lossless.
Print Assumptions ReusableDrawer.latch_pairs.
Print Assumptions ReusableDrawer.latch_triples.
