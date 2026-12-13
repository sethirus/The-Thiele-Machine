(* Read the fastest clean and return clocks directly from the two sorted
   price lists. The upper bound uses an actual clean construction. *)
From Coq Require Import Arith List Lia Permutation Sorted.
Require Import ch22_toll ch22_settle.
Import ListNotations.

Lemma prefix_at_floor v L : rising L -> Forall (le v) L ->
  forall n, (n <= length L /\ psum L n <= v*n) <-> n <= length (below (S v) L).
Proof.
  induction L as [|x L IH]; intros sorted bound [|n]; try (rewrite psum_zero; simpl; lia).
  - unfold below; simpl. lia.
  - rewrite psum_cons. inversion bound as [|? ? low all]; subst.
    specialize (IH (rising_tail _ _ sorted) all n).
    unfold below in *. simpl filter. destruct (x <? S v) eqn:cmp.
    + apply Nat.ltb_lt in cmp. simpl length. nia.
    + apply Nat.ltb_ge in cmp.
      assert (E : filter (fun y => y <? S v) L = []).
      { destruct (filter (fun y => y <? S v) L) as [|y ys] eqn:F; [reflexivity|].
        assert (Y : In y (filter (fun y => y <? S v) L)) by (rewrite F; left; auto).
        apply filter_In in Y as [H Y]. apply Nat.ltb_lt in Y.
        pose proof (rising_head_in x L y sorted H). lia. }
      rewrite E. simpl length. split; [|lia].
      intros [H C]. pose proof (psum_at_least v L n all ltac:(lia)). nia.
Qed.

Lemma none_below_two L : Forall (le 2) L -> below 2 L = [].
Proof.
  intros H. induction H as [|x L H Hs IH]; [reflexivity|].
  unfold below in *. simpl filter. rewrite (proj2 (Nat.ltb_ge _ _) H). assumption.
Qed.

Lemma price_ones p : length (below 2 (prices (S p))) = 1.
Proof.
  destruct (prices_well p) as (r & E & H & _). rewrite E.
  change (length (1 :: below 2 r) = 1). now rewrite none_below_two.
Qed.

Lemma clean_ones p M : length (below 2 (kprices (S p) M)) = 1.
Proof.
  rewrite (Permutation_length (below_perm 2 _ _ (kprices_copies p M))),
    below_app, app_length, (proj1 (below_copies _ _ _)), price_ones.
  destruct (raised_shape p) as [_ [H _]].
  rewrite none_below_two; [simpl; lia|apply Forall_forall; exact H].
Qed.

Lemma reach_ones p : length (below 2 (hprices p)) = p.
Proof.
  rewrite (Permutation_length (below_perm 2 _ _ (hprices_stack p))).
  induction p; [reflexivity|]. rewrite stack_S, below_app, app_length, price_ones, IHp. lia.
Qed.

Lemma reach_floor n s : R0_ok n s -> n <= R0 n s /\ (R0 n s <= n -> n <= s).
Proof.
  intros [_ H]. unfold R0. assert (A : Forall (le 1) (hprices s)).
  { apply Forall_forall, hprices_pos. }
  split.
  - pose proof (psum_at_least 1 _ _ A H). lia.
  - intros E. rewrite <- (reach_ones s). apply (prefix_at_floor _ _ (hprices_rising _) A n). lia.
Qed.

Lemma clean_cheap p M :
  cheap (kprices (S p) M) = S p + M*p.
Proof.
  rewrite (cheap_perm _ _ (kprices_copies p M)), cheap_app, prices_cheap,
      concat_repeat_cheap, raised_cheap. reflexivity.
Qed.

Lemma clean_shape p M :
  exists r, kprices (S p) M = 1::r /\ Forall (le 2) r /\ rising r.
Proof.
  destruct (kprices_head p M) as [r E]. exists r. split; [assumption|].
  pose proof (kprices_rising (S p) M) as R. rewrite E in R. split.
  - pose proof (clean_ones p M) as H. rewrite E in H.
    change (S (length (below 2 r)) = 1) in H.
    apply Forall_forall. intros y Y. destruct (le_dec 2 y); [assumption|].
    assert (I : In y (below 2 r)).
    { apply filter_In. split; [assumption|apply Nat.ltb_lt; lia]. }
    destruct (below 2 r); simpl in *; [contradiction|lia].
  - eapply rising_tail; eassumption.
Qed.

Lemma clean_floor n p M : 1 <= n ->
 (Cl_ok n (S p) M -> 2*n <= Cl n (S p) M + 1) /\
 ((Cl_ok n (S p) M /\ Cl n (S p) M + 1 <= 2*n) <-> n <= S p + M*p).
Proof.
  intros N. destruct (clean_shape p M) as (r & E & lower & sorted).
  unfold Cl_ok, Cl. rewrite <- clean_cheap, E, (cheap_cons 1 r ltac:(lia)), psum_one by lia.
  simpl length. split.
  - intros H. pose proof (psum_at_least 2 r (n-1) lower ltac:(lia)). lia.
  - pose proof (prefix_at_floor 2 r sorted lower (n-1)) as P.
    change ((n-1 <= length r /\ psum r (n-1) <= 2*(n-1)) <-> n-1 <= cheap r) in P.
    lia.
Qed.

Lemma fastest n p M t : three_plays n (S p) M t ->
  2*n <= t /\ (t <= 2*n -> n <= S p + M*p).
Proof.
  intros [[OK E]|[[OK E]|(a & A & B & OK & tail & E)]].
  - destruct (reach_floor _ _ OK) as [lower small]. split; [lia|].
    intro T. specialize (small ltac:(lia)). lia.
  - destruct (clean_floor n p M (proj1 OK)) as [lower tight].
    specialize (lower OK). split; [lia|]. intros. apply tight. split; [assumption|lia].
  - destruct (clean_floor a p (M-1) (proj1 OK)) as [low tight]. specialize (low OK).
    destruct (reach_floor _ _ tail) as [lower small]. split; [lia|]. intros.
    assert (C : a <= S p + (M-1)*p) by (apply tight; split; [assumption|lia]).
    specialize (small ltac:(lia)). nia.
Qed.

Definition clean_by n s M t :=
  exists ms m, play s [] ms m [n] /\ m <= M /\ length ms <= t.
Definition moving_by n s M t := exists u, settle_in s M n u /\ u <= t.
Definition copying_by n s M t := exists u, settle_in_copy s M n u /\ u <= t.

Theorem clocks n p M : 1 <= n ->
  (forall t, clean_by n (S p) M t -> 2*n-1 <= t) /\
  (forall t, moving_by n (S p) M t -> 2*n <= t) /\
  (forall t, copying_by n (S p) M t -> 2*n+1 <= t).
Proof.
  intros N. split.
  - intros t (ms & m & P & E & L).
    destruct (proj1 (Cl_is_the_clean_time p M n) _ _ P E) as [A B].
    pose proof (proj1 (clean_floor n p M N) A). lia.
  - split; intros t (u & play & L).
    + destruct (settle_time_floor _ _ _ _ play) as (d & D & H).
      pose proof (proj1 (fastest _ _ _ _ D)). lia.
    + destruct (settle_time_floor_copy _ _ _ _ play) as (d & D & H).
      pose proof (proj1 (fastest _ _ _ _ D)). lia.
Qed.

Theorem common_threshold n p M : 1 <= n ->
  (clean_by n (S p) M (2*n-1) <-> n <= S p + M*p) /\
  (moving_by n (S p) M (2*n) <-> n <= S p + M*p) /\
  (copying_by n (S p) M (2*n+1) <-> n <= S p + M*p).
Proof.
  intros N. pose proof (proj2 (clean_floor n p M N)) as eq.
  destruct (Cl_is_the_clean_time p M n) as [lower upper].
  split.
  - split.
    + intros (ms & m & P & E & L). destruct (lower _ _ P E) as [OK T].
      apply eq. split; [exact OK|lia].
    + intros H. apply eq in H as [OK T].
      destruct (upper OK) as (ms & m & P & E & L). exists ms,m.
      split; [assumption|lia].
  - unfold moving_by, copying_by. rewrite settle_within, settle_within_copy.
    assert (F : (exists E, three_plays n (S p) M E /\ E <= 2*n) <-> n <= S p + M*p).
    { split.
      - intros (E & H & L). apply (proj2 (fastest _ _ _ _ H)); auto.
      - intros H. apply eq in H as [OK T]. exists (Cl n (S p) M + 1).
        split; [right; left; auto|assumption]. }
    auto.
Qed.

Definition needed n p := ((n - S p) + (p-1)) / p.
Theorem rounded n p M : 0 < p -> (n <= S p + M*p <-> needed n p <= M).
Proof.
  intro P. unfold needed. set (a:= (n-S p)+(p-1)).
  pose proof (Nat.div_mod a p ltac:(lia)).
  pose proof (Nat.mod_upper_bound a p ltac:(lia)). unfold a in *. nia.
Qed.

Print Assumptions clocks.
Print Assumptions common_threshold.
Print Assumptions rounded.

Lemma height s : length (hprices s) + 1 = 2^s.
Proof. rewrite (Permutation_length (hprices_stack s)), stack_length. reflexivity. Qed.

Theorem reachable_range n p M : 1 <= n ->
  ((exists t, three_plays n (S (S p)) M t) <->
    n <= 4*2^p - 1 + (M-1)*2^p).
Proof.
  intros N. assert (P : 0 < 2^p) by (pose proof (Nat.pow_nonzero 2 p ltac:(lia)); lia).
  pose proof (height (S (S p))) as V. pose proof (height (S p)) as U.
  rewrite !Nat.pow_succ_r' in V, U.
  rewrite Nat.pow_succ_r' in V.
  split.
  - intros [t [[[_ A] _]|[[[_ A] _]|(a & L & B & [_ A] & [_ C] & T)]]].
    + eapply Nat.le_trans; [|apply Nat.le_add_r]. lia.
    + rewrite a_clean_finish_has_its_own_wall, Nat.pow_succ_r' in A. destruct M; [simpl; lia|]. replace (S M-1) with M by lia. rewrite Nat.mul_succ_l in A. lia.
    + rewrite a_clean_finish_has_its_own_wall, Nat.pow_succ_r' in A.
      replace (S (S p)-1) with (S p) in C by lia. lia.
  - intro D. destruct (le_dec n (4*2^p-1)).
    + exists (2*R0 n (S (S p))). left. unfold R0_ok. lia.
    + set (a:= n-(2*2^p-1)).
      exists (Cl a (S (S p)) (M-1) + 2 * R0 (n-a) (S (S p)-1)+1).
      right; right. exists a. unfold R0_ok,Cl_ok.
      rewrite a_clean_finish_has_its_own_wall, Nat.pow_succ_r'.
      replace (S (S p)-1) with (S p) by lia. unfold a.
      assert (M >= 1) by (destruct M; simpl in *; lia). lia.
Qed.

Theorem all_deadlines n p M : 1 <= n ->
  ((exists t, moving_by n (S (S p)) M t) <-> n <= 4*2^p-1+(M-1)*2^p) /\
  ((exists t, copying_by n (S (S p)) M t) <-> n <= 4*2^p-1+(M-1)*2^p) /\
  ((exists t, clean_by n (S (S p)) M t) <-> n <= 2*2^p+M*2^p).
Proof.
  intros N. rewrite <- (reachable_range _ _ _ N). split.
  - unfold moving_by. split.
    + intros [t H]. apply settle_within in H. destruct H as (E & A & _). now exists E.
    + intros [t A]. exists t. apply settle_within. now exists t.
  - split.
    + unfold copying_by. split.
      * intros (t & u & A & _). destruct (settle_time_floor_copy _ _ _ _ A) as (E & H & _). now exists E.
      * intros [t A]. exists (t+1). apply settle_within_copy. now exists t.
    + rewrite <- Nat.pow_succ_r', <- a_clean_finish_has_its_own_wall.
      destruct (Cl_is_the_clean_time (S p) M n) as [lower upper]. split.
      * intros (t & ms & m & P & C & _). exact (proj2 (proj1 (lower ms m P C))).
      * intro L. destruct (upper (conj N L)) as (ms & m & P & C & T).
        exists (length ms),ms,m. auto.
Qed.

Definition ceilq x q := (x+(q-1))/q.
Lemma ceilq_spec x q m : 0 < q -> (ceilq x q <= m <-> x <= m*q).
Proof.
  intros Q. unfold ceilq. pose proof (Nat.div_mod (x+(q-1)) q ltac:(lia)).
  pose proof (Nat.mod_upper_bound (x+(q-1)) q ltac:(lia)). nia.
Qed.

Definition clean_marks n q := ceilq (n-2*q) q.
Definition reach_marks n q := ceilq (n-(4*q-1)) q.
Definition return_marks n q :=
  if n <=? 4*q-1 then 0 else S (reach_marks n q).
Theorem least_charges n q M : 0 < q ->
  (clean_marks n q <= M <-> n <= 2*q+M*q) /\
  (reach_marks n q <= M <-> n <= 4*q-1+M*q) /\
  (return_marks n q <= M <-> n <= 4*q-1+(M-1)*q).
Proof.
  intro Q. unfold return_marks, clean_marks, reach_marks.
  rewrite !(ceilq_spec _ _ _ Q). split; [lia|]. split; [lia|].
  destruct (n <=? 4*q-1) eqn:E.
  - apply Nat.leb_le in E. lia.
  - apply Nat.leb_gt in E. destruct M as [|m]; [simpl; lia|].
    rewrite <- Nat.succ_le_mono, ceilq_spec by assumption.
    replace (S m-1) with m by lia. lia.
Qed.

Theorem gap n q : 0 < q ->
  (n <= 2*q -> clean_marks n q = 0 /\ return_marks n q = 0) /\
  (2*q < n <= 4*q-1 -> 1 <= clean_marks n q <= 2 /\ return_marks n q = 0) /\
  (4*q-1 < n -> clean_marks n q - return_marks n q =
        if (n-4*q) mod q =? 0 then 0 else 1).
Proof.
  intros Q. pose proof (least_charges n q 0 Q).
  pose proof (least_charges n q 2 Q). split; [lia|]. split; [lia|].
  intros N. clear H H0. unfold return_marks.
  rewrite (proj2 (Nat.leb_gt _ _) N).
  set (x:=n-4*q). set (d:=x/q). set (r:=x mod q).
  assert (D : n = 4*q + d*q + r).
  { pose proof (Nat.div_mod x q ltac:(lia)) as A.
    unfold d,r. rewrite Nat.mul_comm. unfold x in *. lia. }
  assert (R : r < q) by (unfold r; apply Nat.mod_upper_bound; lia).
  pose proof (proj1 (proj2 (least_charges n q d Q))) as L.
  destruct (least_charges n q (S d) Q) as [A [B _]].
  pose proof (proj1 (least_charges n q (S (S d)) Q)) as C.
  pose proof (proj1 (least_charges n q (S (S (S d))) Q)) as F.
  rewrite !Nat.mul_succ_l in A,B,C,F.
  destruct (r =? 0) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; lia.
Qed.
Print Assumptions all_deadlines.
Print Assumptions least_charges.
Print Assumptions gap.
