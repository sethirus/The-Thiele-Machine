(* Consequences of the two exact price counts, including intermediate targets. *)
From Coq Require Import List Arith Lia Sorting.Sorted.
Require Import ch22_toll.
Import ListNotations.

Example three_gaps : tower 3 0 = [4;6;7].
Proof. reflexivity. Qed.

(* The pin scan reads right to left. *)
Example lift_middle :
  pinned 3 [6;4;2] = [6;4;2] /\ free_reach 3 [6;4;2] = 6 /\
  wall 3 [6;4;2] = 7 /\ pinned 3 [6;2] = [6] /\
  free_reach 3 [6;2] = 9 /\ wall 3 [6;2] = 9.
Proof. repeat split; reflexivity. Qed.

Example marginal_seventh :
  psum (tprices 3 0) 6 = 9 /\ psum (tprices 3 0) 7 = 13.
Proof. split; reflexivity. Qed.

Lemma visit_end sp ms M c n : play sp [] ms M c -> In n c -> visits sp ms n.
Proof. intros P H. exists ms, [], M, c. rewrite app_nil_r. auto. Qed.

(* No repeated placement, final board full and no moves after first arrival. *)
Theorem at_pace sp ms M c n : play sp [] ms M c -> visits sp ms n ->
  length ms + sp = 2*n ->
  frs 0 ms = n /\ rps 0 ms = 0 /\ nplace ms = n /\ nremove ms + sp = n /\
  length c = sp /\ (forall a b m d, ms = a ++ b -> play sp [] a m d -> In n d -> b = []).
Proof.
  intros P V E.
  pose proof (visits_below_frontier _ _ _ _ _ P V).
  destruct (play_frontier_identity _ _ _ _ _ 0 P (good_empty sp) (fun x H => False_rect _ H))
    as [_ [H1 H2]].
  destruct (play_good _ _ _ _ _ P (good_empty sp)) as [_ [_ H3]].
  pose proof (length_moves ms). simpl length in H1.
  repeat split; try lia.
  intros a b m d -> Pa Hd. rewrite app_length in E.
  pose proof (time_lower_bound _ _ _ _ _ Pa (visit_end _ _ _ _ _ Pa Hd)).
  apply length_zero_iff_nil. lia.
Qed.

Lemma straight sp n : n <= sp -> exists ms c,
  play sp [] ms 0 c /\ length ms = n /\ length c = n /\
  bounded c n /\ (0 < n -> In n c).
Proof.
  induction n as [|n IH]; intro H.
  - exists [], []. split; [constructor|]. unfold bounded. simpl. intuition lia.
  - destruct (IH ltac:(lia)) as (ms & c & P & E & L & B & I).
    assert (A : ~In (S n) c) by (intro F; specialize (B _ F); lia).
    exists (ms ++ [Place (S n)]), (ins (S n) c).
    split.
    + eapply play_app with (M1:=0) (M2:=0); [exact P|].
      apply play_one, mstep_place_eq; auto; try lia.
      destruct n; [left; reflexivity|right; rewrite Nat.sub_1_r; apply I; lia].
    + rewrite app_length, length_ins by assumption. simpl.
      repeat split; try lia.
      * intros x Hx. apply in_ins in Hx. destruct Hx; [lia|specialize (B x H0); lia].
      * intro. apply in_ins. auto.
Qed.

Lemma cheap_prefix l i j : rising l -> i <= j -> j <= cheap l ->
  psum l j <= psum l i + 2*(j-i).
Proof.
  revert i j. induction l as [|x l IH]; intros i j R A B.
  - rewrite !psum_nil. lia.
  - destruct j as [|j]; [rewrite psum_zero; lia|].
    assert (X : x <= 2).
    { destruct (le_gt_dec x 2); auto.
      assert (H : Forall (le 3) (x::l)).
      { inversion R; subst. constructor; [lia|]. apply Forall_forall.
        intros y Hy. assert (x <= y) by (eapply Forall_forall; eauto). lia. }
      rewrite cheap_none in B by assumption. lia. }
    rewrite cheap_cons in B by assumption. rewrite psum_cons.
    specialize (IH (pred i) j (rising_tail _ _ R) ltac:(lia) ltac:(lia)).
    destruct i; [rewrite psum_zero in *|rewrite psum_cons]; simpl pred in IH;
      try rewrite psum_zero in IH; lia.
Qed.

Theorem pace_budget p M n : S p <= n ->
  ((exists ms m c, play (S p) [] ms m c /\ m <= M /\ In n c /\
     length ms + S p = 2*n) <-> n <= tri (S p) + p*M).
Proof.
  intro H. split.
  - intros (ms & m & c & P & A & I & E).
    pose proof (linear_time_ceiling _ _ _ _ _ P (visit_end _ _ _ _ _ P I) E).
    rewrite Nat.sub_1_r in H0. simpl pred in H0. nia.
  - intro B. pose proof (the_cheap_prices_are_the_wall_at_pace_two p M).
    pose proof (tri_double (S p)).
    assert (C : n <= cheap (tprices (S p) M)) by nia.
    pose proof (cheap_prefix _ (S p) n
      (proj1 (the_price_list_is_the_lists_sorted_together p M)) H C).
    destruct (straight (S p) (S p) (le_n _)) as (a & d & Q & L & _ & _ & I).
    destruct (proj1 (the_fewest_ticks_are_the_cheapest_prices p M (S p))
      a 0 d Q (Nat.le_0_l _) (I (Nat.lt_0_succ p))) as [_ D].
    assert (K : n <= length (tprices (S p) M)).
    { eapply Nat.le_trans; [exact C|]. generalize (tprices (S p) M).
      unfold cheap. intro l. induction l as [|x l IH]; simpl; [lia|].
      destruct (x <=? 2); simpl; lia. }
    destruct (proj2 (the_fewest_ticks_are_the_cheapest_prices p M n) ltac:(lia))
      as (ms & m & c & P & A & J & E).
    pose proof (time_lower_bound _ _ _ _ _ P (visit_end _ _ _ _ _ P J)).
    exists ms, m, c. repeat split; auto; lia.
Qed.
