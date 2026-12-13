(* The input occupies one slot at square A. Below A no instruction is
   admitted. At A only a paid removal is permitted. *)
From Coq Require Import Arith List Lia Permutation.
Require Import ch22_toll ch22_settle.
Import ListNotations.
Definition lawful A (u : move) := A < sq u \/ u = Merge A.
Lemma above A b s c xs m z : play s c xs m z -> good s c -> A <= b ->
  Forall (lawful A) (map (upm1 b) xs).
Proof.
  intros H. induction H as [c|c u c1 w xs m z e p IH]; intros G L; simpl; constructor.
  - left. assert (P : 1 <= sq u).
    { destruct G as [_ [P _]]. destruct e; cbn; auto; eapply P; eauto. }
    destruct u; cbn in *; lia.
  - eapply IH; [eapply mstep_good; eauto|lia].
Qed.

Lemma walk_posts p A m : 2 <= A ->
  exists xs, play (S (S p)) [A] xs m [A+m*2^p] /\ Forall (lawful A) xs.
Proof.
  intros H. induction m as [|m [xs [P F]]].
  - exists []. rewrite Nat.mul_0_l, Nat.add_0_r. split; constructor.
  - set (b:= A+m*2^p) in *. assert (G : 2 <= b) by (unfold b; lia).
    assert (OK : Cl_ok (2^p) (S p) 0).
    { unfold Cl_ok. change (1 <= 2^p <= length (prices (S p))).
      rewrite prices_length. split; [apply pow2_pos|lia]. }
    destruct (proj2 (Cl_is_the_clean_time p 0 (2^p)) OK) as (ys & w & Q & C & _).
    assert (w=0) by lia. subst w.
    pose proof (play_above _ _ _ _ _ b Q (good_empty _) ltac:(lia)) as J.
    change (play (S (S p)) [b] (map (upm1 b) ys) 0 [b;2^p+b]) in J.
    replace (A+S m*2^p) with (2^p+b) by (unfold b; rewrite Nat.mul_succ_l; lia).
    exists (xs ++ map (upm1 b) ys ++ [Merge b]). split.
    + rewrite <- (Nat.add_1_r m). eapply play_app; [exact P|].
      eapply play_app_zero; [exact J|].
      eapply play_cons with (w:=1) (M:=0); [|constructor].
      apply mstep_merge_eq; [now left|lia|simpl; intros [E|[E|[]]]; lia|].
      symmetry. apply del_head. pose proof (pow2_pos p). lia.
    + apply Forall_app. split; [assumption|]. apply Forall_app. split.
      * eapply above; [exact Q|apply good_empty|unfold b; lia].
      * constructor; [|constructor]. unfold lawful; cbn. destruct (Nat.eq_dec A b).
        -- right. now rewrite e.
        -- left. unfold b in *. lia.
Qed.




Definition inside p A n B :=
  exists xs m ys k c,
    play (S (S p)) [A] xs m c /\ Forall (lawful A) xs /\ In (A+n) c /\
    play (S (S p)) c ys k [] /\ Forall (lawful A) ys /\ 1+m+k <= B.

Lemma finish p A n m : 2 <= A -> m*2^p < n -> n <= m*2^p+2^(S p)-1 ->
  inside p A n (m+2).
Proof.
  intros H L U. destruct (walk_posts p A m H) as (xs & P & F).
  set (b:=A+m*2^p) in *. assert (G : 2 <= b) by (unfold b; lia).
  set (d:= n-m*2^p).
  assert (D : R0_ok d (S p)).
  { unfold R0_ok. rewrite (Permutation_length (hprices_stack _)).
    pose proof (stack_length (S p)). unfold d. lia. }
  destruct (proj2 (R0_is_the_free_reach_time p d) D) as (ys & c & Q & I & _).
  pose proof (play_above _ _ _ _ _ b Q (good_empty _) ltac:(lia)) as Z.
  pose proof (play_undo _ _ _ _ Q (good_empty _)) as R.
  pose proof (play_good _ _ _ _ _ Q (good_empty _)) as V.
  pose proof (play_above _ _ _ _ _ b R V ltac:(lia)) as W.
  exists (xs ++ map (upm1 b) ys),(m+0),(map (upm1 b) (undo ys) ++ [Merge b]),1,(b :: upb b c).
  split; [eapply play_app; [exact P|exact Z]|]. split.
  - apply Forall_app. split; [assumption|]. eapply above; [exact Q|apply good_empty|unfold b; lia].
  - split; [right; apply in_upb; exists d; split; [assumption|unfold b,d; lia]|].
    split.
    + eapply play_app_zero; [exact W|].
      eapply play_cons with (w:=1) (M:=0); [|constructor].
      apply mstep_merge_eq; [now left|lia|simpl; intros [E|[]]; lia|].
      symmetry. apply del_single.
    + split; [|lia]. apply Forall_app. split.
      * eapply above; [exact R|exact V|unfold b; lia].
      * constructor; [|constructor]. unfold lawful; cbn. destruct (Nat.eq_dec A b).
        -- right. now rewrite e.
        -- left. unfold b in *. lia.
Qed.


Definition post_count p n := (n-(2^(S p)-1)+(2^p-1))/2^p.
Lemma how_many p n : 1 <= n ->
  post_count p n * 2^p < n /\ n <= post_count p n * 2^p + 2^(S p) - 1 /\
  forall m, n <= 2^(S p)-1 + m * 2^p -> post_count p n <= m.
Proof.
  intro N. unfold post_count. rewrite Nat.pow_succ_r'.
  pose proof (pow2_pos p). set (q := 2^p) in *.
  set (r := n-(2*q-1)+(q-1)).
  pose proof (Nat.div_mod r q ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound r q ltac:(lia)) as U.
  rewrite (Nat.mul_comm q (r/q)) in D. assert (r < q -> r/q = 0) by apply Nat.div_small.
  destruct (lt_dec r q) as [lt|ge].
  { rewrite H0 by assumption. unfold r in *. rewrite Nat.mul_0_l. split; [lia|]. split; [lia|intros;lia]. }
  unfold r in *. split; [lia|].
  split; [lia|]. intros m L. destruct (le_dec (r/q) m); [assumption|].
  assert (Z : S m * q <= r/q * q) by (apply Nat.mul_le_mono_r; lia).
  rewrite Nat.mul_succ_l in Z. unfold r in *. lia.
Qed.

Theorem exact_input p A n B : 2^(S (S p)) <= A -> 1 <= n ->
  (inside p A n B <-> post_count p n + 2 <= B).
Proof.
  intros big N. destruct (how_many p n N) as [L [U least]].
  split.
  - intros (xs & m & ys & k & c & P & F & I & Q & G & enough).
    pose proof (settle_glue_from _ _ _ _ _ _ _ _ P I Q) as run.
    destruct (input_ceiling (S (S p)) A _ n ltac:(lia) big run) as [B0 C].
    unfold input_wall in C.
    replace (S (S p) - 1) with (S p) in C by lia.
    replace (S (S p) - 2) with p in C by lia.
    specialize (least _ C). lia.
  - intro B0. assert (A2 : 2 <= A).
    { pose proof (pow2_pos p). rewrite !Nat.pow_succ_r' in big. lia. }
    destruct (finish p A n _ A2 L U) as (xs & m & ys & k & c & P & F & I & Q & G & enough).
    exists xs,m,ys,k,c. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|lia].
Qed.
Print Assumptions walk_posts.
Print Assumptions finish.
Print Assumptions exact_input.

Definition four_squares := [Pebble (Place 9); Pebble (Place 10); Pebble (Unplace 9);
  Pebble (Merge 8); Pebble (Place 11); Pebble (Place 12); Commit;
  Pebble (Unplace 11); Pebble (Merge 10)].

Theorem input_example :
  mvplay 3 12 [8] false four_squares [] true /\
  xmarks four_squares = 2 /\
  Forall (lawful 8) (pebbles four_squares) /\
  (forall b, inside 1 8 4 b <-> 3 <= b) /\
  (forall b, settles 2 b 4 -> 4 <= 1+b).
Proof.
  split.
  - unfold four_squares.
    repeat first [apply mvplay_nil
      |eapply mvplay_pebble; [econstructor; cbn; intuition lia|cbn]
      |apply mvplay_commit; [cbn; intuition lia|cbn]].
  - split; [reflexivity|]. split.
    + cbn. repeat constructor; unfold lawful; cbn; intuition lia.
    + split.
      * intro b. apply exact_input; cbn; lia.
      * intros b H. pose proof (settle_ceiling 2 b 4 ltac:(lia) H).
        destruct b as [|[|[|b]]]; cbn in *; lia.
Qed.
Print Assumptions input_example.
