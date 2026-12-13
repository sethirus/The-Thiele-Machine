(* SCOPE NOTE: standalone proof scope. The strip game with a kept record is defined here on the standard library and the Chapter 22 board moves imported from ch22_toll. *)
(* Chapter twenty-two: settling an answer on the strip, and what forgetting
   costs after it.

   The board moves are those of ch22_toll: square 0 is the glued input, a
   placement needs the square to its left, a lift with the left square held
   is free, and a lift with it empty is a merge (one mark).  Beside the board
   sits a record, open (false) or kept (true).  One more instruction, Commit,
   copies the value on square N into the record and leaves the board alone.
   The record never goes back from kept to open, and Commit can raise it, so
   the toll floor prices Commit at one; it is also a merge, since it sends
   (c, open) and (c, kept) to the same state (commit_merges).  The bill of a
   play counts its marks and its commits.

   The task: start with an empty board and an open record, finish with an
   empty board and a kept record, so the answer is settled and every scratch
   penny is back in hand.

     settle_split            any such play contains a commit at a board
                             holding N, and its bill is at least one plus the
                             marks of a strip play out to that board plus the
                             marks of a strip play back to the empty board.
     settle_glue             conversely, such a pair of strip plays with M1
                             and M2 marks gives a play with bill 1 + M1 + M2.
                             Together: the least bill is exactly the toll
                             (one) plus the least marks of an out-and-back
                             strip play through a board holding N.
     return_needs_a_mark     if the way back uses no mark, N is reached with
                             no mark at all.
     settle_ceiling          with sp >= 2 pennies and bill B, no play settles
                             a square beyond 2^sp - 1 + (B - 2) 2^(sp - 2),
                             and none beyond 2^sp - 1 when B <= 2.
     settle_attained         bill 1 settles 2^sp - 1, and bill 2 + M settles
                             2^sp - 1 + M 2^(sp - 2).
     settle_law              the farthest square settled with bill B is
                             2^sp - 1 for B = 1 and B = 2, and
                             2^sp - 1 + (B - 2) 2^(sp - 2) for B >= 2;
                             bill 0 settles nothing.
     input_ceiling           the input in the room: put it on a lone penny
     input_attained          at square A, the strip above it.  Bill B
     input_law               settles exactly the squares up to
                             2^(sp-1) - 1 + (B - 2) 2^(sp-2) above A, and
                             bill 1 settles nothing; so the least marks,
                             the input's wipe included, are
                             1 + ceil((n - 2^(sp-1) + 1)^+ / 2^(sp-2)).

   So the toll and the forgetting add exactly, but the forgetting term is
   not the book's clean cost: past the free wall it is the reach price plus
   one mark for the way back, and the first mark buys nothing.

   Parts 8 to 12 add time (claim E of the note).  Write R0(m, p) for the
   book's least ticks to reach square m with p pennies and no mark (its
   price law T14, the_fewest_ticks_are_the_cheapest_prices) and
   Cl(a, s, M) for its least ticks to finish clean on square a with s
   pennies and at most M marks (T18, a_clean_finish_pays_its_own_prices).
   three_plays n s M T says that T is one of

       2 R0(n, s),    Cl(n, s, M) + 1,
       Cl(a, s, M - 1) + 2 R0(n - a, s - 1) + 1  for some 1 <= a < n, M >= 1,

   each taken only where its price lists reach.  A run's ticks are its
   length, the commit counted; its marks are its merges.

     R0_is_the_free_reach_time   the book's two laws under these names.
     Cl_is_the_clean_time
     round_trip_floor        the cut: a strip play from the empty board
                             back to it that places n, with at most M
                             marks, takes at least the time of one of the
                             three plays.  Every sp, M and n.
     round_trip_plays        each of the three plays is such a round trip
                             on the squares 1, ..., n.
     settle_time_floor       no move-form settle run with at most M marks
                             is faster than the best of the three plays,
     settle_time_floor_copy  and no copy-form run is faster than one tick
                             more.  The runs may use squares above n.
     settle_time_plays       each of the three plays is a settle run on
     settle_time_plays_copy  the squares 1, ..., n (one tick more for copy).
     settle_within           n is settled with at most M marks within T
     settle_within_copy      ticks exactly when one of the three plays
                             takes at most T (T + 1 for copy).
     settle_time_law         the least settle time with at most M marks is
     settle_time_law_copy    the least time of the three plays; the copy
                             form takes exactly one tick more.
     no_mark_settle_time     with no mark it is 2 R0(n, s), Bennett's loop.

   The two inequalities the note proves on price tags (P1, P2) are proved
   here on the book's recipes (anchor_paid, anchor_free), with no price
   list; the price lists enter only through the book's theorems. *)

Require Import ch22_toll.
From Coq Require Import List Arith Lia.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Part 1. The strip with a kept record.                               *)
(* ------------------------------------------------------------------ *)

Inductive xmove : Type :=
| Pebble (m : move)
| Commit.

(* xplay sp N c r ms B c2 r2: from board c and record r the moves ms lead
   to board c2 and record r2 with bill B (marks plus commits). *)
Inductive xplay (sp N : nat) : list nat -> bool -> list xmove -> nat -> list nat -> bool -> Prop :=
| xplay_nil : forall c r, xplay sp N c r [] 0 c r
| xplay_pebble : forall c r m c1 w ms B c2 r2,
    mstep sp c m c1 w -> xplay sp N c1 r ms B c2 r2 ->
    xplay sp N c r (Pebble m :: ms) (w + B) c2 r2
| xplay_commit : forall c r ms B c2 r2,
    In N c -> xplay sp N c true ms B c2 r2 ->
    xplay sp N c r (Commit :: ms) (1 + B) c2 r2.

Definition settles (sp B N : nat) : Prop :=
  exists ms, xplay sp N [] false ms B [] true.

(* The commit instruction as a map on (board, record): it merges. *)
Definition commit_map (N : nat) (s : list nat * bool) : list nat * bool :=
  if existsb (Nat.eqb N) (fst s) then (fst s, true) else s.

Lemma commit_merges : forall N c, In N c ->
  (c, false) <> (c, true) /\ commit_map N (c, false) = commit_map N (c, true).
Proof.
  intros N c Hin. split; [discriminate|].
  unfold commit_map; simpl.
  assert (H : existsb (Nat.eqb N) c = true).
  { apply existsb_exists. exists N. split; [assumption|apply Nat.eqb_refl]. }
  rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2. Splitting and gluing.                                       *)
(* ------------------------------------------------------------------ *)

(* Dropping the commits leaves a strip play whose marks fit in the bill. *)
Lemma xplay_drop : forall sp N c r ms B c2 r2, xplay sp N c r ms B c2 r2 ->
  exists ms' M, play sp c ms' M c2 /\ M <= B.
Proof.
  intros sp N c r ms B c2 r2 H; induction H as [c r|c r m c1 w ms B c2 r2 Hm _ [ms' [M [P HM]]]|c r ms B c2 r2 _ _ [ms' [M [P HM]]]].
  - exists [], 0; split; [constructor|lia].
  - exists (m :: ms'), (w + M); split; [econstructor; eassumption|lia].
  - exists ms', M; split; [assumption|lia].
Qed.

(* A play that starts open and ends kept has a first commit. *)
Lemma xplay_first_commit : forall sp N c r ms B c2 r2, xplay sp N c r ms B c2 r2 ->
  r = false -> r2 = true ->
  exists ms1 M1 c1 ms2 B2, play sp c ms1 M1 c1 /\ In N c1 /\
    xplay sp N c1 true ms2 B2 c2 true /\ B = M1 + (1 + B2).
Proof.
  intros sp N c r ms B c2 r2 H; induction H as [c r|c r m c1 w ms B c2 r2 Hm Hp IH|c r ms B c2 r2 Hin Hp _];
    intros Er Er2; subst.
  - discriminate.
  - destruct (IH eq_refl eq_refl) as (ms1 & M1 & c1' & ms2 & B2 & P1 & Hin & P2 & E).
    exists (m :: ms1), (w + M1), c1', ms2, B2. repeat split; auto.
    + econstructor; eassumption.
    + lia.
  - exists [], 0, c, ms, B. repeat split; auto; constructor.
Qed.

Theorem settle_split : forall sp N ms B, xplay sp N [] false ms B [] true ->
  exists ms1 M1 c ms2 M2, play sp [] ms1 M1 c /\ In N c /\ play sp c ms2 M2 [] /\
    1 + M1 + M2 <= B.
Proof.
  intros sp N ms B H.
  destruct (xplay_first_commit _ _ _ _ _ _ _ _ H eq_refl eq_refl)
    as (ms1 & M1 & c & ms2 & B2 & P1 & Hin & P2 & E).
  destruct (xplay_drop _ _ _ _ _ _ _ _ P2) as (ms2' & M2 & P2' & HM).
  exists ms1, M1, c, ms2', M2. repeat split; auto. lia.
Qed.

Lemma play_xplay : forall sp N c ms M c1, play sp c ms M c1 ->
  forall r ms' B c2 r2, xplay sp N c1 r ms' B c2 r2 ->
  xplay sp N c r (map Pebble ms ++ ms') (M + B) c2 r2.
Proof.
  intros sp N c ms M c1 H; induction H as [c|c m c1 w ms M c2 Hm Hp IH];
    intros r ms' B c3 r2 Hx; simpl.
  - assumption.
  - rewrite <- Nat.add_assoc. econstructor; [eassumption|]. apply IH; assumption.
Qed.

Theorem settle_glue : forall sp N ms1 M1 c ms2 M2,
  play sp [] ms1 M1 c -> In N c -> play sp c ms2 M2 [] ->
  settles sp (1 + M1 + M2) N.
Proof.
  intros sp N ms1 M1 c ms2 M2 P1 Hin P2.
  exists (map Pebble ms1 ++ Commit :: map Pebble ms2 ++ []).
  replace (1 + M1 + M2) with (M1 + (1 + (M2 + 0))) by lia.
  apply play_xplay with (c1 := c); [assumption|].
  apply xplay_commit; [assumption|].
  apply play_xplay with (c1 := []); [assumption|constructor].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. The way back needs a mark past the free wall.               *)
(* ------------------------------------------------------------------ *)

Theorem return_needs_a_mark : forall sp N ms1 M1 c ms2,
  play sp [] ms1 M1 c -> In N c -> play sp c ms2 0 [] -> reaches sp 0 N.
Proof.
  intros sp N ms1 M1 c ms2 P1 Hin P2.
  assert (G : good sp c) by (eapply play_good; [exact P1|apply good_empty]).
  pose proof (play_undo _ _ _ _ P2 G) as U.
  exists c. split; [eapply play_reach; exact U|assumption].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4. The ceiling.                                                *)
(* ------------------------------------------------------------------ *)

Theorem settle_ceiling : forall sp B N, 2 <= sp -> settles sp B N ->
  1 <= B /\
  (B <= 2 -> N <= 2 ^ sp - 1) /\
  N <= 2 ^ sp - 1 + (B - 2) * 2 ^ (sp - 2).
Proof.
  intros sp B N Hsp [ms H].
  destruct (settle_split _ _ _ _ H) as (ms1 & M1 & c & ms2 & M2 & P1 & Hin & P2 & HB).
  assert (R1 : reaches sp M1 N) by (exists c; split; [eapply play_reach; exact P1|assumption]).
  pose proof (space_merge_upper_bound _ _ _ Hsp R1) as W1.
  destruct M2 as [|M2].
  - pose proof (return_needs_a_mark _ _ _ _ _ _ P1 Hin P2) as R0.
    pose proof (space_merge_upper_bound _ _ _ Hsp R0) as W0.
    simpl in W0. repeat split; [lia|lia|].
    pose proof (Nat.le_0_l ((B - 2) * 2 ^ (sp - 2))). lia.
  - assert (HM : M1 <= B - 2) by lia.
    assert (M1 * 2 ^ (sp - 2) <= (B - 2) * 2 ^ (sp - 2)) by (apply Nat.mul_le_mono_r; exact HM).
    repeat split; [lia| |lia].
    intros HB2. assert (M1 = 0) by lia. subst M1. simpl in W1. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 5. The plays that attain it.                                   *)
(* ------------------------------------------------------------------ *)

Lemma del_single : forall a, del a [a] = [].
Proof. intros a; unfold del; simpl; rewrite Nat.eqb_refl; reflexivity. Qed.

(* Back from the anchored board to the lone anchor, free, then one mark. *)
Lemma anchored_returns : forall s a, 2 <= a ->
  exists ms, play (s + 2) (anchored s a) ms 1 [].
Proof.
  intros s a Ha.
  assert (G : good (s + 2) [a]) by (apply good_single; lia).
  assert (P3 : play (s + 2) [a] (ladder (S s) a) 0 (anchored s a)).
  { unfold anchored; rewrite <- ins_all_single. apply ladder_reaches_the_tower; auto.
    - right; left; reflexivity.
    - intros x [<-|[]]; lia.
    - simpl; lia. }
  apply play_undo in P3; [|assumption].
  exists (undo (ladder (S s) a) ++ [Merge a]).
  replace 1 with (0 + 1) by reflexivity.
  eapply play_app; [exact P3|].
  apply play_one. apply mstep_merge_eq.
  - left; reflexivity.
  - assumption.
  - intros [H|[]]; lia.
  - symmetry; apply del_single.
Qed.

Theorem settle_attained : forall sp, 2 <= sp ->
  settles sp 1 (2 ^ sp - 1) /\
  (forall M, settles sp (2 + M) (2 ^ sp - 1 + M * 2 ^ (sp - 2))).
Proof.
  intros sp Hsp. destruct sp as [|[|s]]; [lia|lia|].
  replace (S (S s)) with (s + 2) by lia. replace (s + 2 - 2) with s by lia.
  split.
  - (* the ladder out, the copy, the ladder back *)
    assert (P : play (s + 2) [] (ladder (s + 2) 0) 0 (tower (s + 2) 0)).
    { apply play_eq with (c1 := ins_all (tower (s + 2) 0) []).
      - apply ladder_reaches_the_tower; [apply good_empty|left; reflexivity|intros x []|simpl; lia].
      - apply ins_all_nil, tower_sorted. }
    assert (Hin : In (2 ^ (s + 2) - 1) (tower (s + 2) 0)).
    { replace (s + 2) with (S (S s)) by lia.
      replace (2 ^ S (S s) - 1) with (0 + 2 ^ S (S s) - 1) by lia. apply tower_top. }
    pose proof (play_undo _ _ _ _ P (good_empty _)) as U.
    replace 1 with (1 + 0 + 0) by reflexivity.
    eapply settle_glue; eassumption.
  - (* the walk with M marks, the copy, back to the anchor, one mark *)
    intros M.
    set (a := 2 ^ S s + M * 2 ^ s).
    pose proof (space_merge_play_ends_on_the_frontier s M) as P. fold a in P.
    assert (Ha : 2 <= a) by (unfold a; rewrite pow2_succ; pose proof (pow2_pos s); lia).
    destruct (anchored_returns s a Ha) as [ms2 P2].
    assert (Hin : In (2 ^ (s + 2) - 1 + M * 2 ^ s) (anchored s a)).
    { unfold anchored; right.
      replace (2 ^ (s + 2) - 1 + M * 2 ^ s) with (a + 2 ^ S s - 1).
      - apply tower_top.
      - unfold a. replace (s + 2) with (S (S s)) by lia.
        rewrite (pow2_succ (S s)). pose proof (pow2_pos (S s)). lia. }
    replace (2 + M) with (1 + M + 1) by lia.
    eapply settle_glue; eassumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 6. The law.                                                    *)
(* ------------------------------------------------------------------ *)

Definition settle_wall (sp B : nat) : nat :=
  if B <=? 2 then 2 ^ sp - 1 else 2 ^ sp - 1 + (B - 2) * 2 ^ (sp - 2).

Theorem settle_law : forall sp B, 2 <= sp ->
  (B = 0 -> forall N, ~ settles sp B N) /\
  (1 <= B -> settles sp B (settle_wall sp B)) /\
  (forall N, settles sp B N -> N <= settle_wall sp B).
Proof.
  intros sp B Hsp. destruct (settle_attained sp Hsp) as [A1 A2].
  repeat split.
  - intros -> N HS. destruct (settle_ceiling _ _ _ Hsp HS) as [H _]. lia.
  - intros HB. unfold settle_wall.
    destruct (Nat.leb_spec B 2) as [H2|H2].
    + destruct (Nat.eq_dec B 1) as [->|Hne]; [exact A1|].
      replace B with (2 + 0) by lia.
      replace (2 ^ sp - 1) with (2 ^ sp - 1 + 0 * 2 ^ (sp - 2)) by lia. apply A2.
    + replace B with (2 + (B - 2)) at 1 by lia. apply A2.
  - intros N HS. destruct (settle_ceiling _ _ _ Hsp HS) as [_ [H1 H2]].
    unfold settle_wall. destruct (Nat.leb_spec B 2); auto.
Qed.

(* Three pennies: the first mark buys nothing, and each later mark buys
   two squares: 7, 7, 9, 11. *)
Example three_pennies : settle_wall 3 1 = 7 /\ settle_wall 3 2 = 7 /\
  settle_wall 3 3 = 9 /\ settle_wall 3 4 = 11.
Proof. repeat split; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Part 7. The input in the room.                                      *)
(* ------------------------------------------------------------------ *)

(* Let the input take one of the sp slots.  Put it on square A >= 2 and
   the strip above it on A + 1, A + 2, ...: a play started from the lone
   penny [A] is the game with the input in the room.  Square A + 1 needs
   A, as square 1 needs the input; lifting A + 1 is free exactly while A
   is held; A itself can never be placed again (A - 1 is never held on
   squares the input's game uses), and lifting it is always a merge, the
   input's wipe.  The ceiling below holds even for plays that also use
   the squares under A, so it holds for the game with the input in the
   room; the plays that attain it stay at A and above. *)

Definition settles_from (sp B N : nat) (c0 : list nat) : Prop :=
  exists ms, xplay sp N c0 false ms B [] true.

Theorem settle_split_from : forall sp N c0 ms B, xplay sp N c0 false ms B [] true ->
  exists ms1 M1 c ms2 M2, play sp c0 ms1 M1 c /\ In N c /\ play sp c ms2 M2 [] /\
    1 + M1 + M2 <= B.
Proof.
  intros sp N c0 ms B H.
  destruct (xplay_first_commit _ _ _ _ _ _ _ _ H eq_refl eq_refl)
    as (ms1 & M1 & c & ms2 & B2 & P1 & Hin & P2 & E).
  destruct (xplay_drop _ _ _ _ _ _ _ _ P2) as (ms2' & M2 & P2' & HM).
  exists ms1, M1, c, ms2', M2. repeat split; auto. lia.
Qed.

Theorem settle_glue_from : forall sp N c0 ms1 M1 c ms2 M2,
  play sp c0 ms1 M1 c -> In N c -> play sp c ms2 M2 [] ->
  settles_from sp (1 + M1 + M2) N c0.
Proof.
  intros sp N c0 ms1 M1 c ms2 M2 P1 Hin P2.
  exists (map Pebble ms1 ++ Commit :: map Pebble ms2 ++ []).
  replace (1 + M1 + M2) with (M1 + (1 + (M2 + 0))) by lia.
  apply play_xplay with (c1 := c); [assumption|].
  apply xplay_commit; [assumption|].
  apply play_xplay with (c1 := []); [assumption|constructor].
Qed.

(* A lone penny far enough out is pinned: its wall is its own square
   plus the free reach of the other sp - 1 pennies. *)
Lemma wall_lone : forall sp A, 1 <= sp -> 2 ^ (sp - 1) < A ->
  wall sp (rev [A]) = A + 2 ^ (sp - 1) - 1.
Proof.
  intros sp A Hsp HA. simpl rev. unfold wall. simpl pinned.
  replace (pred sp) with (sp - 1) by lia. unfold free_reach_of.
  pose proof (pow2_pos (sp - 1)).
  destruct (Nat.leb_spec (A - 1) (2 ^ (sp - 1) - 1)) as [Hle|Hgt]; [lia|reflexivity].
Qed.

Definition input_wall (sp B : nat) : nat := 2 ^ (sp - 1) - 1 + (B - 2) * 2 ^ (sp - 2).

(* The ceiling: with the input in the room, bill B settles no square
   beyond input_wall sp B, and bill one settles nothing. *)
Theorem input_ceiling : forall sp A B n, 2 <= sp -> 2 ^ sp <= A ->
  settles_from sp B (A + n) [A] -> 2 <= B /\ n <= input_wall sp B.
Proof.
  intros sp A B n Hsp HA [ms H].
  destruct (settle_split_from _ _ _ _ _ H) as (ms1 & M1 & c & ms2 & M2 & P1 & Hin & P2 & HB).
  assert (Hpos : 1 <= 2 ^ (sp - 1)) by apply pow2_pos.
  assert (Hsucc : 2 ^ sp = 2 ^ (sp - 1) + 2 ^ (sp - 1)).
  { replace sp with (S (sp - 1)) at 1 by lia. apply pow2_succ. }
  assert (G0 : good sp [A]).
  { repeat split; [repeat constructor|intros x [<-|[]]; lia|simpl; lia]. }
  assert (G : good sp c) by (eapply play_good; eassumption).
  assert (HM2 : 1 <= M2).
  { destruct M2 as [|M2]; [|lia]. exfalso.
    pose proof (play_undo _ _ _ _ P2 G) as U.
    assert (R0 : reaches sp 0 (A + n)) by (exists c; split; [eapply play_reach; exact U|assumption]).
    pose proof (space_merge_upper_bound _ _ _ Hsp R0). simpl in *. lia. }
  pose proof (reach_wall _ _ _ _ (play_reach _ _ _ _ _ P1) Hsp G0) as W.
  rewrite (wall_lone sp A) in W by lia.
  destruct G as (_ & _ & Hl).
  assert (Hc : A + n <= wall sp (rev c)).
  { apply wall_covers; [rewrite rev_length; assumption|apply -> in_rev; assumption]. }
  assert (M1 * 2 ^ (sp - 2) <= (B - 2) * 2 ^ (sp - 2)) by (apply Nat.mul_le_mono_r; lia).
  unfold input_wall. split; lia.
Qed.

(* The plays: the ladder from the input, B - 2 merge rounds (the first
   one wipes the input), the copy, back to the anchor, one mark. *)
Theorem input_attained : forall sp A B, 2 <= sp -> 2 <= A -> 2 <= B ->
  settles_from sp B (A + input_wall sp B) [A].
Proof.
  intros sp A B Hsp HA HB. destruct sp as [|[|s]]; [lia|lia|].
  replace (S (S s)) with (s + 2) in * by lia.
  set (M := B - 2). set (a := A + M * 2 ^ s).
  assert (P0 : play (s + 2) [A] (ladder (S s) A) 0 (anchored s A)).
  { unfold anchored; rewrite <- ins_all_single. apply ladder_reaches_the_tower.
    - apply good_single; lia.
    - right; left; reflexivity.
    - intros x [<-|[]]; lia.
    - simpl; lia. }
  pose proof (merge_rounds_move_the_anchor s M A HA) as P1. fold a in P1.
  assert (Ha : 2 <= a) by (unfold a; lia).
  destruct (anchored_returns s a Ha) as [ms2 P2].
  assert (Hin : In (A + input_wall (s + 2) B) (anchored s a)).
  { unfold anchored; right.
    replace (A + input_wall (s + 2) B) with (a + 2 ^ S s - 1).
    - apply tower_top.
    - unfold input_wall, a, M. replace (s + 2 - 1) with (S s) by lia.
      replace (s + 2 - 2) with s by lia. pose proof (pow2_pos (S s)). lia. }
  replace B with (1 + (0 + M) + 1) at 1 by (unfold M; lia).
  eapply settle_glue_from; [eapply play_app; [exact P0|exact P1]|exact Hin|exact P2].
Qed.

(* The law: bill one settles nothing, and bill B >= 2 settles exactly the
   squares up to input_wall sp B = 2^(sp-1) - 1 + (B - 2) 2^(sp-2).  In
   marks (bill minus the toll): 1 + ceil((n - 2^(sp-1) + 1)^+ / 2^(sp-2)),
   the input's own wipe included. *)
Theorem input_law : forall sp B, 2 <= sp ->
  (B <= 1 -> forall n, ~ settles_from sp B (2 ^ sp + n) [2 ^ sp]) /\
  (2 <= B -> settles_from sp B (2 ^ sp + input_wall sp B) [2 ^ sp]) /\
  (forall n, settles_from sp B (2 ^ sp + n) [2 ^ sp] -> n <= input_wall sp B).
Proof.
  intros sp B Hsp. repeat split.
  - intros HB n HS. destruct (input_ceiling _ _ _ _ Hsp (le_n _) HS). lia.
  - intros HB. apply input_attained; [assumption| |assumption].
    pose proof (pow2_mono 1 sp). simpl in *. lia.
  - intros n HS. apply (input_ceiling _ _ _ _ Hsp (le_n _) HS).
Qed.

(* Three slots: bills 2, 3, 4 settle 3, 5, 7 squares; so four squares
   cost bill 3, against 4 for the toll plus the information term plus the
   two-slot forgetting cost. *)
Example input_three_slots : input_wall 3 2 = 3 /\ input_wall 3 3 = 5 /\ input_wall 3 4 = 7.
Proof. repeat split; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Part 8. The settle time at every mark budget: the recipe.           *)
(* ------------------------------------------------------------------ *)

(* A round trip is a play from the empty board back to the empty board.
   The settle recipe prices the round trips that place square n, with
   the book's recipes for a clean finish (cost, kcost) and for a free
   reach (hold):

     scost_loop     reach n free, come back the same way: twice the reach;
     scost_clean    finish clean on n, then one more tick;
     scost_anchor   finish clean on an anchor a, reach n above it free
                    with one penny fewer, come back, and pay one mark
                    for the anchor. *)
Inductive scost : nat -> nat -> nat -> nat -> Prop :=
| scost_loop : forall n p t, 1 <= n -> hold n p t -> scost n p 0 (2 * t)
| scost_clean : forall n p M t, kcost n p M t -> scost n p M (t + 1)
| scost_anchor : forall a r p M t1 t2, kcost a (S p) M t1 -> 1 <= r -> hold r p t2 ->
    scost (a + r) (S p) (S M) (t1 + 2 * t2 + 1).

Lemma scost_eq : forall n p M t n' M' t', scost n p M t -> n = n' -> M = M' -> t = t' ->
  scost n' p M' t'.
Proof. intros; subst; assumption. Qed.

Lemma hold_eq : forall n p t n' t', hold n p t -> n = n' -> t = t' -> hold n' p t'.
Proof. intros; subst; assumption. Qed.

Lemma hold_mono : forall r p t, hold r p t -> hold r (S p) t.
Proof.
  intros r p t H; induction H as [p|m r p t1 t2 Hc Hh IH]; [apply hold_zero|].
  apply hold_split; [apply cost_mono; assumption|assumption].
Qed.

(* A clean finish with no mark, and one more tick, takes at least twice
   the free reach (D' of the note). *)
Lemma clean_and_one_covers_the_loop : forall j k t, cost j k t ->
  exists t', hold j k t' /\ 2 * t' <= t + 1.
Proof.
  intros j k t H; induction H as [p|m g p t1 t2 t3 H1 _ H2 _ H3 (t' & Hh & Ht)].
  - exists 1. split; [|lia].
    eapply hold_eq; [apply (hold_split 1 0 p 1 0 (cost_one p) (hold_zero p))|lia|lia].
  - destruct (le_lt_dec t1 t2) as [Hle|Hlt].
    + exists (t1 + t'). split; [apply hold_split; assumption|lia].
    + exists (t2 + t'). split; [apply hold_split; [apply cost_mono; assumption|assumption]|lia].
Qed.

(* P1 of the note: a clean anchor m with x marks, one more tick, and a
   settle recipe above it with one penny fewer make a settle recipe for
   the whole strip with one mark more. *)
Lemma anchor_paid : forall d p y t2, scost d p y t2 -> forall m x t1, kcost m (S p) x t1 ->
  exists M' t', scost (m + d) (S p) M' t' /\ M' <= x + y + 1 /\ t' <= t1 + 1 + t2.
Proof.
  intros d p y t2 H; destruct H as [d p t Hd Hh|d p y t Hk|a r p y ta tr Hk Hr Hh]; intros m x t1 K.
  - exists (S x), (t1 + 2 * t + 1). split; [apply scost_anchor; assumption|lia].
  - exists (x + S y), (t1 + t + 1 + 1).
    split; [apply scost_clean; apply (kcost_join _ _ _ _ Hk _ _ _ K)|lia].
  - exists (S (x + S y)), (t1 + ta + 1 + 2 * tr + 1). split; [|lia].
    eapply scost_eq;
      [apply (scost_anchor _ _ _ _ _ _ (kcost_join _ _ _ _ Hk _ _ _ K) Hr (hold_mono _ _ _ Hh))
      |lia|reflexivity|reflexivity].
Qed.

(* P2 of the note: an anchor m that is cleaned free and uncleaned free,
   u ticks each way, and a settle recipe above it with one penny fewer
   make a settle recipe for the whole strip with no mark more. *)
Lemma anchor_free : forall d p y t2, scost d p y t2 -> forall m u, cost m (S p) u ->
  exists M' t', scost (m + d) (S p) M' t' /\ M' <= y /\ t' <= 2 * u + t2.
Proof.
  intros d p y t2 H; destruct H as [d p t Hd Hh|d p y t Hk|a r p y ta tr Hk Hr Hh]; intros m u C.
  - (* the loop above the anchor: a longer loop *)
    exists 0, (2 * (u + t)). split; [|lia].
    apply scost_loop; [lia|apply hold_split; assumption].
  - destruct y as [|y].
    + (* a free clean finish above the anchor: again a loop *)
      apply kcost_zero_inv in Hk.
      destruct (clean_and_one_covers_the_loop _ _ _ Hk) as (t' & Hh & Ht).
      exists 0, (2 * (u + t')). split; [|lia].
      apply scost_loop; [destruct (cost_pos _ _ _ C); lia|apply hold_split; assumption].
    + (* a clean finish with a mark: its last climb becomes the free
         reach, and part of the anchor moves under it *)
      inversion Hk as [|a g p0 M ta tg Ka Cg]; subst.
      destruct (clean_and_one_covers_the_loop _ _ _ Cg) as (tg' & Hg & Htg).
      destruct (cost_pos _ _ _ Cg) as (Hg1 & _ & _).
      inversion C as [p1|m2 m1 p1 v1 v2 v3 C1 C2 C3]; subst.
      * exists (S y), (1 + 1 + (ta + tg + 1) + 1). split; [|lia].
        apply scost_clean. apply (cost_join3 _ _ _ _ Hk); apply cost_one.
      * exists (S y), ((v1 + v2 + ta) + 2 * (v3 + tg') + 1). split; [|lia].
        eapply scost_eq;
          [apply (scost_anchor (m2 + a) (m1 + g) (S p0) y (v1 + v2 + ta) (v3 + tg') (cost_join3 _ _ _ _ Ka _ _ _ C1 C2))
          |lia|reflexivity|reflexivity].
        -- lia.
        -- apply hold_split; assumption.
  - (* an anchor play above the anchor: the two anchors join *)
    inversion C as [p1|m2 m1 p1 v1 v2 v3 C1 C2 C3]; subst.
    + exists (S y), ((1 + 1 + ta) + 2 * tr + 1). split; [|lia].
      eapply scost_eq;
        [apply (scost_anchor (1 + a) r _ _ _ _ (cost_join3 _ _ _ _ Hk _ _ _ (cost_one _) (cost_one _)) Hr
                  (hold_mono _ _ _ Hh))
        |lia|reflexivity|reflexivity].
    + exists (S y), ((v1 + v2 + ta) + 2 * (v3 + tr) + 1). split; [|lia].
      eapply scost_eq;
        [apply (scost_anchor (m2 + a) (m1 + r) _ y (v1 + v2 + ta) (v3 + tr) (cost_join3 _ _ _ _ Hk _ _ _ C1 C2))
        |lia|reflexivity|reflexivity].
      * lia.
      * apply hold_split; assumption.
Qed.

(* ---------- small facts about plays ---------- *)

Lemma place_in_play : forall sp c ms M c' n, play sp c ms M c' -> In (Place n) ms ->
  1 <= n /\ 1 <= sp.
Proof.
  intros sp c ms M c' n H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hin; [destruct Hin|].
  destruct Hin as [->|Hin]; [|apply IH; assumption].
  inversion Hm; subst. lia.
Qed.

Lemma in_lowm : forall j ms m, In m (lowm j ms) <-> In m ms /\ sq m <= j.
Proof. intros j ms m; unfold lowm; rewrite filter_In, Nat.leb_le; tauto. Qed.

Lemma length_lowm_le : forall j ms, length (lowm j ms) <= length ms.
Proof. intros j ms; unfold lowm; apply filter_length_le. Qed.

Lemma in_highm_place : forall j ms n, j < n -> In (Place n) ms -> In (Place (n - j)) (highm j ms).
Proof.
  intros j ms n Hj Hin. unfold highm. apply in_map_iff. exists (Place n). split; [reflexivity|].
  apply filter_In. split; [assumption|]. apply Nat.ltb_lt. assumption.
Qed.

(* A square that is absent before a play and held after it was placed. *)
Lemma placed_in_play : forall sp c ms M c' n, play sp c ms M c' -> ~ In n c -> In n c' ->
  In (Place n) ms.
Proof.
  intros sp c ms M c' n H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hn Hin; [contradiction|].
  destruct (in_dec Nat.eq_dec n c1) as [Hc1|Hc1]; [|right; apply IH; assumption].
  left. destruct Hm as [c k Hk1 Hnk Hpr Hlen|c k Hk Hpr|c k Hk Hk2 Hnk].
  - apply in_ins in Hc1. destruct Hc1 as [->|Hc1]; [reflexivity|contradiction].
  - apply in_del in Hc1. tauto.
  - apply in_del in Hc1. tauto.
Qed.

(* A square that is held before a play and absent after it was lifted. *)
Lemma lifted_in_play : forall sp c ms M c' n, play sp c ms M c' -> In n c -> ~ In n c' ->
  exists m, In m ms /\ sq m = n.
Proof.
  intros sp c ms M c' n H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hin Hn; [contradiction|].
  destruct (in_dec Nat.eq_dec n c1) as [Hc1|Hc1].
  - destruct (IH Hc1 Hn) as (m0 & Hm0 & E). exists m0. split; [right; assumption|assumption].
  - exists m. split; [left; reflexivity|].
    destruct Hm as [c k Hk1 Hnk Hpr Hlen|c k Hk Hpr|c k Hk Hk2 Hnk]; simpl.
    + exfalso. apply Hc1. apply in_ins. right. assumption.
    + destruct (Nat.eq_dec k n) as [E|E]; [assumption|]. exfalso. apply Hc1. apply in_del. split; [assumption|lia].
    + destruct (Nat.eq_dec k n) as [E|E]; [assumption|]. exfalso. apply Hc1. apply in_del. split; [assumption|lia].
Qed.

Lemma lowm_shorter : forall j ms m, In m ms -> j < sq m -> length (lowm j ms) < length ms.
Proof.
  intros j ms m; induction ms as [|x r IH]; intros Hin Hj; [destruct Hin|].
  simpl. destruct Hin as [->|Hin].
  - apply Nat.leb_gt in Hj. rewrite Hj. pose proof (length_lowm_le j r). lia.
  - specialize (IH Hin Hj). destruct (sq x <=? j); simpl; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 9. The settle time: the floor, by the cut.                     *)
(* ------------------------------------------------------------------ *)

(* Every round trip that places n pays the settle recipe.  The cut is at
   m, the largest over the nonempty boards of the lowest held square.
   The moves above m are a round trip with one penny fewer that places
   n - m.  The moves at or below m go from the empty board to the lone
   penny m and back.  If m = n the first half is a clean finish on n.
   Otherwise the way back pays a mark (anchor_paid), or it is free and
   then, played backward, it is a second clean finish on m: with a mark
   on the way out it gives anchor_paid again, and with none anchor_free. *)
Theorem a_round_trip_pays_the_recipe : forall T sp ms M n, length ms = T ->
  play sp [] ms M [] -> In (Place n) ms ->
  exists t M', scost n sp M' t /\ t <= T /\ M' <= M.
Proof.
  induction T as [T IH] using lt_wf_ind. intros sp ms M n HT Hp Hin.
  destruct (place_in_play _ _ _ _ _ _ Hp Hin) as [Hn1 Hsp1].
  assert (HM : M = mcount ms) by (eapply play_mcount; eassumption).
  assert (Hne : ms <> []) by (intros ->; destruct Hin).
  (* every move at or below n, or a shorter round trip *)
  destruct (lowm_all_or_shorter n ms) as [Hall|Hshort].
  2:{ pose proof (play_low _ _ _ _ _ n Hp (good_empty _)) as Hl. change (lowb n []) with (@nil nat) in Hl.
      assert (Hin' : In (Place n) (lowm n ms)) by (apply in_lowm; split; [assumption|simpl; lia]).
      destruct (IH (length (lowm n ms)) ltac:(lia) _ _ _ _ eq_refl Hl Hin') as (t & M' & Hk & Ht & HM').
      pose proof (mcount_lowm_le n ms).
      exists t, M'. repeat split; try assumption; lia. }
  destruct (trace_bounded _ _ _ _ _ n Hp Hall (bounded_nil n)) as [Hbd _].
  pose proof (trace_good _ _ _ _ _ Hp (good_empty _)) as Hgd.
  rewrite Forall_forall in Hbd, Hgd.
  set (Q := fun j => Forall (fun B => B = [] \/ lowb j B <> []) (trace [] ms)).
  assert (Qdec : forall j, {Q j} + {~ Q j}) by (intros j; apply Forall_dec; apply hdec).
  assert (Qn : Q n).
  { unfold Q. rewrite Forall_forall. intros B HB. destruct B as [|y l]; [left; reflexivity|right].
    rewrite (lowb_bounded _ _ (Hbd _ HB)). discriminate. }
  assert (Q0 : ~ Q 0).
  { unfold Q. rewrite Forall_forall. intros HQ.
    destruct (trace_first _ _ _ _ Hp Hne) as [l El].
    destruct (HQ [1]) as [E|E]; [rewrite El; left; reflexivity|discriminate|apply E; reflexivity]. }
  destruct (least_true Q Qdec n Qn Q0) as (m & Hm & Qm & Qm1).
  assert (HQm : forall B, In B (trace [] ms) -> B = [] \/ lowb m B <> []) by (apply Forall_forall; exact Qm).
  assert (HE : exists B, In B (trace [] ms) /\ lowb m B = [m]).
  { destruct (Forall_Exists_dec _ (hdec (m - 1)) (trace [] ms)) as [HF|HEx]; [contradiction|].
    apply Exists_exists in HEx. destruct HEx as (B & HB & HnB). exists B. split; [assumption|].
    destruct (HQm B HB) as [Hl|Hl]; [exfalso; apply HnB; left; assumption|].
    apply lowb_step; try lia; try assumption.
    - apply (Hgd B HB).
    - destruct (board_eq_dec (lowb (m - 1) B) []); [assumption|exfalso; apply HnB; right; assumption]. }
  destruct HE as (x & Hxin & Hx).
  apply in_split in Hxin. destruct Hxin as (l1 & l2 & Ht).
  destruct (trace_split _ _ _ _ _ _ _ _ Hp Ht) as (ms1 & ms2 & M1 & M2 & Ems & P1 & P2 & EM & T1 & T2 & Hne1).
  assert (Hgx : good sp x) by (eapply play_good; [exact P1|apply good_empty]).
  (* the low moves: out to the lone penny m, and back *)
  pose proof (play_low _ _ _ _ _ m P1 (good_empty _)) as L1.
  change (lowb m []) with (@nil nat) in L1. rewrite Hx in L1.
  pose proof (play_low _ _ _ _ _ m P2 Hgx) as L2.
  change (lowb m []) with (@nil nat) in L2. rewrite Hx in L2.
  assert (Hgm : good sp [m]) by (eapply play_good; [exact L1|apply good_empty]).
  assert (Elm : lowm m ms = lowm m ms1 ++ lowm m ms2) by (rewrite Ems; apply lowm_app).
  pose proof (length_low_high_moves m ms) as HL. rewrite Elm, app_length in HL.
  pose proof (mcount_low_high m ms) as HMc. rewrite Elm, mcount_app in HMc.
  assert (Hn1' : 1 <= length (lowm m ms1)) by (eapply play_nonempty; [exact L1|discriminate]).
  assert (Hn2' : 1 <= length (lowm m ms2)) by (eapply play_nonempty; [exact L2|discriminate]).
  destruct (one_pebble_alone_costs_the_recipe _ _ _ _ _ eq_refl L1) as (t1 & M1' & K1 & Ht1 & HM1).
  destruct (Nat.eq_dec m n) as [Emn|Hmn].
  { (* the lone penny is n itself: a clean finish, and at least one tick *)
    rewrite Emn in *. exists (t1 + 1), M1'. split; [apply scost_clean; assumption|lia]. }
  (* the high moves: a round trip with one penny fewer *)
  destruct sp as [|p]; [lia|].
  pose proof (play_high _ _ _ _ _ m Hp (good_empty _)) as Hh. change (highb m []) with (@nil nat) in Hh.
  assert (Hhinv : Forall (fun B => length (highb m B) <= p) (trace [] ms)).
  { rewrite Forall_forall. intros B HB. destruct (HQm B HB) as [E|Hl].
    - rewrite E. simpl. lia.
    - pose proof (length_low_high m B). destruct (Hgd B HB) as (_ & _ & Hlen).
      destruct (lowb m B); [congruence|simpl in *; lia]. }
  pose proof (trace_high _ _ _ _ _ m (fun B => length B <= p) Hp (good_empty _) Hhinv) as TH.
  change (highb m []) with (@nil nat) in TH.
  pose proof (play_tight _ p _ _ _ _ Hh TH) as Hh'.
  assert (Hinh : In (Place (n - m)) (highm m ms)) by (apply in_highm_place; [lia|assumption]).
  destruct (IH (length (highm m ms)) ltac:(lia) _ _ _ _ eq_refl Hh' Hinh) as (t3 & y & K3 & Ht3 & Hy).
  replace n with (m + (n - m)) by lia.
  destruct (Nat.eq_dec (mcount (lowm m ms2)) 0) as [E2|E2].
  2:{ (* the way back pays a mark *)
      destruct (anchor_paid _ _ _ _ K3 _ _ _ K1) as (M' & t' & Ks & HM' & Ht').
      exists t', M'. split; [assumption|lia]. }
  (* the way back is free: played backward it is a clean finish on m *)
  rewrite E2 in L2.
  pose proof (play_undo _ _ _ _ L2 Hgm) as U2.
  destruct (one_pebble_alone_costs_the_recipe _ _ _ _ _ eq_refl U2) as (t2 & M2' & K2 & Ht2 & HM2).
  rewrite length_undo in Ht2. assert (M2' = 0) by lia. subst M2'.
  destruct M1' as [|M1'].
  - (* no mark on the way out either *)
    apply kcost_zero_inv in K1. apply kcost_zero_inv in K2.
    destruct (le_lt_dec t1 t2) as [Hle|Hlt].
    + destruct (anchor_free _ _ _ _ K3 _ _ K1) as (M' & t' & Ks & HM' & Ht').
      exists t', M'. split; [assumption|lia].
    + destruct (anchor_free _ _ _ _ K3 _ _ K2) as (M' & t' & Ks & HM' & Ht').
      exists t', M'. split; [assumption|lia].
  - (* a mark on the way out: charge it to the anchor of the way back *)
    destruct (anchor_paid _ _ _ _ K3 _ _ _ K2) as (M' & t' & Ks & HM' & Ht').
    exists t', M'. split; [assumption|lia].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 10. The settle time: the book's price lists and the three      *)
(* plays.                                                              *)
(* ------------------------------------------------------------------ *)

(* The note's two price lists, read off the book's.  R0 m p is the
   least number of ticks to reach square m with p pennies and no mark,
   and Cl a s M the least number to finish clean on square a (a alone
   on the board) with s pennies and at most M marks.  Each is defined
   exactly when the square is within its list; the two theorems below
   are the book's laws T14 and T18 under these names. *)
Definition R0 (m p : nat) : nat := psum (hprices p) m.
Definition R0_ok (m p : nat) : Prop := 1 <= m <= length (hprices p).
Definition Cl (a s M : nat) : nat := psum (kprices s M) a.
Definition Cl_ok (a s M : nat) : Prop := 1 <= a <= length (kprices s M).

Lemma tprices_zero : forall p, tprices (S p) 0 = hprices (S p).
Proof. intros p. rewrite tprices_S, hprices_S. reflexivity. Qed.

Lemma kprices_zero : forall M, kprices 0 M = [].
Proof. induction M as [|M IH]; [reflexivity|]. rewrite kprices_any, IH. reflexivity. Qed.

Lemma held_is_positive : forall sp ms M c' n, play sp [] ms M c' -> In n c' -> 1 <= n.
Proof.
  intros sp ms M c' n Hp Hn.
  destruct (play_good _ _ _ _ _ Hp (good_empty _)) as (_ & Hpos & _). apply Hpos; assumption.
Qed.

Theorem R0_is_the_free_reach_time : forall p n,
  (forall ms c', play (S p) [] ms 0 c' -> In n c' ->
     R0_ok n (S p) /\ R0 n (S p) <= length ms) /\
  (R0_ok n (S p) ->
     exists ms c', play (S p) [] ms 0 c' /\ In n c' /\ length ms = R0 n (S p)).
Proof.
  intros p n. destruct (the_fewest_ticks_are_the_cheapest_prices p 0 n) as [F A].
  rewrite tprices_zero in F, A. unfold R0_ok, R0. split.
  - intros ms c' Hp Hn. destruct (F ms 0 c' Hp (le_n 0) Hn) as [L Sx].
    pose proof (held_is_positive _ _ _ _ _ Hp Hn). repeat split; assumption.
  - intros H. destruct (A H) as (ms & M0 & c' & Hp & HM & Hn & L).
    assert (M0 = 0) by lia. subst M0. exists ms, c'. repeat split; assumption.
Qed.

Theorem Cl_is_the_clean_time : forall p M a,
  (forall ms M0, play (S p) [] ms M0 [a] -> M0 <= M ->
     Cl_ok a (S p) M /\ Cl a (S p) M <= length ms) /\
  (Cl_ok a (S p) M ->
     exists ms M0, play (S p) [] ms M0 [a] /\ M0 <= M /\ length ms = Cl a (S p) M).
Proof.
  intros p M a. destruct (a_clean_finish_pays_its_own_prices p M a) as [F A].
  unfold Cl_ok, Cl. split.
  - intros ms M0 Hp HM. destruct (F ms M0 Hp HM) as [L Sx].
    assert (1 <= a) by (eapply held_is_positive; [exact Hp|left; reflexivity]).
    repeat split; assumption.
  - exact A.
Qed.

(* Formula E of the note: T is the time of one of the three plays for
   square n with s pennies and at most M marks.

     2 R0(n, s)                                  out and back, no mark;
     Cl(n, s, M) + 1                             the clean finish, then the commit;
     Cl(a, s, M - 1) + 2 R0(n - a, s - 1) + 1    a clean finish on an anchor
       for some 1 <= a < n, and only if M >= 1   a, the free climb above it
                                                 and back, one mark for a.  *)
Definition three_plays (n s M T : nat) : Prop :=
  (R0_ok n s /\ T = 2 * R0 n s) \/
  (Cl_ok n s M /\ T = Cl n s M + 1) \/
  (exists a, 1 <= a < n /\ 1 <= M /\ Cl_ok a s (M - 1) /\ R0_ok (n - a) (s - 1) /\
     T = Cl a s (M - 1) + 2 * R0 (n - a) (s - 1) + 1).

(* The settle recipe pays one of the three plays. *)
Lemma the_recipe_pays_a_play : forall n s M' t M, scost n s M' t -> M' <= M ->
  exists E, three_plays n s M E /\ E <= t.
Proof.
  intros n s M' t M H HM; destruct H as [n p t Hn Hh|n p M' t Hk|a r p M' t1 t2 Hk Hr Hh].
  - destruct (hold_pays_the_prices _ _ _ Hh) as [L Sx].
    exists (2 * R0 n p). split; [left; unfold R0_ok; repeat split; assumption|unfold R0; lia].
  - destruct (one_penny_alone_with_marks_pays_the_prices _ _ _ _ Hk) as [L Sx].
    destruct (kprices_more p (M - M') M' n L) as [L' S'].
    replace (M - M' + M') with M in * by lia.
    destruct (kcost_pos _ _ _ _ Hk) as [Hn _].
    exists (Cl n p M + 1). split; [right; left; unfold Cl_ok; repeat split; assumption|unfold Cl; lia].
  - destruct (one_penny_alone_with_marks_pays_the_prices _ _ _ _ Hk) as [L Sx].
    destruct (kprices_more (S p) (M - 1 - M') M' a L) as [L' S'].
    replace (M - 1 - M' + M') with (M - 1) in * by lia.
    destruct (hold_pays_the_prices _ _ _ Hh) as [L2 S2].
    destruct (kcost_pos _ _ _ _ Hk) as [Ha _].
    exists (Cl a (S p) (M - 1) + 2 * R0 (a + r - a) (S p - 1) + 1).
    replace (a + r - a) with r by lia. replace (S p - 1) with p by lia.
    split; [|unfold Cl, R0; lia].
    right; right. exists a. replace (a + r - a) with r by lia. replace (S p - 1) with p by lia.
    unfold Cl_ok, R0_ok. repeat split; try assumption; lia.
Qed.

(* The floor for round trips: a play from the empty board back to it
   that places n, with at most M marks, takes at least the time of one
   of the three plays.  This is the cut argument of the note, for every
   number of pennies, every mark budget and every square. *)
Theorem round_trip_floor : forall sp M n ms M0, play sp [] ms M0 [] -> M0 <= M ->
  In (Place n) ms -> exists E, three_plays n sp M E /\ E <= length ms.
Proof.
  intros sp M n ms M0 Hp HM Hin.
  destruct (a_round_trip_pays_the_recipe _ _ _ _ _ eq_refl Hp Hin) as (t & M' & Hs & Ht & HM').
  destruct (the_recipe_pays_a_play _ _ _ _ M Hs ltac:(lia)) as (E & HE & HEt).
  exists E. split; [assumption|lia].
Qed.

(* ---------- the three plays as round trips ---------- *)

(* Any placement of n in a play can be followed at once by its free
   lift; the moves above n - 1 are then dropped.  The play gets at most
   one move longer and ends on the same board below n. *)
Lemma lift_right_after_placing : forall sp pre post M c' n, play sp [] (pre ++ Place n :: post) M c' ->
  exists ms' M', play sp [] ms' M' (lowb (n - 1) c') /\ In (Place n) ms' /\
    length ms' <= length pre + length post + 2 /\ M' <= M /\
    Forall (fun m => sq m <= n) ms'.
Proof.
  intros sp pre post M c' n Hp.
  destruct (play_split _ _ _ _ _ _ Hp) as (M1 & M2 & c0 & P1 & P2 & EM).
  destruct (play_cons_inv _ _ _ _ _ _ P2) as (c1 & w & M3 & Hm & P3 & EM2).
  assert (G0 : good sp c0) by (eapply play_good; [exact P1|apply good_empty]).
  assert (G1 : good sp c1) by (eapply mstep_good; eassumption).
  inversion Hm as [c k Hk1 Hnk Hpr Hlen| |]; subst.
  destruct G0 as (S0 & Pos0 & Len0).
  set (j := n - 1).
  pose proof (play_low _ _ _ _ _ j P1 (good_empty _)) as A. change (lowb j []) with (@nil nat) in A.
  pose proof (play_low _ _ _ _ _ j P3 G1) as B.
  rewrite (lowb_ins_high j n c0 S0) in B by (unfold j; lia).
  assert (Mid : play sp (lowb j c0) [Place n; Unplace n] 0 (lowb j c0)).
  { change 0 with (0 + (0 + 0)).
    apply play_cons with (c1 := ins n (lowb j c0)).
    - apply mstep_place.
      + assumption.
      + rewrite in_lowb. tauto.
      + destruct Hpr as [->|Hpr]; [left; reflexivity|right]. apply in_lowb. split; [assumption|unfold j; lia].
      + pose proof (length_lowb j c0). lia.
    - apply play_cons with (c1 := lowb j c0); [|constructor].
      apply mstep_unplace_eq.
      + apply in_ins. left; reflexivity.
      + destruct Hpr as [->|Hpr]; [left; reflexivity|right]. apply in_ins. right.
        apply in_lowb. split; [assumption|unfold j; lia].
      + symmetry. apply del_ins. rewrite in_lowb. tauto. }
  pose proof (play_app _ _ _ _ _ _ _ _ A (play_app _ _ _ _ _ _ _ _ Mid B)) as R.
  exists (lowm j pre ++ [Place n; Unplace n] ++ lowm j post), (mcount (lowm j pre) + (0 + mcount (lowm j post))).
  split; [exact R|]. split; [apply in_or_app; right; left; reflexivity|].
  split; [|split].
  - rewrite !app_length. simpl. pose proof (length_lowm_le j pre). pose proof (length_lowm_le j post). lia.
  - pose proof (mcount_lowm_le j pre). pose proof (mcount_lowm_le j post).
    pose proof (play_mcount _ _ _ _ _ P1). pose proof (play_mcount _ _ _ _ _ P3). lia.
  - apply Forall_app; split; [|apply Forall_app; split].
    + apply Forall_forall. intros m Hmm. apply in_lowm in Hmm. unfold j in Hmm. lia.
    + repeat constructor.
    + apply Forall_forall. intros m Hmm. apply in_lowm in Hmm. unfold j in Hmm. lia.
Qed.

(* A round trip that places n can be kept on the squares 1, ..., n. *)
Lemma round_trip_on_the_strip : forall sp ms M n, play sp [] ms M [] -> In (Place n) ms ->
  exists ms' M', play sp [] ms' M' [] /\ In (Place n) ms' /\ length ms' <= length ms /\
    M' <= M /\ Forall (fun m => sq m <= n) ms'.
Proof.
  intros sp ms M n Hp Hin.
  pose proof (play_low _ _ _ _ _ n Hp (good_empty _)) as L. change (lowb n []) with (@nil nat) in L.
  exists (lowm n ms), (mcount (lowm n ms)). split; [exact L|]. split; [|split; [|split]].
  - apply in_lowm. split; [assumption|simpl; lia].
  - apply length_lowm_le.
  - pose proof (mcount_lowm_le n ms). pose proof (play_mcount _ _ _ _ _ Hp). lia.
  - apply Forall_forall. intros m Hm. apply in_lowm in Hm. tauto.
Qed.

(* The ceiling for round trips: each of the three plays is a round trip
   on the squares 1, ..., n that places n, within its time and its marks. *)
Theorem round_trip_plays : forall sp M n E, three_plays n sp M E ->
  exists ms M0, play sp [] ms M0 [] /\ M0 <= M /\ In (Place n) ms /\ length ms <= E /\
    Forall (fun m => sq m <= n) ms.
Proof.
  intros sp M n E H.
  assert (G : exists ms M0, play sp [] ms M0 [] /\ M0 <= M /\ In (Place n) ms /\ length ms <= E).
  { destruct sp as [|p].
    { exfalso. destruct H as [[[H1 H2] _]|[[[H1 H2] _]|(a & _ & _ & [H1 H2] & _)]].
      - simpl in H2. lia.
      - rewrite kprices_zero in H2. simpl in H2. lia.
      - rewrite kprices_zero in H2. simpl in H2. lia. }
    destruct H as [[Hok ->]|[[Hok ->]|(a & Ha & HM & Hc & Hr & ->)]].
    - (* out and back *)
      destruct (proj2 (R0_is_the_free_reach_time p n) Hok) as (ms & c' & Hp & Hn & L).
      pose proof (play_undo _ _ _ _ Hp (good_empty _)) as U.
      exists (ms ++ undo ms), (0 + 0). split; [eapply play_app; eassumption|]. split; [lia|]. split.
      + apply in_or_app. left. eapply placed_in_play; [exact Hp|intros []|exact Hn].
      + rewrite app_length, length_undo. lia.
    - (* the clean finish, with n lifted free right after its placement *)
      destruct (proj2 (Cl_is_the_clean_time p M n) Hok) as (ms & M0 & Hp & HM0 & L).
      assert (Hin : In (Place n) ms) by (eapply placed_in_play; [exact Hp|intros []|left; reflexivity]).
      apply in_split in Hin. destruct Hin as (pre & post & ->).
      destruct (lift_right_after_placing _ _ _ _ _ _ Hp) as (ms' & M' & Hp' & Hin' & L' & HM' & _).
      rewrite lowb_single_high in Hp' by (destruct Hok; lia).
      exists ms', M'. split; [assumption|]. split; [lia|]. split; [assumption|].
      rewrite app_length in L. simpl in L. lia.
    - (* the anchor, the free climb above it and back, one mark *)
      replace (S p - 1) with p in * by lia.
      destruct p as [|q]; [destruct Hr as [Hr1 Hr2]; simpl in Hr2; lia|].
      destruct (proj2 (Cl_is_the_clean_time (S q) (M - 1) a) Hc) as (A & MA & PA & HMA & LA).
      destruct (proj2 (R0_is_the_free_reach_time q (n - a)) Hr) as (H & c' & PH & Hn & LH).
      assert (Ga : good (S (S q)) [a]) by (eapply play_good; [exact PA|apply good_empty]).
      pose proof (play_above _ _ _ _ _ a PH (good_empty _) ltac:(lia)) as PU. simpl upb in PU at 1.
      pose proof (play_undo _ _ _ _ PU Ga) as PD.
      assert (Last : exists mv w, mstep (S (S q)) [a] mv [] w /\ w <= 1).
      { destruct (Nat.eq_dec a 1) as [->|Hne].
        - exists (Unplace 1), 0. split; [|lia].
          apply mstep_unplace_eq; [left; reflexivity|left; reflexivity|symmetry; apply del_single].
        - exists (Merge a), 1. split; [|lia].
          apply mstep_merge_eq; [left; reflexivity|lia| |symmetry; apply del_single].
          intros [E|[]]; lia. }
      destruct Last as (mv & w & Hmv & Hw).
      exists (A ++ map (upm1 a) H ++ undo (map (upm1 a) H) ++ [mv]), (MA + (0 + (0 + w))).
      split; [|split; [|split]].
      + eapply play_app; [exact PA|]. eapply play_app; [exact PU|].
        eapply play_app; [exact PD|]. apply play_one. exact Hmv.
      + lia.
      + apply in_or_app. right. apply in_or_app. left.
        assert (Hin : In (Place (n - a)) H) by (eapply placed_in_play; [exact PH|intros []|exact Hn]).
        apply in_map_iff. exists (Place (n - a)). split; [simpl; f_equal; lia|assumption].
      + rewrite !app_length, length_undo, map_length. simpl. lia. }
  destruct G as (ms & M0 & Hp & HM0 & Hin & L).
  destruct (round_trip_on_the_strip _ _ _ _ Hp Hin) as (ms' & M' & Hp' & Hin' & L' & HM' & F).
  exists ms', M'. repeat split; try assumption; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 11. The settle time: runs with the record.                     *)
(* ------------------------------------------------------------------ *)

(* The pebble moves of a run, and its marks.  The ticks of a run are
   its length, the commit included. *)
Fixpoint pebbles (xs : list xmove) : list move :=
  match xs with
  | [] => []
  | Pebble m :: r => m :: pebbles r
  | Commit :: r => pebbles r
  end.

Definition xmarks (xs : list xmove) : nat := mcount (pebbles xs).

Lemma pebbles_app : forall a b, pebbles (a ++ b) = pebbles a ++ pebbles b.
Proof. induction a as [|x a IH]; intros b; [reflexivity|]. destruct x; simpl; rewrite IH; reflexivity. Qed.

Lemma pebbles_map : forall ms, pebbles (map Pebble ms) = ms.
Proof. induction ms as [|m ms IH]; [reflexivity|]. simpl. rewrite IH. reflexivity. Qed.

Lemma pebbles_length : forall xs, length (pebbles xs) <= length xs.
Proof. induction xs as [|x xs IH]; [simpl; lia|]. destruct x; simpl; lia. Qed.

(* For move, the already kept start must omit the target. *)
Definition move_commit_map (N : nat) (s : list nat * bool) : list nat * bool :=
  if snd s then s
  else if existsb (Nat.eqb N) (fst s) then (del N (fst s), true) else s.

Theorem move_commit_merges : forall N c, In N c ->
  (c, false) <> (del N c, true) /\
  move_commit_map N (c, false) = move_commit_map N (del N c, true) /\
  move_commit_map N (c, false) = (del N c, true).
Proof.
  intros N c Hin.
  assert (H : existsb (Nat.eqb N) c = true).
  { apply existsb_exists. exists N. split; [assumption|apply Nat.eqb_refl]. }
  unfold move_commit_map. simpl. rewrite H.
  split; [discriminate|split; reflexivity].
Qed.

(* The move form of the note: the commit takes N off the board and into
   the record, and it acts only on an open record.  (xplay above is the
   copy form: its commit leaves the board alone.) *)
Inductive mvplay (sp N : nat) : list nat -> bool -> list xmove -> list nat -> bool -> Prop :=
| mvplay_nil : forall c r, mvplay sp N c r [] c r
| mvplay_pebble : forall c r m c1 w xs c2 r2,
    mstep sp c m c1 w -> mvplay sp N c1 r xs c2 r2 ->
    mvplay sp N c r (Pebble m :: xs) c2 r2
| mvplay_commit : forall c xs c2 r2,
    In N c -> mvplay sp N (del N c) true xs c2 r2 ->
    mvplay sp N c false (Commit :: xs) c2 r2.

Lemma play_mvplay : forall sp N c ms M c1, play sp c ms M c1 ->
  forall r xs c2 r2, mvplay sp N c1 r xs c2 r2 ->
  mvplay sp N c r (map Pebble ms ++ xs) c2 r2.
Proof.
  intros sp N c ms M c1 H; induction H as [c|c m c1 w ms M c2 Hm Hp IH];
    intros r xs c3 r2 Hx; simpl; [assumption|].
  econstructor; [eassumption|]. apply IH; assumption.
Qed.

(* After the commit a move-form run is a strip play. *)
Lemma mvplay_kept : forall sp N c r xs c2 r2, mvplay sp N c r xs c2 r2 -> r = true ->
  exists ms M, xs = map Pebble ms /\ play sp c ms M c2 /\ r2 = true.
Proof.
  intros sp N c r xs c2 r2 H; induction H as [c r|c r m c1 w xs c2 r2 Hm _ IH|c xs c2 r2 _ _ _];
    intros Er; [|destruct (IH Er) as (ms & M & -> & P & E)|discriminate].
  - exists [], 0. repeat split; [constructor|assumption].
  - exists (m :: ms), (w + M). repeat split; [econstructor; eassumption|assumption].
Qed.

(* A move-form run that ends kept: a strip play out to a board holding
   N, the commit, and a strip play on from that board without N. *)
Lemma mvplay_cut : forall sp N c r xs c2 r2, mvplay sp N c r xs c2 r2 -> r = false -> r2 = true ->
  exists ms1 M1 c1 ms2 M2, xs = map Pebble ms1 ++ Commit :: map Pebble ms2 /\
    play sp c ms1 M1 c1 /\ In N c1 /\ play sp (del N c1) ms2 M2 c2.
Proof.
  intros sp N c r xs c2 r2 H; induction H as [c r|c r m c1 w xs c2 r2 Hm _ IH|c xs c2 r2 Hin Hx _];
    intros Er Er2; subst; [discriminate| |].
  - destruct (IH eq_refl eq_refl) as (ms1 & M1 & c1' & ms2 & M2 & -> & P1 & Hin & P2).
    exists (m :: ms1), (w + M1), c1', ms2, M2. repeat split; try assumption.
    econstructor; eassumption.
  - destruct (mvplay_kept _ _ _ _ _ _ _ Hx eq_refl) as (ms2 & M2 & -> & P2 & _).
    exists [], 0, c, ms2, M2. repeat split; try assumption. constructor.
Qed.

Lemma good_del : forall sp k c, good sp c -> good sp (del k c).
Proof.
  intros sp k c (Hs & Hp & Hl). repeat split.
  - apply sorted_del; assumption.
  - intros x Hx. apply in_del in Hx. apply Hp; tauto.
  - unfold del. pose proof (filter_length_le (fun x => negb (x =? k)) c). lia.
Qed.

(* A move-form run is no shorter than a round trip that places N, with
   no fewer marks. *)
Lemma a_move_run_is_a_round_trip : forall sp N xs, mvplay sp N [] false xs [] true ->
  exists ms M, play sp [] ms M [] /\ In (Place N) ms /\ length ms <= length xs /\ M <= xmarks xs.
Proof.
  intros sp N xs H.
  destruct (mvplay_cut _ _ _ _ _ _ _ H eq_refl eq_refl) as (ms1 & M1 & c1 & ms2 & M2 & -> & P1 & Hin & P2).
  assert (G1 : good sp c1) by (eapply play_good; [exact P1|apply good_empty]).
  assert (HN : 1 <= N) by (destruct G1 as (_ & Hpos & _); apply Hpos; assumption).
  assert (Hpl : In (Place N) ms1) by (eapply placed_in_play; [exact P1|intros []|exact Hin]).
  apply in_split in Hpl. destruct Hpl as (pre & post & E). subst ms1.
  destruct (lift_right_after_placing _ _ _ _ _ _ P1) as (ms' & M' & Hp' & Hin' & L' & HM' & _).
  pose proof (play_low _ _ _ _ _ (N - 1) P2 (good_del _ _ _ G1)) as L2.
  change (lowb (N - 1) []) with (@nil nat) in L2.
  rewrite (lowb_del_high (N - 1) N c1 (proj1 G1)) in L2 by lia.
  exists (ms' ++ lowm (N - 1) ms2), (M' + mcount (lowm (N - 1) ms2)).
  split; [eapply play_app; eassumption|]. split; [apply in_or_app; left; assumption|]. split.
  - rewrite !app_length, !map_length. simpl. rewrite map_length, app_length. simpl.
    pose proof (length_lowm_le (N - 1) ms2). lia.
  - unfold xmarks. rewrite pebbles_app. simpl. rewrite !pebbles_map, mcount_app.
    pose proof (mcount_lowm_le (N - 1) ms2). pose proof (play_mcount _ _ _ _ _ P1). lia.
Qed.

(* A round trip on the squares 1, ..., n that places n gives a
   move-form run that is no longer and has no more marks: commit right
   after a placement of n, and drop the later moves on n. *)
Lemma a_round_trip_settles : forall sp ms M n, play sp [] ms M [] -> In (Place n) ms ->
  Forall (fun m => sq m <= n) ms ->
  exists xs, mvplay sp n [] false xs [] true /\ xmarks xs <= M /\ length xs <= length ms /\
    Forall (fun m => sq m <= n) (pebbles xs).
Proof.
  intros sp ms M n Hp Hin F.
  apply in_split in Hin. destruct Hin as (pre & post & ->).
  destruct (play_split _ _ _ _ _ _ Hp) as (M1 & M2 & c0 & P1 & P2 & EM).
  destruct (play_cons_inv _ _ _ _ _ _ P2) as (c1 & w & M3 & Hm & P3 & EM2).
  assert (G0 : good sp c0) by (eapply play_good; [exact P1|apply good_empty]).
  assert (G1 : good sp c1) by (eapply mstep_good; eassumption).
  apply Forall_app in F. destruct F as [Fpre Fpost].
  destruct (trace_bounded _ _ _ _ _ n P1 Fpre (bounded_nil n)) as [_ Hb0].
  pose proof Hm as Hm'.
  inversion Hm as [c k Hk1 Hnk Hpr Hlen| |]; subst.
  assert (Hb : bounded c0 (n - 1)).
  { intros x Hx. specialize (Hb0 x Hx). assert (x <> n) by (intros ->; contradiction). lia. }
  pose proof (play_low _ _ _ _ _ (n - 1) P3 G1) as B. change (lowb (n - 1) []) with (@nil nat) in B.
  destruct G0 as (S0 & _ & _).
  rewrite (lowb_ins_high (n - 1) n c0 S0) in B by lia.
  rewrite (lowb_bounded _ _ Hb) in B.
  assert (Hrm : exists m, In m post /\ sq m = n).
  { eapply lifted_in_play; [exact P3|apply in_ins; left; reflexivity|intros []]. }
  destruct Hrm as (mr & Hmr & Esq).
  pose proof (lowm_shorter (n - 1) post mr Hmr ltac:(lia)) as Hshort.
  exists (map Pebble pre ++ Pebble (Place n) :: Commit :: map Pebble (lowm (n - 1) post)).
  split; [|split; [|split]].
  - eapply play_mvplay; [exact P1|].
    eapply mvplay_pebble; [exact Hm'|].
    apply mvplay_commit; [apply in_ins; left; reflexivity|].
    rewrite del_ins by assumption.
    rewrite <- (app_nil_r (map Pebble (lowm (n - 1) post))).
    eapply play_mvplay; [exact B|constructor].
  - unfold xmarks. rewrite pebbles_app. simpl. rewrite !pebbles_map, mcount_app. simpl.
    pose proof (mcount_lowm_le (n - 1) post).
    pose proof (play_mcount _ _ _ _ _ P1). pose proof (play_mcount _ _ _ _ _ P3). lia.
  - rewrite !app_length, !map_length. simpl. rewrite map_length. lia.
  - rewrite pebbles_app. simpl. rewrite !pebbles_map.
    apply Forall_app; split; [assumption|]. constructor; [simpl; lia|].
    apply Forall_forall. intros m Hmm. apply in_lowm in Hmm. lia.
Qed.

(* The copy form.  Dropping the commits of a run leaves a strip play. *)
Lemma xplay_pebbles : forall sp N c r xs B c2 r2, xplay sp N c r xs B c2 r2 ->
  play sp c (pebbles xs) (xmarks xs) c2.
Proof.
  intros sp N c r xs B c2 r2 H; induction H as [c r|c r m c1 w xs B c2 r2 Hm _ IH|c r xs B c2 r2 _ _ IH].
  - constructor.
  - simpl. unfold xmarks. simpl pebbles. rewrite (mstep_mcount _ _ _ _ _ (pebbles xs) Hm).
    econstructor; eassumption.
  - exact IH.
Qed.

Lemma xplay_has_a_commit : forall sp N c r xs B c2 r2, xplay sp N c r xs B c2 r2 ->
  r = false -> r2 = true -> length (pebbles xs) < length xs.
Proof.
  intros sp N c r xs B c2 r2 H; induction H as [c r|c r m c1 w xs B c2 r2 _ _ IH|c r xs B c2 r2 _ _ _];
    intros Er Er2; subst; [discriminate| |].
  - simpl. specialize (IH eq_refl eq_refl). lia.
  - simpl. pose proof (pebbles_length xs). lia.
Qed.

Lemma xplay_places : forall sp N c r xs B c2 r2, xplay sp N c r xs B c2 r2 ->
  r = false -> r2 = true -> ~ In N c -> In (Place N) (pebbles xs).
Proof.
  intros sp N c r xs B c2 r2 H; induction H as [c r|c r m c1 w xs B c2 r2 Hm _ IH|c r xs B c2 r2 Hin _ _];
    intros Er Er2 Hn; subst; [discriminate| |contradiction].
  simpl. destruct (in_dec Nat.eq_dec N c1) as [Hc1|Hc1]; [|right; apply IH; auto].
  left. destruct Hm as [c k Hk1 Hnk Hpr Hlen|c k Hk Hpr|c k Hk Hk2 Hnk].
  - apply in_ins in Hc1. destruct Hc1 as [->|Hc1]; [reflexivity|contradiction].
  - apply in_del in Hc1. tauto.
  - apply in_del in Hc1. tauto.
Qed.

(* The bill of a copy-form run is its marks plus its commits. *)
Lemma xplay_bill : forall sp N c r xs B c2 r2, xplay sp N c r xs B c2 r2 ->
  B = xmarks xs + (length xs - length (pebbles xs)).
Proof.
  intros sp N c r xs B c2 r2 H; induction H as [c r|c r m c1 w xs B c2 r2 Hm _ IH|c r xs B c2 r2 _ _ IH].
  - reflexivity.
  - unfold xmarks in *. simpl pebbles. rewrite (mstep_mcount _ _ _ _ _ (pebbles xs) Hm). simpl length.
    rewrite IH, Nat.sub_succ. lia.
  - unfold xmarks in *. simpl pebbles. simpl length. rewrite IH. pose proof (pebbles_length xs). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 12. The settle time: claim E.                                  *)
(* ------------------------------------------------------------------ *)

(* settle_in sp M n T: square n is settled by a move-form run with sp
   pennies, at most M marks and exactly T ticks, the commit counted;
   the run starts on the empty board with the record open and ends on
   the empty board with the record kept.  settle_in_copy is the same
   for the copy form.  The strip is not cut off at n: a run may use the
   squares above n. *)
Definition settle_in (sp M n T : nat) : Prop :=
  exists xs, mvplay sp n [] false xs [] true /\ xmarks xs <= M /\ length xs = T.

Definition settle_in_copy (sp M n T : nat) : Prop :=
  exists xs B, xplay sp n [] false xs B [] true /\ xmarks xs <= M /\ length xs = T.

(* The floor: no settle run is faster than the best of the three plays. *)
Theorem settle_time_floor : forall sp M n T, settle_in sp M n T ->
  exists E, three_plays n sp M E /\ E <= T.
Proof.
  intros sp M n T (xs & H & HM & <-).
  destruct (a_move_run_is_a_round_trip _ _ _ H) as (ms & M0 & Hp & Hin & L & HM0).
  destruct (round_trip_floor sp M n ms M0 Hp ltac:(lia) Hin) as (E & HE & HEl).
  exists E. split; [assumption|lia].
Qed.

Theorem settle_time_floor_copy : forall sp M n T, settle_in_copy sp M n T ->
  exists E, three_plays n sp M E /\ E + 1 <= T.
Proof.
  intros sp M n T (xs & B & H & HM & <-).
  pose proof (xplay_pebbles _ _ _ _ _ _ _ _ H) as Hp.
  pose proof (xplay_has_a_commit _ _ _ _ _ _ _ _ H eq_refl eq_refl) as L.
  pose proof (xplay_places _ _ _ _ _ _ _ _ H eq_refl eq_refl (fun F => F)) as Hin.
  destruct (round_trip_floor sp M n _ _ Hp HM Hin) as (E & HE & HEl).
  exists E. split; [assumption|lia].
Qed.

(* The ceiling: each of the three plays is a settle run on the squares
   1, ..., n, within its time and with at most M marks. *)
Theorem settle_time_plays : forall sp M n E, three_plays n sp M E ->
  exists xs, mvplay sp n [] false xs [] true /\ xmarks xs <= M /\ length xs <= E /\
    Forall (fun m => sq m <= n) (pebbles xs).
Proof.
  intros sp M n E H.
  destruct (round_trip_plays _ _ _ _ H) as (ms & M0 & Hp & HM0 & Hin & L & F).
  destruct (a_round_trip_settles _ _ _ _ Hp Hin F) as (xs & Hx & HMx & Lx & Fx).
  exists xs. repeat split; try assumption; lia.
Qed.

Theorem settle_time_plays_copy : forall sp M n E, three_plays n sp M E ->
  exists xs, xplay sp n [] false xs (xmarks xs + 1) [] true /\ xmarks xs <= M /\
    length xs <= E + 1 /\ Forall (fun m => sq m <= n) (pebbles xs).
Proof.
  intros sp M n E H.
  destruct (round_trip_plays _ _ _ _ H) as (ms & M0 & Hp & HM0 & Hin & L & F).
  apply in_split in Hin. destruct Hin as (pre & post & ->).
  destruct (play_split _ _ _ _ _ _ Hp) as (M1 & M2 & c0 & P1 & P2 & EM).
  destruct (play_cons_inv _ _ _ _ _ _ P2) as (c1 & w & M3 & Hm & P3 & EM2).
  assert (Hc1 : In n c1) by (inversion Hm; subst; apply in_ins; left; reflexivity).
  assert (Hw : w = 0) by (inversion Hm; reflexivity). subst w.
  pose proof (play_mcount _ _ _ _ _ P1) as E1. pose proof (play_mcount _ _ _ _ _ P3) as E3.
  set (xs := map Pebble (pre ++ [Place n]) ++ Commit :: map Pebble post ++ []).
  assert (Ep : pebbles xs = pre ++ Place n :: post).
  { unfold xs. rewrite pebbles_app. simpl. rewrite pebbles_app, !pebbles_map. simpl.
    rewrite app_nil_r, <- app_assoc. reflexivity. }
  assert (Em : xmarks xs = M1 + M3).
  { unfold xmarks. rewrite Ep, mcount_app. simpl. lia. }
  exists xs. split; [|split; [|split]].
  - rewrite Em. replace (M1 + M3 + 1) with ((M1 + 0) + (1 + (M3 + 0))) by lia. unfold xs.
    apply play_xplay with (c1 := c1).
    + eapply play_app; [exact P1|apply play_one; exact Hm].
    + apply xplay_commit; [assumption|].
      apply play_xplay with (c1 := []); [assumption|constructor].
  - lia.
  - unfold xs. rewrite !app_length, !map_length, app_length in *. simpl in *.
    rewrite app_length, map_length. simpl. lia.
  - rewrite Ep. assumption.
Qed.

(* Claim E, as the note states it: square n can be settled with at most
   M marks within T ticks exactly when one of the three plays takes at
   most T ticks.  So the least marks W(S, T) are the least M for which
   formula E is at most T. *)
Theorem settle_within : forall sp M n T,
  (exists T', settle_in sp M n T' /\ T' <= T) <-> (exists E, three_plays n sp M E /\ E <= T).
Proof.
  intros sp M n T; split.
  - intros (T' & H & HT). destruct (settle_time_floor _ _ _ _ H) as (E & HE & HEl).
    exists E. split; [assumption|lia].
  - intros (E & HE & HEl). destruct (settle_time_plays _ _ _ _ HE) as (xs & Hx & HM & L & _).
    exists (length xs). split; [exists xs; repeat split; assumption|lia].
Qed.

Theorem settle_within_copy : forall sp M n T,
  (exists T', settle_in_copy sp M n T' /\ T' <= T + 1) <-> (exists E, three_plays n sp M E /\ E <= T).
Proof.
  intros sp M n T; split.
  - intros (T' & H & HT). destruct (settle_time_floor_copy _ _ _ _ H) as (E & HE & HEl).
    exists E. split; [assumption|lia].
  - intros (E & HE & HEl). destruct (settle_time_plays_copy _ _ _ _ HE) as (xs & Hx & HM & L & _).
    exists (length xs). split; [exists xs, (xmarks xs + 1); repeat split; assumption|lia].
Qed.

(* The same as a least time: the least ticks to settle n with at most M
   marks are the least time of the three plays, formula E; the copy
   form takes exactly one tick more. *)
Definition least_time (P : nat -> Prop) (T : nat) : Prop := P T /\ forall T', P T' -> T <= T'.

Theorem settle_time_law : forall sp M n T,
  least_time (settle_in sp M n) T <-> least_time (three_plays n sp M) T.
Proof.
  intros sp M n T; split; intros [H Hmin].
  - destruct (settle_time_floor _ _ _ _ H) as (E & HE & HEl).
    destruct (settle_time_plays _ _ _ _ HE) as (xs & Hx & HM & L & _).
    assert (HT : T <= length xs) by (apply Hmin; exists xs; repeat split; assumption).
    assert (E = T) by lia. subst E. split; [assumption|].
    intros E' HE'. destruct (settle_time_plays _ _ _ _ HE') as (xs' & Hx' & HM' & L' & _).
    assert (T <= length xs') by (apply Hmin; exists xs'; repeat split; assumption). lia.
  - destruct (settle_time_plays _ _ _ _ H) as (xs & Hx & HM & L & _).
    assert (Hs : settle_in sp M n (length xs)) by (exists xs; repeat split; assumption).
    destruct (settle_time_floor _ _ _ _ Hs) as (E & HE & HEl).
    pose proof (Hmin _ HE). assert (length xs = T) by lia. subst T. split; [assumption|].
    intros T' H'. destruct (settle_time_floor _ _ _ _ H') as (E' & HE' & HEl').
    pose proof (Hmin _ HE'). lia.
Qed.

Theorem settle_time_law_copy : forall sp M n T,
  least_time (settle_in_copy sp M n) (T + 1) <-> least_time (three_plays n sp M) T.
Proof.
  intros sp M n T; split; intros [H Hmin].
  - destruct (settle_time_floor_copy _ _ _ _ H) as (E & HE & HEl).
    destruct (settle_time_plays_copy _ _ _ _ HE) as (xs & Hx & HM & L & _).
    assert (HT : T + 1 <= length xs) by (apply Hmin; exists xs, (xmarks xs + 1); repeat split; assumption).
    assert (E = T) by lia. subst E. split; [assumption|].
    intros E' HE'. destruct (settle_time_plays_copy _ _ _ _ HE') as (xs' & Hx' & HM' & L' & _).
    assert (T + 1 <= length xs') by (apply Hmin; exists xs', (xmarks xs' + 1); repeat split; assumption). lia.
  - destruct (settle_time_plays_copy _ _ _ _ H) as (xs & Hx & HM & L & _).
    assert (Hs : settle_in_copy sp M n (length xs)) by (exists xs, (xmarks xs + 1); repeat split; assumption).
    destruct (settle_time_floor_copy _ _ _ _ Hs) as (E & HE & HEl).
    pose proof (Hmin _ HE). assert (length xs = T + 1) by lia. split; [rewrite <- H1; assumption|].
    intros T' H'. destruct (settle_time_floor_copy _ _ _ _ H') as (E' & HE' & HEl').
    pose proof (Hmin _ HE'). lia.
Qed.

(* With no mark the law is Bennett's: out and back, twice the free reach
   (B1 of the note, on the strip).  The clean finish and the commit are
   never faster, and the anchor play needs a mark. *)
Lemma the_clean_time_covers_the_loop : forall p n, Cl_ok n (S p) 0 ->
  R0_ok n (S p) /\ 2 * R0 n (S p) <= Cl n (S p) 0 + 1.
Proof.
  intros p n [H1 H2]. change (kprices (S p) 0) with (prices (S p)) in H2.
  pose proof (the_prices_leave_one_penny_alone p n (conj H1 H2)) as C.
  destruct (clean_and_one_covers_the_loop _ _ _ C) as (t' & Hh & Ht).
  destruct (hold_pays_the_prices _ _ _ Hh) as [L Sx].
  unfold R0_ok, R0, Cl. change (kprices (S p) 0) with (prices (S p)). repeat split; try assumption; lia.
Qed.

Theorem no_mark_settle_time : forall sp n T,
  least_time (settle_in sp 0 n) T <-> (R0_ok n sp /\ T = 2 * R0 n sp).
Proof.
  intros sp n T. rewrite settle_time_law. split.
  - intros [H Hmin]. destruct H as [[Hok ->]|[[Hok ->]|(a & _ & HM & _)]]; [split; [assumption|reflexivity]| |lia].
    destruct sp as [|p]; [destruct Hok as [H1 H2]; rewrite kprices_zero in H2; simpl in H2; lia|].
    destruct (the_clean_time_covers_the_loop p n Hok) as [Hr Hle].
    split; [assumption|].
    assert (Cl n (S p) 0 + 1 <= 2 * R0 n (S p)) by (apply Hmin; left; split; [assumption|reflexivity]). lia.
  - intros [Hok ->]. split; [left; split; [assumption|reflexivity]|].
    intros T' [[_ ->]|[[Hc ->]|(a & _ & HM & _)]]; [lia| |lia].
    destruct sp as [|p]; [destruct Hc as [H1 H2]; rewrite kprices_zero in H2; simpl in H2; lia|].
    destruct (the_clean_time_covers_the_loop p n Hc). lia.
Qed.

(* A row of the note's table: with three pennies, square 7 is settled
   in 26 ticks with no mark, 18 with one and 14 with two, and no faster.
   The 18 is the anchor play on square 4: 9 + 2 * 4 + 1. *)
Ltac no_play_is_faster :=
  let T := fresh "T" in let a := fresh "a" in
  let H1 := fresh "H1" in let Ha := fresh "Ha" in let HM := fresh "HM" in
  let Hc := fresh "Hc" in let Hr := fresh "Hr" in
  intros T [[_ ->]|[[H1 ->]|(a & Ha & HM & Hc & Hr & ->)]];
  [vm_compute; lia
  |try (vm_compute; lia); exfalso; vm_compute in H1; lia
  |try lia;
   assert (a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6) as [->|[->|[->|[->|[->| ->]]]]] by lia;
   try (vm_compute; lia); exfalso; vm_compute in Hc; vm_compute in Hr; lia].

Example three_pennies_seven_squares :
  least_time (settle_in 3 0 7) 26 /\ least_time (settle_in 3 1 7) 18 /\
  least_time (settle_in 3 2 7) 14.
Proof.
  rewrite !settle_time_law. repeat split.
  - left. vm_compute. lia.
  - no_play_is_faster.
  - right; right. exists 4. vm_compute. lia.
  - no_play_is_faster.
  - right; left. vm_compute. lia.
  - no_play_is_faster.
Qed.

Print Assumptions move_commit_merges.
Print Assumptions settle_split.
Print Assumptions settle_glue.
Print Assumptions return_needs_a_mark.
Print Assumptions settle_ceiling.
Print Assumptions settle_attained.
Print Assumptions settle_law.
Print Assumptions input_ceiling.
Print Assumptions input_attained.
Print Assumptions input_law.
Print Assumptions R0_is_the_free_reach_time.
Print Assumptions Cl_is_the_clean_time.
Print Assumptions a_round_trip_pays_the_recipe.
Print Assumptions round_trip_floor.
Print Assumptions round_trip_plays.
Print Assumptions settle_time_floor.
Print Assumptions settle_time_floor_copy.
Print Assumptions settle_time_plays.
Print Assumptions settle_time_plays_copy.
Print Assumptions settle_within.
Print Assumptions settle_within_copy.
Print Assumptions settle_time_law.
Print Assumptions settle_time_law_copy.
Print Assumptions no_mark_settle_time.
