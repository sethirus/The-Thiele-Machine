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
   one mark for the way back, and the first mark buys nothing. *)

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

Print Assumptions settle_split.
Print Assumptions settle_glue.
Print Assumptions return_needs_a_mark.
Print Assumptions settle_ceiling.
Print Assumptions settle_attained.
Print Assumptions settle_law.
Print Assumptions input_ceiling.
Print Assumptions input_attained.
Print Assumptions input_law.
