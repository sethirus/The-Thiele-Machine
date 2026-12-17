(* The strip game with a kept record, as a Thiele machine.

   The boards, the moves and their weights are those of ch22_toll.v, and
   the record with its Commit is that of ch22_settle.v.  Here they become
   one machine.  A state is a board with the record.  An instruction is a
   move of the settlement game.  Placing a penny on square k and lifting it
   with the left square held are one instruction, a flip of square k, so
   that an instruction which can be undone is undone by itself.  A move
   that the game does not allow leaves the state alone.  The price is one
   for a marked removal, one for Commit and nothing for a flip.  The
   reading is the record.

     strip_member         the machine is a member whenever square N can be
                          settled at all.
     plays_are_runs       every play of the settlement game is a run with
                          the same end and the same bill.
     runs_are_plays       every run is a play with the same end whose bill
                          is at most the run's total price.
     settling_costs       the kernel's floor: a run that raises the record
                          costs at least one.
     strip_ceiling        a run from the empty board and open record to the
                          empty board and kept record, with total price B,
                          settles no square beyond settle_wall sp B.
     strip_attained       and the square at the wall is settled by a run of
                          total price exactly B.
     reach_ceiling        a run of total price B from the empty board
                          covers no square beyond 2^sp - 1 + B 2^(sp-2).
     reach_attained       and a run of total price exactly M covers the
                          square 2^sp - 1 + M 2^(sp-2).
     commit_merges_by_the_root
                          Root.raise_merges applied to Commit.
     wipe_merges          a marked removal sends two boards to one.
     free_keeps_apart     a flip sends no two good boards to one.
     every_kept_reading_is_paid
                          for any reading of the whole state that never
                          falls, a move that raises it at a good board has
                          price at least one.  The flips are ruled out by
                          Root.no_return. *)
From Coq Require Import List Arith Lia Bool PeanoNat.
From Coq Require Import Sorting.Sorted.
Require Import ch22_toll ch22_settle.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Root.
Import ListNotations.

Section Strip.
Variables (sp N : nat).

Definition pred_held (k : nat) (c : list nat) : bool := (k =? 1) || memb (k - 1) c.
Definition can_place (k : nat) (c : list nat) : bool :=
  (1 <=? k) && negb (memb k c) && pred_held k c && (length c <? sp).
Definition can_lift (k : nat) (c : list nat) : bool := memb k c && pred_held k c.
Definition can_wipe (k : nat) (c : list nat) : bool :=
  memb k c && (2 <=? k) && negb (memb (k - 1) c).

Definition flip (k : nat) (c : list nat) : list nat :=
  if can_place k c then ins k c else if can_lift k c then del k c else c.

Definition board_move (c : list nat) (m : move) : list nat :=
  match m with
  | Place k | Unplace k => flip k c
  | Merge k => if can_wipe k c then del k c else c
  end.

Definition strip_step (s : list nat * bool) (x : xmove) : list nat * bool :=
  match x with
  | Pebble m => (board_move (fst s) m, snd s)
  | Commit => commit_map N s
  end.

Definition strip_cost (x : xmove) : nat :=
  match x with
  | Pebble (Merge _) => 1
  | Pebble _ => 0
  | Commit => 1
  end.

Definition strip : AxSys bool two_pre :=
  mk_axsys bool two_pre (list nat * bool) xmove strip_step strip_cost snd.

Definition strip_start (s : list nat * bool) : Prop := s = ([], false).

Lemma pred_held_spec k c : pred_held k c = true <-> k = 1 \/ In (k - 1) c.
Proof. unfold pred_held. rewrite orb_true_iff, Nat.eqb_eq, memb_spec. reflexivity. Qed.

Lemma can_place_spec k c : can_place k c = true <->
  1 <= k /\ ~ In k c /\ (k = 1 \/ In (k - 1) c) /\ length c < sp.
Proof.
  unfold can_place.
  rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, Nat.ltb_lt, memb_false, pred_held_spec.
  tauto.
Qed.

Lemma can_lift_spec k c : can_lift k c = true <-> In k c /\ (k = 1 \/ In (k - 1) c).
Proof. unfold can_lift. rewrite andb_true_iff, memb_spec, pred_held_spec. reflexivity. Qed.

Lemma can_wipe_spec k c : can_wipe k c = true <-> In k c /\ 2 <= k /\ ~ In (k - 1) c.
Proof.
  unfold can_wipe.
  rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, memb_spec, memb_false. tauto.
Qed.

Lemma commit_in c r : In N c -> commit_map N (c, r) = (c, true).
Proof.
  intro hin. unfold commit_map. simpl.
  assert (e : existsb (Nat.eqb N) c = true).
  { apply existsb_exists. exists N. split; [exact hin | apply Nat.eqb_refl]. }
  rewrite e. reflexivity.
Qed.

(* The game's moves are the machine's moves. *)
Lemma mstep_board c m c1 w : mstep sp c m c1 w ->
  board_move c m = c1 /\ strip_cost (Pebble m) = w.
Proof.
  intro h. inversion h as [c0 k a b p l|c0 k i p|c0 k i a b]; subst; simpl;
    split; try reflexivity.
  - unfold flip. rewrite (proj2 (can_place_spec k c)) by tauto. reflexivity.
  - unfold flip.
    assert (no : can_place k c = false).
    { destruct (can_place k c) eqn:e; [|reflexivity].
      apply can_place_spec in e. tauto. }
    rewrite no, (proj2 (can_lift_spec k c)) by tauto. reflexivity.
  - rewrite (proj2 (can_wipe_spec k c)) by tauto. reflexivity.
Qed.

Lemma board_mstep c m : board_move c m = c \/
  exists m' w, mstep sp c m' (board_move c m) w /\ w <= strip_cost (Pebble m).
Proof.
  assert (flips : forall k, flip k c = c \/
            exists m' w, mstep sp c m' (flip k c) w /\ w <= 0).
  { intro k. unfold flip. destruct (can_place k c) eqn:e1.
    - right. exists (Place k), 0. apply can_place_spec in e1.
      destruct e1 as (a & b & p & l). split; [apply mstep_place; assumption | lia].
    - destruct (can_lift k c) eqn:e2; [|left; reflexivity].
      right. exists (Unplace k), 0. apply can_lift_spec in e2.
      destruct e2 as (i & p). split; [apply mstep_unplace; assumption | lia]. }
  destruct m as [k|k|k]; simpl; try apply flips.
  destruct (can_wipe k c) eqn:e; [|left; reflexivity].
  right. exists (Merge k), 1. apply can_wipe_spec in e. destruct e as (i & a & b).
  split; [apply mstep_merge; assumption | lia].
Qed.

Theorem plays_are_runs c r ms B c2 r2 : xplay sp N c r ms B c2 r2 ->
  ax_run (X:=strip) ms (c, r) = (c2, r2) /\ ax_total (X:=strip) ms = B.
Proof.
  intro h. induction h as [c r|c r m c1 w ms B c2 r2 hm _ [run bill]
                          |c r ms B c2 r2 hin _ [run bill]].
  - split; reflexivity.
  - destruct (mstep_board c m c1 w hm) as [eb ec].
    change (ax_run (X:=strip) ms (board_move c m, r) = (c2, r2) /\
            strip_cost (Pebble m) + ax_total (X:=strip) ms = w + B).
    rewrite eb, ec, run, bill. split; reflexivity.
  - change (ax_run (X:=strip) ms (commit_map N (c, r)) = (c2, r2) /\
            1 + ax_total (X:=strip) ms = 1 + B).
    rewrite (commit_in c r hin), run, bill. split; reflexivity.
Qed.

Theorem runs_are_plays tr : forall c r c2 r2,
  ax_run (X:=strip) tr (c, r) = (c2, r2) ->
  exists ms B, xplay sp N c r ms B c2 r2 /\ B <= ax_total (X:=strip) tr.
Proof.
  induction tr as [|x tr IH]; intros c r c2 r2 run.
  - simpl in run. injection run as <- <-. exists [], 0. split; [constructor | simpl; lia].
  - destruct x as [m|].
    + change (ax_run (X:=strip) tr (board_move c m, r) = (c2, r2)) in run.
      change (ax_total (X:=strip) (Pebble m :: tr))
        with (strip_cost (Pebble m) + ax_total (X:=strip) tr).
      destruct (board_mstep c m) as [idle|(m' & w & hm & le)].
      * rewrite idle in run. destruct (IH _ _ _ _ run) as (ms & B & pl & bound).
        exists ms, B. split; [exact pl | lia].
      * destruct (IH _ _ _ _ run) as (ms & B & pl & bound).
        exists (Pebble m' :: ms), (w + B).
        split; [econstructor; eassumption | lia].
    + change (ax_run (X:=strip) tr (commit_map N (c, r)) = (c2, r2)) in run.
      change (ax_total (X:=strip) (Commit :: tr)) with (1 + ax_total (X:=strip) tr).
      destruct (existsb (Nat.eqb N) c) eqn:e.
      * assert (hin : In N c).
        { apply existsb_exists in e. destruct e as (y & hy & ey).
          apply Nat.eqb_eq in ey. subst y. exact hy. }
        rewrite (commit_in c r hin) in run.
        destruct (IH _ _ _ _ run) as (ms & B & pl & bound).
        exists (Commit :: ms), (1 + B). split; [|lia].
        apply xplay_commit; assumption.
      * assert (same : commit_map N (c, r) = (c, r)).
        { unfold commit_map. simpl. rewrite e. reflexivity. }
        rewrite same in run. destruct (IH _ _ _ _ run) as (ms & B & pl & bound).
        exists ms, B. split; [exact pl | lia].
Qed.

(* Membership. *)
Lemma strip_toll : ax_a2 (X:=strip).
Proof.
  intros [c r] x ex. destruct x as [m|]; [|simpl; lia].
  exfalso. apply ex. simpl. apply bp_le_refl.
Qed.

Lemma strip_grows : ax_grows (X:=strip).
Proof.
  intros [c r] x. destruct x as [m|]; simpl; [apply bp_le_refl|].
  unfold commit_map. simpl. destruct (existsb (Nat.eqb N) c); simpl.
  - apply two_le. auto.
  - apply bp_le_refl.
Qed.

Lemma not_kept_below_open : ~ bp_le two_pre true false.
Proof. intro le. pose proof (proj1 (two_le _ _) le eq_refl). discriminate. Qed.

Theorem strip_member B : settles sp B N -> ax_thiele strip strip_start.
Proof.
  intros [ms pl]. split; [exact strip_toll|]. split; [exact strip_grows|].
  exists ([], false), ms. split; [reflexivity|].
  rewrite (proj1 (plays_are_runs _ _ _ _ _ _ pl)). exact not_kept_below_open.
Qed.

(* The toll on this machine. *)
Theorem settling_costs tr c c2 :
  ax_run (X:=strip) tr (c, false) = (c2, true) -> ax_total (X:=strip) tr >= 1.
Proof.
  intro run.
  apply (proj2 (@ax_floor_iff_a2 bool two_pre strip) strip_toll tr (c, false)).
  rewrite run. exact not_kept_below_open.
Qed.

(* The wall. *)
Lemma settle_wall_mono B B' : B <= B' -> settle_wall sp B <= settle_wall sp B'.
Proof.
  intro le. unfold settle_wall.
  destruct (B <=? 2) eqn:e1; destruct (B' <=? 2) eqn:e2.
  - apply Nat.le_refl.
  - apply Nat.le_add_r.
  - apply Nat.leb_gt in e1. apply Nat.leb_le in e2. lia.
  - apply Nat.add_le_mono_l, Nat.mul_le_mono_r. lia.
Qed.

Theorem strip_ceiling : 2 <= sp -> forall tr,
  ax_run (X:=strip) tr ([], false) = ([], true) ->
  N <= settle_wall sp (ax_total (X:=strip) tr).
Proof.
  intros room tr run.
  destruct (runs_are_plays tr _ _ _ _ run) as (ms & B & pl & bound).
  pose proof (proj2 (proj2 (settle_law sp B room)) N (ex_intro _ ms pl)) as wall.
  eapply Nat.le_trans; [exact wall | apply settle_wall_mono, bound].
Qed.

Theorem strip_attained : 2 <= sp -> forall B, 1 <= B -> N = settle_wall sp B ->
  exists tr, ax_run (X:=strip) tr ([], false) = ([], true) /\
             ax_total (X:=strip) tr = B.
Proof.
  intros room B pos here.
  destruct (proj1 (proj2 (settle_law sp B room)) pos) as [ms pl].
  rewrite <- here in pl. exists ms. exact (plays_are_runs _ _ _ _ _ _ pl).
Qed.

(* The reach wall of ch22_toll, on the same machine. *)
Lemma play_xplay c ms M c' r : play sp c ms M c' -> xplay sp N c r (map Pebble ms) M c' r.
Proof.
  intro h. induction h as [c|c m c1 w ms M c2 hm _ IH]; simpl.
  - constructor.
  - econstructor; eassumption.
Qed.

Theorem reach_ceiling : 2 <= sp -> forall tr c r k,
  ax_run (X:=strip) tr ([], false) = (c, r) -> In k c ->
  k <= 2 ^ sp - 1 + ax_total (X:=strip) tr * 2 ^ (sp - 2).
Proof.
  intros room tr c r k run here.
  destruct (runs_are_plays tr _ _ _ _ run) as (ms & B & pl & bound).
  destruct (xplay_drop _ _ _ _ _ _ _ _ pl) as (ms' & M & bare & le).
  assert (got : reaches sp M k).
  { exists c. split; [exact (play_reach _ _ _ _ _ bare) | exact here]. }
  pose proof (space_merge_upper_bound sp M k room got) as wall.
  eapply Nat.le_trans; [exact wall|].
  apply Nat.add_le_mono_l, Nat.mul_le_mono_r. lia.
Qed.

Theorem reach_attained : 2 <= sp -> forall M, exists tr c,
  ax_run (X:=strip) tr ([], false) = (c, false) /\ ax_total (X:=strip) tr = M /\
  In (2 ^ sp - 1 + M * 2 ^ (sp - 2)) c.
Proof.
  intros room M.
  destruct (space_merge_lower_bound sp M room) as (c & far & here).
  destruct (reach_play _ _ _ _ far) as [ms bare].
  exists (map Pebble ms), c.
  destruct (plays_are_runs _ _ _ _ _ _ (play_xplay _ _ _ _ false bare)) as [run bill].
  repeat split; assumption.
Qed.

(* Where the priced moves merge. *)
Theorem commit_merges_by_the_root c : In N c ->
  ~ Root.keeps_apart strip [(c, false); (c, true)] Commit.
Proof.
  intro hin.
  apply (Root.raise_merges strip [(c, false); (c, true)] (c, false) Commit strip_grows).
  - constructor; [simpl; intros [e|[]]; discriminate|].
    constructor; [simpl; tauto | constructor].
  - intros s [<-|[<-|[]]]; simpl; rewrite (commit_in c _ hin); right; left; reflexivity.
  - left. reflexivity.
  - unfold ax_exits. simpl. rewrite (commit_in c false hin). exact not_kept_below_open.
Qed.

Theorem wipe_merges k c : In k c -> 2 <= k -> ~ In (k - 1) c ->
  c <> del k c /\ board_move c (Merge k) = board_move (del k c) (Merge k).
Proof.
  intros i a b. split.
  - intro e. rewrite e in i. apply in_del in i. tauto.
  - simpl. rewrite (proj2 (can_wipe_spec k c)) by tauto.
    assert (no : can_wipe k (del k c) = false).
    { destruct (can_wipe k (del k c)) eqn:e; [|reflexivity].
      apply can_wipe_spec in e. destruct e as (h & _). apply in_del in h. tauto. }
    rewrite no. reflexivity.
Qed.

(* A flip is its own undoing. *)
Lemma flip_twice k c : good sp c -> flip k (flip k c) = c.
Proof.
  intros (srt & pos & len). unfold flip at 2. destruct (can_place k c) eqn:e1.
  - apply can_place_spec in e1. destruct e1 as (a & b & p & l). unfold flip.
    assert (no : can_place k (ins k c) = false).
    { destruct (can_place k (ins k c)) eqn:e; [|reflexivity].
      apply can_place_spec in e. exfalso. apply (proj1 (proj2 e)).
      apply in_ins. left. reflexivity. }
    assert (yes : can_lift k (ins k c) = true).
    { apply can_lift_spec. split; [apply in_ins; left; reflexivity|].
      destruct p as [e|h]; [left; exact e | right; apply in_ins; right; exact h]. }
    rewrite no, yes. apply del_ins. exact b.
  - destruct (can_lift k c) eqn:e2.
    + apply can_lift_spec in e2. destruct e2 as (i & p). unfold flip.
      pose proof (pos k i) as one.
      assert (yes : can_place k (del k c) = true).
      { apply can_place_spec. split; [exact one|]. split.
        - intro h. apply in_del in h. tauto.
        - split.
          + destruct p as [e|h]; [left; exact e|].
            right. apply in_del. split; [exact h | lia].
          + pose proof (length_del k c srt i). lia. }
      rewrite yes. apply ins_del; assumption.
    + unfold flip. rewrite e1, e2. reflexivity.
Qed.

Theorem free_move_undone c m : good sp c -> strip_cost (Pebble m) = 0 ->
  board_move (board_move c m) m = c.
Proof.
  intros g free. destruct m as [k|k|k]; simpl in *; try discriminate;
    apply flip_twice; exact g.
Qed.

Theorem free_keeps_apart c c' m : good sp c -> good sp c' ->
  strip_cost (Pebble m) = 0 -> board_move c m = board_move c' m -> c = c'.
Proof.
  intros g g' free e.
  rewrite <- (free_move_undone c m g free), e. apply free_move_undone; assumption.
Qed.

(* Any reading of the whole state that never falls. *)
Section AnyReading.
Variables (A : Type) (Q : BPre A) (rho : list nat * bool -> A).

Definition reread : AxSys A Q :=
  mk_axsys A Q (list nat * bool) xmove strip_step strip_cost rho.

Theorem every_kept_reading_is_paid : ax_grows (X:=reread) ->
  forall c r x, good sp c -> ax_exits (X:=reread) (c, r) x -> strip_cost x >= 1.
Proof.
  intros grows c r x g ex.
  destruct (strip_cost x) eqn:free; [|lia]. exfalso.
  destruct x as [m|]; [|discriminate].
  apply (Root.no_return reread (c, r) [Pebble m] [Pebble m] grows ex).
  simpl. rewrite (free_move_undone c m g free). reflexivity.
Qed.

End AnyReading.

Theorem once_kept tr c : snd (ax_run (X:=strip) tr (c, true)) = true.
Proof.
  pose proof (Root.run_rises strip strip_grows tr (c, true)) as le.
  exact (proj1 (two_le _ _) le eq_refl).
Qed.

End Strip.

Print Assumptions strip_member.
Print Assumptions plays_are_runs.
Print Assumptions runs_are_plays.
Print Assumptions settling_costs.
Print Assumptions strip_ceiling.
Print Assumptions strip_attained.
Print Assumptions reach_ceiling.
Print Assumptions reach_attained.
Print Assumptions commit_merges_by_the_root.
Print Assumptions wipe_merges.
Print Assumptions free_keeps_apart.
Print Assumptions every_kept_reading_is_paid.
Print Assumptions once_kept.
