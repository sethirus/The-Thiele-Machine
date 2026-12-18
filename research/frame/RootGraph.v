(* The penny game on any dependency graph, as a Thiele machine.

   ch22_toll.v plays the game on a graph given by predecessor lists
   ([gmstep], [gplay]).  A source is held for nothing and never stored.  A
   penny goes down on a node whose predecessors are all covered, comes up
   free while they are covered, and comes up for one mark when one of them
   is not.  The strip and the complete binary trees are two such graphs.

   Here the game becomes one machine for every graph.  A state is a board,
   kept as an increasing list, with a record that is open or kept.  Placing
   on v and lifting from v with the predecessors covered are one
   instruction, a flip of v.  A move the game does not allow leaves the
   state alone.  Commit copies the answer at [target] into the record.  A
   marked removal costs one, Commit costs one and a flip costs nothing.
   The reading is the record.

     graph_member         a member whenever some play covers the target.
     gplays_are_runs      every play is a run with the same bill, on boards
                          with the same pennies.
     gruns_are_plays      every run is a play whose bill is at most the
                          run's total price.
     gsettling_costs      the kernel's floor on this machine.
     floor_transfers      a floor on the marks of every play that covers a
                          node is a floor on the total price of every run
                          that covers it.
     settle_floor_transfers
                          and the total price of a run that ends with the
                          record kept is at least that floor for the target
                          plus one, the toll for the record.
     settle_run           a play that covers the target with w marks gives a
                          run that keeps the record for total price w + 1.
     gcommit_merges_by_the_root, gwipe_merges
                          the two priced moves send two states to one.
     gfree_keeps_apart    a flip sends no two good boards to one, on a
                          graph in which no node is its own predecessor.
     gevery_kept_reading_is_paid
                          on such a graph, for any reading of the whole
                          state that never falls, a move that raises it at
                          a good board has price at least one.  The flips
                          are ruled out by Root.no_return.
     run_good             the boards a run reaches from a good board are
                          good. *)
From Coq Require Import List Arith Lia Bool PeanoNat.
From Coq Require Import Sorting.Sorted.
Require Import ch22_toll ch22_settle.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Root.
Import ListNotations.

Section Graph.
Variable preds : nat -> list nat.
Variables (sp target : nat).

Definition sourceb (u : nat) : bool :=
  match preds u with [] => true | _ :: _ => false end.
Definition coveredb (C : list nat) (u : nat) : bool := sourceb u || memb u C.
Definition readyb (C : list nat) (v : nat) : bool := forallb (coveredb C) (preds v).

Definition g_place (v : nat) (C : list nat) : bool :=
  negb (sourceb v) && negb (memb v C) && readyb C v && (length C <? sp).
Definition g_lift (v : nat) (C : list nat) : bool := memb v C && readyb C v.
Definition g_wipe (v : nat) (C : list nat) : bool := memb v C && negb (readyb C v).

Definition gflip (v : nat) (C : list nat) : list nat :=
  if g_place v C then ins v C else if g_lift v C then del v C else C.

Definition gboard (C : list nat) (m : move) : list nat :=
  match m with
  | Place v | Unplace v => gflip v C
  | Merge v => if g_wipe v C then del v C else C
  end.

Definition graph_step (s : list nat * bool) (x : xmove) : list nat * bool :=
  match x with
  | Pebble m => (gboard (fst s) m, snd s)
  | Commit => commit_map target s
  end.

Definition graph_cost (x : xmove) : nat :=
  match x with
  | Pebble (Merge _) => 1
  | Pebble _ => 0
  | Commit => 1
  end.

Definition graph : AxSys bool two_pre :=
  mk_axsys bool two_pre (list nat * bool) xmove graph_step graph_cost snd.

Definition graph_start (s : list nat * bool) : Prop := s = ([], false).

(* The tests say what the game's side conditions say. *)
Lemma sourceb_spec u : sourceb u = true <-> preds u = [].
Proof. unfold sourceb. destruct (preds u); split; intro h; congruence. Qed.

Lemma sourceb_false u : sourceb u = false <-> preds u <> [].
Proof. unfold sourceb. destruct (preds u); split; intro h; congruence. Qed.

Lemma coveredb_spec C u : coveredb C u = true <-> covered preds C u.
Proof.
  unfold coveredb, covered. rewrite orb_true_iff, sourceb_spec, memb_spec. reflexivity.
Qed.

Lemma readyb_spec C v :
  readyb C v = true <-> forall u, In u (preds v) -> covered preds C u.
Proof.
  unfold readyb. rewrite forallb_forall. split; intros h u hu.
  - apply (proj1 (coveredb_spec C u)), h, hu.
  - apply (proj2 (coveredb_spec C u)), h, hu.
Qed.

Lemma readyb_false C v :
  readyb C v = false <-> exists u, In u (preds v) /\ ~ covered preds C u.
Proof.
  unfold readyb. split.
  - induction (preds v) as [|a l IH]; simpl; [discriminate|].
    intro h. apply andb_false_iff in h. destruct h as [h|h].
    + exists a. split; [left; reflexivity|].
      intro c. apply coveredb_spec in c. congruence.
    + destruct (IH h) as (u & hu & nc). exists u. split; [right; exact hu | exact nc].
  - intros (u & hu & nc).
    destruct (forallb (coveredb C) (preds v)) eqn:e; [|reflexivity].
    exfalso. apply nc, coveredb_spec. exact (proj1 (forallb_forall _ _) e u hu).
Qed.

Lemma g_place_spec v C : g_place v C = true <->
  preds v <> [] /\ ~ In v C /\ (forall u, In u (preds v) -> covered preds C u) /\
  length C < sp.
Proof.
  unfold g_place.
  rewrite !andb_true_iff, !negb_true_iff, sourceb_false, memb_false, readyb_spec, Nat.ltb_lt.
  tauto.
Qed.

Lemma g_lift_spec v C : g_lift v C = true <->
  In v C /\ forall u, In u (preds v) -> covered preds C u.
Proof. unfold g_lift. rewrite andb_true_iff, memb_spec, readyb_spec. reflexivity. Qed.

Lemma g_wipe_spec v C : g_wipe v C = true <->
  In v C /\ exists u, In u (preds v) /\ ~ covered preds C u.
Proof.
  unfold g_wipe. rewrite andb_true_iff, negb_true_iff, memb_spec, readyb_false. reflexivity.
Qed.

Lemma gcommit_in C r : In target C -> commit_map target (C, r) = (C, true).
Proof.
  intro hin. unfold commit_map. simpl.
  assert (e : existsb (Nat.eqb target) C = true).
  { apply existsb_exists. exists target. split; [exact hin | apply Nat.eqb_refl]. }
  rewrite e. reflexivity.
Qed.

Lemma commit_board s : fst (commit_map target s) = fst s.
Proof. unfold commit_map. destruct (existsb (Nat.eqb target) (fst s)); reflexivity. Qed.

Lemma commit_record s : snd (commit_map target s) = true \/ commit_map target s = s.
Proof.
  unfold commit_map. destruct (existsb (Nat.eqb target) (fst s));
    [left | right]; reflexivity.
Qed.

(* A board of the game and a board of the machine with the same pennies. *)
Definition same (C D : list nat) : Prop :=
  NoDup C /\ StronglySorted lt D /\ forall x, In x C <-> In x D.

Lemma sorted_nodup D : StronglySorted lt D -> NoDup D.
Proof.
  intro h. induction h as [|a l _ IH all]; constructor; [|exact IH].
  intro hin. rewrite Forall_forall in all. specialize (all _ hin). lia.
Qed.

Lemma same_nil : same [] [].
Proof. split; [constructor|]. split; [constructor | reflexivity]. Qed.

Lemma same_length C D : same C D -> length C = length D.
Proof.
  intros (nd & srt & mem). apply Nat.le_antisymm.
  - apply NoDup_incl_length; [exact nd|]. intros x hx. apply mem, hx.
  - apply NoDup_incl_length; [apply sorted_nodup, srt|]. intros x hx. apply mem, hx.
Qed.

Lemma same_covered C D u : same C D -> (covered preds C u <-> covered preds D u).
Proof. intros (_ & _ & mem). unfold covered. rewrite (mem u). reflexivity. Qed.

Lemma same_ins C D v : same C D -> ~ In v C -> same (v :: C) (ins v D).
Proof.
  intros (nd & srt & mem) nin. split; [constructor; assumption|].
  split; [apply sorted_ins, srt|].
  intro x. rewrite in_ins. simpl. rewrite (mem x).
  split; intros [e|e]; [left; symmetry; exact e | right; exact e
                       | left; symmetry; exact e | right; exact e].
Qed.

Lemma same_del C D v : same C D -> same (del v C) (del v D).
Proof.
  intros (nd & srt & mem). split; [unfold del; apply NoDup_filter, nd|].
  split; [apply sorted_del, srt|].
  intro x. rewrite !in_del, (mem x). reflexivity.
Qed.

(* The game's moves are the machine's moves. *)
Lemma gmstep_board C m C1 w D : gmstep preds sp C m C1 w -> same C D ->
  same C1 (gboard D m) /\ graph_cost (Pebble m) = w.
Proof.
  intros h S. pose proof S as (nd & srt & mem).
  destruct h as [C v ns nin rdy len|C v i rdy|C v i (u & hu & nc)]; simpl.
  - assert (yes : g_place v D = true).
    { apply g_place_spec. split; [exact ns|]. split; [intro hd; apply nin, mem, hd|].
      split; [intros u hu; apply (proj1 (same_covered C D u S)), rdy, hu|].
      rewrite <- (same_length C D S). exact len. }
    unfold gflip. rewrite yes. split; [apply same_ins; assumption | reflexivity].
  - assert (no : g_place v D = false).
    { destruct (g_place v D) eqn:e; [|reflexivity]. apply g_place_spec in e.
      exfalso. apply (proj1 (proj2 e)), mem, i. }
    assert (yes : g_lift v D = true).
    { apply g_lift_spec. split; [apply mem, i|].
      intros u hu. apply (proj1 (same_covered C D u S)), rdy, hu. }
    unfold gflip. rewrite no, yes. split; [apply same_del, S | reflexivity].
  - assert (yes : g_wipe v D = true).
    { apply g_wipe_spec. split; [apply mem, i|]. exists u. split; [exact hu|].
      intro c. apply nc, (proj2 (same_covered C D u S)), c. }
    rewrite yes. split; [apply same_del, S | reflexivity].
Qed.

Lemma board_gmstep C D m : same C D -> gboard D m = D \/
  exists m' w C1, gmstep preds sp C m' C1 w /\ same C1 (gboard D m) /\
                  w <= graph_cost (Pebble m).
Proof.
  intro S. pose proof S as (nd & srt & mem).
  assert (flips : forall v, gflip v D = D \/
            exists m' w C1, gmstep preds sp C m' C1 w /\ same C1 (gflip v D) /\ w <= 0).
  { intro v. unfold gflip. destruct (g_place v D) eqn:e1.
    - right. apply g_place_spec in e1. destruct e1 as (ns & nin & rdy & len).
      assert (out : ~ In v C) by (intro hc; apply nin, mem, hc).
      exists (Place v), 0, (v :: C). split; [|split; [apply same_ins; assumption | lia]].
      apply gmstep_place; [exact ns | exact out | |].
      + intros u hu. apply (proj2 (same_covered C D u S)), rdy, hu.
      + rewrite (same_length C D S). exact len.
    - destruct (g_lift v D) eqn:e2; [|left; reflexivity].
      right. apply g_lift_spec in e2. destruct e2 as (i & rdy).
      exists (Unplace v), 0, (del v C). split; [|split; [apply same_del, S | lia]].
      apply gmstep_unplace; [apply mem, i|].
      intros u hu. apply (proj2 (same_covered C D u S)), rdy, hu. }
  destruct m as [v|v|v]; simpl; try apply flips.
  destruct (g_wipe v D) eqn:e; [|left; reflexivity].
  right. apply g_wipe_spec in e. destruct e as (i & u & hu & nc).
  exists (Merge v), 1, (del v C). split; [|split; [apply same_del, S | lia]].
  apply gmstep_merge; [apply mem, i|]. exists u. split; [exact hu|].
  intro c. apply nc, (proj1 (same_covered C D u S)), c.
Qed.

Theorem gplays_are_runs C ms w C' : gplay preds sp C ms w C' -> forall D r, same C D ->
  exists D', ax_run (X:=graph) (map Pebble ms) (D, r) = (D', r) /\ same C' D' /\
             ax_total (X:=graph) (map Pebble ms) = w.
Proof.
  intro h. induction h as [C|C m C1 w ms M C2 hm _ IH]; intros D r S.
  - exists D. split; [reflexivity|]. split; [exact S | reflexivity].
  - destruct (gmstep_board C m C1 w D hm S) as [S1 price].
    destruct (IH (gboard D m) r S1) as (D' & run & S' & bill).
    exists D'. simpl map.
    change (ax_run (X:=graph) (map Pebble ms) (gboard D m, r) = (D', r) /\ same C2 D' /\
            graph_cost (Pebble m) + ax_total (X:=graph) (map Pebble ms) = w + M).
    rewrite run, price, bill. split; [reflexivity|]. split; [exact S' | reflexivity].
Qed.

Theorem gruns_are_plays tr : forall C D r D2 r2, same C D ->
  ax_run (X:=graph) tr (D, r) = (D2, r2) ->
  exists ms w C2, gplay preds sp C ms w C2 /\ same C2 D2 /\
                  w <= ax_total (X:=graph) tr.
Proof.
  induction tr as [|x tr IH]; intros C D r D2 r2 S run.
  - simpl in run. injection run as <- <-. exists [], 0, C.
    split; [constructor|]. split; [exact S | simpl; lia].
  - destruct x as [m|].
    + change (ax_run (X:=graph) tr (gboard D m, r) = (D2, r2)) in run.
      change (ax_total (X:=graph) (Pebble m :: tr))
        with (graph_cost (Pebble m) + ax_total (X:=graph) tr).
      destruct (board_gmstep C D m S) as [idle|(m' & w & C1 & hm & S1 & le)].
      * rewrite idle in run. destruct (IH _ _ _ _ _ S run) as (ms & B & C2 & pl & S2 & bound).
        exists ms, B, C2. split; [exact pl|]. split; [exact S2 | lia].
      * destruct (IH _ _ _ _ _ S1 run) as (ms & B & C2 & pl & S2 & bound).
        exists (m' :: ms), (w + B), C2.
        split; [econstructor; eassumption|]. split; [exact S2 | lia].
    + change (ax_run (X:=graph) tr (commit_map target (D, r)) = (D2, r2)) in run.
      change (ax_total (X:=graph) (Commit :: tr)) with (1 + ax_total (X:=graph) tr).
      destruct (commit_map target (D, r)) as [D0 r0] eqn:e.
      pose proof (commit_board (D, r)) as keep. rewrite e in keep. simpl in keep. subst D0.
      destruct (IH _ _ _ _ _ S run) as (ms & B & C2 & pl & S2 & bound).
      exists ms, B, C2. split; [exact pl|]. split; [exact S2 | lia].
Qed.

(* Membership. *)
Lemma graph_toll : ax_a2 (X:=graph).
Proof.
  intros [c r] x ex. destruct x as [m|]; [|simpl; lia].
  exfalso. apply ex. simpl. apply bp_le_refl.
Qed.

Lemma graph_grows : ax_grows (X:=graph).
Proof.
  intros [c r] x. destruct x as [m|]; simpl; [apply bp_le_refl|].
  unfold commit_map. simpl. destruct (existsb (Nat.eqb target) c); simpl.
  - apply two_le. auto.
  - apply bp_le_refl.
Qed.

Lemma kept_not_below_open : ~ bp_le two_pre true false.
Proof. intro le. pose proof (proj1 (two_le _ _) le eq_refl). discriminate. Qed.

Theorem graph_member :
  (exists ms w C, gplay preds sp [] ms w C /\ In target C) ->
  ax_thiele graph graph_start.
Proof.
  intros (ms & w & C & pl & here).
  split; [exact graph_toll|]. split; [exact graph_grows|].
  destruct (gplays_are_runs _ _ _ _ pl [] false same_nil) as (D & run & S & _).
  exists ([], false), (map Pebble ms ++ [Commit]). split; [reflexivity|].
  rewrite ax_run_app, run.
  change (~ bp_le two_pre (snd (commit_map target (D, false))) false).
  rewrite (gcommit_in D false (proj1 (proj2 (proj2 S) target) here)).
  exact kept_not_below_open.
Qed.

Theorem gsettling_costs tr c c2 :
  ax_run (X:=graph) tr (c, false) = (c2, true) -> ax_total (X:=graph) tr >= 1.
Proof.
  intro run.
  apply (proj2 (@ax_floor_iff_a2 bool two_pre graph) graph_toll tr (c, false)).
  rewrite run. exact kept_not_below_open.
Qed.

(* Any floor proved for the game's plays holds for the machine's runs. *)
Theorem floor_transfers (node b : nat) :
  (forall ms w C, gplay preds sp [] ms w C -> In node C -> b <= w) ->
  forall tr D r, ax_run (X:=graph) tr ([], false) = (D, r) -> In node D ->
    b <= ax_total (X:=graph) tr.
Proof.
  intros floor tr D r run here.
  destruct (gruns_are_plays tr [] [] false D r same_nil run) as (ms & w & C & pl & S & le).
  pose proof (floor ms w C pl (proj2 (proj2 (proj2 S) node) here)). lia.
Qed.

(* Settling the answer: the toll for the record and the game's marks. *)
Lemma gplay_snoc C ms w C1 m w1 C2 : gplay preds sp C ms w C1 ->
  gmstep preds sp C1 m C2 w1 -> gplay preds sp C (ms ++ [m]) (w + w1) C2.
Proof.
  intros h last. induction h as [C|C m0 C0 w0 ms M C1 hm _ IH]; simpl.
  - replace w1 with (w1 + 0) by lia. econstructor; [exact last | constructor].
  - replace (w0 + M + w1) with (w0 + (M + w1)) by lia.
    econstructor; [exact hm | exact (IH last)].
Qed.

Lemma settle_floor_from b :
  (forall ms w C, gplay preds sp [] ms w C -> In target C -> b <= w) ->
  forall tr ms0 w0 C D D2, gplay preds sp [] ms0 w0 C -> same C D ->
    ax_run (X:=graph) tr (D, false) = (D2, true) ->
    b + 1 <= w0 + ax_total (X:=graph) tr.
Proof.
  intros floor tr. induction tr as [|x tr IH]; intros ms0 w0 C D D2 pl S run.
  - simpl in run. discriminate run.
  - destruct x as [m|].
    + change (ax_run (X:=graph) tr (gboard D m, false) = (D2, true)) in run.
      change (ax_total (X:=graph) (Pebble m :: tr))
        with (graph_cost (Pebble m) + ax_total (X:=graph) tr).
      destruct (board_gmstep C D m S) as [idle|(m' & w & C1 & hm & S1 & le)].
      * rewrite idle in run. pose proof (IH _ _ _ _ _ pl S run). lia.
      * pose proof (IH _ _ _ _ _ (gplay_snoc _ _ _ _ _ _ _ pl hm) S1 run). lia.
    + change (ax_run (X:=graph) tr (commit_map target (D, false)) = (D2, true)) in run.
      change (ax_total (X:=graph) (Commit :: tr)) with (1 + ax_total (X:=graph) tr).
      destruct (existsb (Nat.eqb target) D) eqn:e.
      * assert (hin : In target D).
        { apply existsb_exists in e. destruct e as (y & hy & ey).
          apply Nat.eqb_eq in ey. subst y. exact hy. }
        pose proof (floor ms0 w0 C pl (proj2 (proj2 (proj2 S) target) hin)). lia.
      * assert (stay : commit_map target (D, false) = (D, false)).
        { unfold commit_map. simpl. rewrite e. reflexivity. }
        rewrite stay in run. pose proof (IH _ _ _ _ _ pl S run). lia.
Qed.

Theorem settle_floor_transfers b :
  (forall ms w C, gplay preds sp [] ms w C -> In target C -> b <= w) ->
  forall tr D, ax_run (X:=graph) tr ([], false) = (D, true) ->
    b + 1 <= ax_total (X:=graph) tr.
Proof.
  intros floor tr D run.
  exact (settle_floor_from b floor tr [] 0 [] [] D (gplay_nil preds sp []) same_nil run).
Qed.

Theorem settle_run ms w C : gplay preds sp [] ms w C -> In target C ->
  exists D, ax_run (X:=graph) (map Pebble ms ++ [Commit]) ([], false) = (D, true) /\
            ax_total (X:=graph) (map Pebble ms ++ [Commit]) = w + 1.
Proof.
  intros pl here.
  destruct (gplays_are_runs _ _ _ _ pl [] false same_nil) as (D & run & S & bill).
  exists D. rewrite ax_run_app, ax_total_app, run, bill. split; [|reflexivity].
  change (commit_map target (D, false) = (D, true)).
  exact (gcommit_in D false (proj1 (proj2 (proj2 S) target) here)).
Qed.

(* Where the priced moves merge. *)
Theorem gcommit_merges_by_the_root c : In target c ->
  ~ Root.keeps_apart graph [(c, false); (c, true)] Commit.
Proof.
  intro hin.
  apply (Root.raise_merges graph [(c, false); (c, true)] (c, false) Commit graph_grows).
  - constructor; [simpl; intros [e|[]]; discriminate|].
    constructor; [simpl; tauto | constructor].
  - intros s [<-|[<-|[]]]; simpl; rewrite (gcommit_in c _ hin); right; left; reflexivity.
  - left. reflexivity.
  - unfold ax_exits. simpl. rewrite (gcommit_in c false hin). exact kept_not_below_open.
Qed.

Theorem gwipe_merges v C : In v C ->
  (exists u, In u (preds v) /\ ~ covered preds C u) ->
  C <> del v C /\ gboard C (Merge v) = gboard (del v C) (Merge v).
Proof.
  intros i gap. split.
  - intro e. rewrite e in i. apply in_del in i. tauto.
  - simpl. rewrite (proj2 (g_wipe_spec v C)) by tauto.
    assert (no : g_wipe v (del v C) = false).
    { destruct (g_wipe v (del v C)) eqn:e; [|reflexivity].
      apply g_wipe_spec in e. destruct e as (h & _). apply in_del in h. tauto. }
    rewrite no. reflexivity.
Qed.

(* Good boards: increasing, no source stored, within the room. *)
Definition ggood (D : list nat) : Prop :=
  StronglySorted lt D /\ (forall x, In x D -> preds x <> []) /\ length D <= sp.

Lemma ggood_nil : ggood [].
Proof. split; [constructor|]. split; [intros x []|simpl; lia]. Qed.

Lemma gboard_good D m : ggood D -> ggood (gboard D m).
Proof.
  intros (srt & ns & len).
  assert (lifted : forall v, In v D -> ggood (del v D)).
  { intros v i. split; [apply sorted_del, srt|]. split.
    - intros x hx. apply in_del in hx. apply ns. tauto.
    - pose proof (length_del v D srt i). lia. }
  assert (flips : forall v, ggood (gflip v D)).
  { intro v. unfold gflip. destruct (g_place v D) eqn:e1.
    - apply g_place_spec in e1. destruct e1 as (nsv & nin & _ & room).
      split; [apply sorted_ins, srt|]. split.
      + intros x hx. apply in_ins in hx. destruct hx as [->|hx]; [exact nsv | apply ns, hx].
      + rewrite (length_ins v D nin). lia.
    - destruct (g_lift v D) eqn:e2.
      + apply g_lift_spec in e2. apply lifted. tauto.
      + split; [exact srt|]. split; assumption. }
  destruct m as [v|v|v]; simpl; try apply flips.
  destruct (g_wipe v D) eqn:e.
  - apply g_wipe_spec in e. apply lifted. tauto.
  - split; [exact srt|]. split; assumption.
Qed.

Theorem run_good tr : forall D r, ggood D -> ggood (fst (ax_run (X:=graph) tr (D, r))).
Proof.
  induction tr as [|x tr IH]; intros D r g; [exact g|].
  destruct x as [m|].
  - change (ggood (fst (ax_run (X:=graph) tr (gboard D m, r)))).
    apply IH, gboard_good, g.
  - change (ggood (fst (ax_run (X:=graph) tr (commit_map target (D, r))))).
    destruct (commit_map target (D, r)) as [D0 r0] eqn:e.
    pose proof (commit_board (D, r)) as keep. rewrite e in keep. simpl in keep. subst D0.
    apply IH, g.
Qed.

(* A flip is its own undoing when no node is its own predecessor. *)
Definition loop_free : Prop := forall v, ~ In v (preds v).

Lemma gflip_twice v D : loop_free -> ggood D -> gflip v (gflip v D) = D.
Proof.
  intros nl (srt & ns & len). unfold gflip at 2. destruct (g_place v D) eqn:e1.
  - apply g_place_spec in e1. destruct e1 as (nsv & nin & rdy & room). unfold gflip.
    assert (no : g_place v (ins v D) = false).
    { destruct (g_place v (ins v D)) eqn:e; [|reflexivity].
      apply g_place_spec in e. exfalso. apply (proj1 (proj2 e)).
      apply in_ins. left. reflexivity. }
    assert (yes : g_lift v (ins v D) = true).
    { apply g_lift_spec. split; [apply in_ins; left; reflexivity|].
      intros u hu. destruct (rdy u hu) as [s|h]; [left; exact s|].
      right. apply in_ins. right. exact h. }
    rewrite no, yes. apply del_ins. exact nin.
  - destruct (g_lift v D) eqn:e2.
    + apply g_lift_spec in e2. destruct e2 as (i & rdy). unfold gflip.
      assert (yes : g_place v (del v D) = true).
      { apply g_place_spec. split; [apply ns, i|]. split.
        - intro h. apply in_del in h. tauto.
        - split.
          + intros u hu. destruct (rdy u hu) as [s|h]; [left; exact s|].
            right. apply in_del. split; [exact h|].
            intro e. subst u. exact (nl v hu).
          + pose proof (length_del v D srt i). lia. }
      rewrite yes. apply ins_del; assumption.
    + unfold gflip. rewrite e1, e2. reflexivity.
Qed.

Theorem gfree_move_undone D m : loop_free -> ggood D -> graph_cost (Pebble m) = 0 ->
  gboard (gboard D m) m = D.
Proof.
  intros nl g free. destruct m as [v|v|v]; simpl in *; try discriminate;
    apply gflip_twice; assumption.
Qed.

Theorem gfree_keeps_apart D D' m : loop_free -> ggood D -> ggood D' ->
  graph_cost (Pebble m) = 0 -> gboard D m = gboard D' m -> D = D'.
Proof.
  intros nl g g' free e.
  rewrite <- (gfree_move_undone D m nl g free), e. apply gfree_move_undone; assumption.
Qed.

(* Any reading of the whole state that never falls. *)
Section AnyReading.
Variables (A : Type) (Q : BPre A) (rho : list nat * bool -> A).

Definition greread : AxSys A Q :=
  mk_axsys A Q (list nat * bool) xmove graph_step graph_cost rho.

Theorem gevery_kept_reading_is_paid : loop_free -> ax_grows (X:=greread) ->
  forall D r x, ggood D -> ax_exits (X:=greread) (D, r) x -> graph_cost x >= 1.
Proof.
  intros nl grows D r x g ex.
  destruct (graph_cost x) eqn:free; [|lia]. exfalso.
  destruct x as [m|]; [|discriminate].
  apply (Root.no_return greread (D, r) [Pebble m] [Pebble m] grows ex).
  simpl. rewrite (gfree_move_undone D m nl g free). reflexivity.
Qed.

End AnyReading.

End Graph.

Print Assumptions graph_member.
Print Assumptions gplays_are_runs.
Print Assumptions gruns_are_plays.
Print Assumptions gsettling_costs.
Print Assumptions floor_transfers.
Print Assumptions settle_floor_transfers.
Print Assumptions settle_run.
Print Assumptions gcommit_merges_by_the_root.
Print Assumptions gwipe_merges.
Print Assumptions run_good.
Print Assumptions gfree_keeps_apart.
Print Assumptions gevery_kept_reading_is_paid.
