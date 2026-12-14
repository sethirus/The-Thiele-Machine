(* The width test at a cut only counts old vertices still needed by
   unplaced jobs. A play may keep the other pennies until it needs them. *)
From Coq Require Import List Arith Lia Bool Cantor PArith.
Require Import ch22_toll.
Import ListNotations FastConstruction BoardFolding PyramidRoom.

Section Width.
Variable pred : nat -> list nat.
Variable sp : nat.

Definition live (past future : list nat) :=
  filter (fun u => existsb (fun v => existsb (Nat.eqb u) (pred v)) future) past.

Lemma live_iff u past future : In u (live past future) <->
  In u past /\ exists v, In v future /\ In u (pred v).
Proof.
  unfold live. rewrite filter_In, existsb_exists.
  split; intros [P [v [I J]]]; split; auto; exists v; split; auto.
  - apply existsb_exists in J. destruct J as (w & W & E).
    apply Nat.eqb_eq in E. now subst.
  - apply existsb_exists. exists u. now rewrite Nat.eqb_refl.
Qed.

(* past lists previously placed nodes in reverse order. *)
Inductive ordered : list nat -> list nat -> nat -> Prop :=
| last past goal : pred goal <> [] ->
    (forall u, In u (pred goal) -> covered pred past u) ->
    length (live past [goal]) < sp -> ordered past [goal] goal
| before past v vs goal : pred v <> [] ->
    (forall u, In u (pred v) -> covered pred past u) ->
    length (live past (v::vs)) < sp ->
    ordered (v::past) vs goal -> ordered past (v::vs) goal.

Lemma ready_at past v vs :
  (forall u, In u (pred v) -> covered pred past u) ->
  forall u, In u (pred v) -> covered pred (live past (v::vs)) u.
Proof.
  intros H u I. destruct (H u I); [now left|right].
  apply live_iff. split; auto. exists v. split; [now left|assumption].
Qed.

Lemma order_plan past vs goal : ordered past vs goal ->
  plan pred sp (live past vs) vs [goal].
Proof.
  induction 1 as [past goal P R L|past v vs goal P R L H IH].
  - eapply put with (B:=[goal]); eauto using ready_at, done.
    intros x [E|[]]; now left.
  - eapply put; [exact L|exact P|apply ready_at; auto| |exact IH].
    intros x I. apply live_iff in I. destruct I as [[E|I] [w [W J]]].
    + now left.
    + right. apply live_iff. split; auto. exists w. split; [now right|assumption].
Qed.

Theorem live_budget vs goal : NoDup vs -> ordered [] vs goal -> sp <= length vs ->
  exists ms M D, gplay pred sp [] ms M D /\ In goal D /\ length ms=2*length vs-sp.
Proof.
  intros N O L. eapply fastest; [exact N|exact (order_plan _ _ _ O)|now left|exact L].
Qed.
End Width.

(* Coordinates are measured back from the goal. Inside the last triangle
   the only new free moves are lifts along its bottom diagonal. *)
Definition keep h v :=
  match v with 0 => false | S z => let '(d,i) := Cantor.of_nat z in
    (i <=? d) && (d <=? h)
  end.

Lemma kept h d i : i <= d -> d <= h -> keep h (cell d i) = true.
Proof.
  intros A B. unfold cell. cbn [keep]. rewrite Cantor.cancel_of_to.
  now apply andb_true_iff; split; apply Nat.leb_le.
Qed.

Lemma vertex h v : keep h v = true -> triangle h v <> [].
Proof.
  destruct v as [|z]; [discriminate|]. cbn [keep triangle].
  destruct (Cantor.of_nat z) as [d i]. intro K. rewrite K.
  destruct (d <? h); discriminate.
Qed.

Lemma transfer h v C : keep h v = true ->
  (forall u, In u (square (S h) v) -> covered (square (S h)) C u) ->
  forall u, In u (triangle h v) -> covered (triangle h) (filter (keep h) C) u.
Proof.
  destruct v as [|z]; [discriminate|]. cbn [keep triangle square].
  destruct (Cantor.of_nat z) as [d i]. intros K H u. rewrite K.
  apply andb_true_iff in K as [I D]. apply Nat.leb_le in I,D.
  destruct (Nat.ltb_spec d h) as [L|L].
  - assert (E : forall a b, a<b -> (a <? b)=true) by (intros; now apply Nat.ltb_lt).
    rewrite (proj2 (Nat.leb_le i d) I), !E in H by lia.
    intro J. specialize (H u J).
    right. apply filter_In. split.
    + destruct H as [F|F]; [|exact F].
      destruct J as [<-|[<-|[]]]; exfalso; apply square_stored in F; lia.
    + destruct J as [<-|[<-|[]]]; apply kept; lia.
  - intros [<-|[]]. left. reflexivity.
Qed.

Lemma pay_or_lift pred sp C v : In v C ->
  exists m w, gmstep pred sp C m (del v C) w /\ w<=1.
Proof.
  intro I. destruct (CountedPlays.ready pred C v) eqn:R.
  - exists (Unplace v),0. split; [constructor; [assumption|apply CountedPlays.ready_iff; auto]|lia].
  - exists (Merge v),1. split; [constructor; [assumption|]|lia].
    unfold CountedPlays.ready in R. apply Bool.not_true_iff_false in R.
    induction (pred v) as [|u us IH]; [contradiction|].
    cbn [forallb] in R. destruct (pred u) eqn:E.
    + destruct (IH R) as [w [J D]]. exists w. split; [now right|auto].
    + destruct (memb u C) eqn:M.
      * destruct (IH R) as [w [J D]]. exists w. split; [now right|auto].
      * exists u. split; [now left|]. intros [A|A]; [congruence|].
        apply memb_spec in A. congruence.
Qed.

Theorem restrict_square h sp C ms M D : gplay (square (S h)) sp C ms M D ->
  exists ns W, gplay (triangle h) sp (filter (keep h) C) ns W (filter (keep h) D) /\
    length ns <= length ms /\ W<=M.
Proof.
  induction 1 as [C|C m B w ms M D G P [ns [W [Q [A L]]]]].
  - exists [],0. split; [constructor|auto].
  - destruct G as [C v N F ready room|C v V ready|C v V missing].
    + cbn [filter] in Q. destruct (keep h v) eqn:K.
      * exists (Place v::ns),(0+W). split; [|simpl; lia].
        econstructor; [|exact Q]. constructor.
        -- apply vertex; auto.
        -- intro I. apply filter_In in I. tauto.
        -- now apply transfer.
        -- pose proof (filter_length_le (keep h) C). lia.
      * exists ns,W. split; [assumption|simpl; lia].
    + fold (ConfinedPlay.branch_board (keep h)) in Q.
      rewrite ConfinedPlay.filtered_del in Q. destruct (keep h v) eqn:K.
      * exists (Unplace v::ns),(0+W). split; [|simpl; lia].
        econstructor; [|exact Q]. constructor; [apply filter_In; auto|now apply transfer].
      * exists ns,W. split; [assumption|simpl; lia].
    + fold (ConfinedPlay.branch_board (keep h)) in Q.
      rewrite ConfinedPlay.filtered_del in Q. destruct (keep h v) eqn:K.
      * destruct (pay_or_lift (triangle h) sp (filter (keep h) C) v
          (proj2 (filter_In _ _ _) (conj V K))) as (m & w & G & B).
        exists (m::ns),(w+W). split; [econstructor; eauto|simpl; lia].
      * exists ns,W. split; [assumption|simpl; lia].
Qed.

(* Check that the timing theorem counts the moves of this very walk,
   with its own change points and room. *)
Require ch22_tree_walk ch22_tree_clock_growth.
Module Walk := ch22_tree_walk.TreeWalk.
Module Time := ch22_tree_clock_growth.TreeClockGrowth.

Theorem clock_bridge h : length (Walk.clean h 1%positive) = Time.clock h /\
  Time.jumps h = Walk.jumps h /\
  h <= threshold (Time.jumps h) /\
  (forall d, h <= threshold d -> Time.jumps h <= d).
Proof.
  rewrite Walk.tree_walk_length.
  change (Walk.clock h = Walk.clock h /\ Walk.jumps h = Walk.jumps h /\
    h <= Walk.threshold (Walk.jumps h) /\
    (forall d, h <= Walk.threshold d -> Walk.jumps h <= d)).
  split; [reflexivity|]. split; [reflexivity|apply Walk.jumps_is_least].
Qed.

Theorem root_in_quadratic_time h :
  exists ms, gplay (tpreds h) (h + Walk.jumps h + 1) [] ms 0 [1] /\
    length ms <= (2^(h+1)-1)^2.
Proof.
  replace (h + Walk.jumps h + 1) with (h + S (Walk.jumps h)) by lia.
  apply a_tree_in_its_threshold_room_takes_at_most_its_size_squared.
  exact (proj1 (Walk.jumps_is_least h)).
Qed.

Theorem through_133 h : h<=133 ->
  100 * length (Walk.clean h 1%positive) < 329 * 3^h.
Proof.
  intro L. rewrite (proj1 (clock_bridge h)).
  apply Time.clock_below_329_through_133. exact L.
Qed.
