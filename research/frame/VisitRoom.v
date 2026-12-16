(* SCOPE NOTE: standalone proof scope. Claim T21, in the chapter's graph
   game. No assumption on the persistent price or on published results. *)
From Coq Require Import Arith List Lia.
Require Import ch22_toll.
Import ListNotations LastPenny.

(* prepared_hit leaves a spare slot. At the last height we can still
   reach, using the last slot. Only m < 2^7 is needed to climb. *)
Lemma visit_large h : 5 <= h <= 132 ->
  exists ms D, gplay (tpreds h) (h+3) [] ms 0 D /\ In 1 D.
Proof.
  intro H. set (m:=h-5).
  assert (E:h=5+m) by (unfold m;lia).
  assert (L:at_level h (5+m) 1) by (exists 0;simpl;lia).
  assert (B:tidy h []) by (split;[constructor|intros x []]).
  assert (F:clear_of (5+m) 1 []) by (intros x []).
  assert (base:level_clean h 5 (5+3) 595) by (apply (small_levels h 5);lia).
  assert (clean:forall i,5<=i<5+m -> level_clean h i (i+3+1) (big_T i)).
  { intros i Hi. replace (i+3+1) with (i+4) by lia.
    apply (tall_levels h 128);lia. }
  pose proof (spine_down h 5 3 big_T 595 base m clean 1 (h+3) [] L B F
    ltac:(simpl;lia)) as down.
  destruct (spine_board h 5 m 1 [] L B F) as (tid&len&chain).
  destruct (climb_free h 7 m 1 _ (h+3) ltac:(simpl;lia) chain tid ltac:(rewrite len; simpl length;lia))
    as (t&up).
  destruct (treach_trans _ _ _ _ _ _ _ down up [] (NoDup_nil _) (sameb_refl _))
    as (ms&D&play&_&same).
  exists ms,D. split;[exact play|]. apply same. apply in_or_app.
  destruct m;[right;simpl;auto|left;apply stops_root;simpl;lia].
Qed.

Definition stock h := if h <=? 4 then h+2 else h+3.

Theorem exact_visit h : 1 <= h <= 132 -> forall s,
  (exists ms D, gplay (tpreds h) s [] ms 0 D /\ In 1 D) <-> stock h <= s.
Proof.
  intros H s. split.
  - intros (ms&D&P&hit). unfold stock.
    pose proof (a_tree_takes_two_more_than_its_height h s ms 0 D ltac:(lia) P hit).
    destruct (h <=? 4) eqn:E;[lia|]. apply Nat.leb_gt in E.
    destruct (le_dec s (h+2)) as [le|gt];[|lia].
    pose proof (Crown.more_room _ _ _ _ _ _ _ le P) as Q.
    pose proof (LastPennyFloor.no_free_root_above_five h ltac:(lia) ms 0 D Q hit). lia.
  - intro bound.
    assert (run:exists ms D, gplay (tpreds h) (stock h) [] ms 0 D /\ In 1 D).
    { unfold stock. destruct (h <=? 4) eqn:E.
      - apply Nat.leb_le in E. apply SmallTreeBudgets.four_small_trees_need_no_marks;lia.
      - apply Nat.leb_gt in E. apply visit_large;lia. }
    destruct run as (ms&D&P&hit). exists ms,D. split;[|exact hit].
    exact (Crown.more_room _ _ _ _ _ _ _ bound P).
Qed.

Print Assumptions exact_visit.

Import LastPennyFloor.

Theorem descend h s ms w D :
  gplay (tpreds (S h)) (S s) [] ms w D -> In 1 D ->
  exists ns z Q, gplay (tpreds h) s [] ns z Q /\ In 1 Q /\ z <= w.
Proof.
  intros G hit. destruct (prefix_to_root _ _ _ _ _ _ G ltac:(simpl;tauto) hit)
    as (pre&rest&cost&B&E&P&bound&space&roots).
  destruct (last_branch_play _ _ _ _ _ _ P eq_refl roots)
    as (b&a&s0&C&tail&t&ns&z&Q&part&total&A&T&off&cover&sub&Z&rootQ).
  pose proof (single_budget b tail) as bill. rewrite (count_all _ _ _ _ _ _ T) in bill.
  replace (S s-1) with s in sub by lia. exists ns,z,Q.
  repeat split; auto; lia.
Qed.

Theorem with_marks h : 1 <= h -> exists ms w D,
  gplay (tpreds h) (h+2) [] ms w D /\ In 1 D.
Proof.
  intro pos. assert (h+2 <= 2^(S h)-1).
  { induction h as [|h ih];[lia|].
    destruct h;[simpl;lia|]. specialize (ih ltac:(lia)). rewrite Nat.pow_succ_r';lia. }
  destruct (FastConstruction.a_tree_meets_the_floor h (h+2) ltac:(lia))
    as (ms&w&D&play&hit&_). exists ms,w,D;auto.
Qed.

Print Assumptions descend.
Print Assumptions with_marks.
