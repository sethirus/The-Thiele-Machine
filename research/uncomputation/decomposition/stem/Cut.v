(** Preserve the relation to the actual child board. A cheaper unrelated
    play would not support the subsequent moves on the stem. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch22_toll.
Import ListNotations RelativeBranch ReservedBranch ConfinedPlay LastPennyFloor TwoGuards.

Theorem child_origin h prefix t B : 5<=h ->
 gplay (tpreds (S h)) (S h+2) [] prefix t B ->
 length B<S h+2 -> (forall b,In (root b) B) ->
 exists b ns marks Q, gplay (tpreds h) (h+2) [] ns marks Q /\
   In 1 Q /\ length Q<h+2 /\ BoardFolding.image (rename b) (filter (inside b) B) Q /\
   marks<=t /\ (6<=h -> marks<t) /\
   exists pre C a tail w, prefix=pre++tail /\
     gplay (tpreds (S h)) (S h+2) [] pre a C /\ occ b C=false /\
     gplay (tpreds (S h)) (S h+2) C tail w B /\
     throughout (occ (negb b)) C tail /\
     marks<=branch_marks (inside b) tail /\
     (6<=h -> branch_marks (inside b) tail < t).
Proof.
 intros highEnough P slot roots.
 assert (bothEnd:both B=true) by (apply andb_true_iff;split;apply occ_root,roots).
 destruct (split_at_empty _ _ _ _ _ _ P eq_refl bothEnd) as
  (b&pre&s&C&m&next&a&tail&z&E&sum&start&empty&move&suffix&other&kept).
 assert (run:gplay (tpreds (S h)) (S h+2) C (m::tail) (a+z) B) by (econstructor;eassumption).
 destruct (extract _ _ _ _ _ _ b 1 run (reserve_if _ _ _ _ _ other (opposite_reserves b)))
   as (ns&marks&Q&sub&low&img).
 rewrite (filtered_empty _ _ empty) in sub;cbn [map nodup] in sub.
 replace (S h+2-1) with (h+2) in sub by lia.
 assert (sizeQ:length Q <= length (filter (inside b) B)).
 { rewrite <- (map_length (rename b) (filter (inside b) B)).
   apply NoDup_incl_length;[apply (gplay_nodup _ _ _ _ _ _ sub);constructor|].
   intros x X;apply img in X as [v [V R]]. apply in_map_iff;exists v;auto. }
 assert (leftDown:In (root (negb b)) (filter (inside (negb b)) B)).
 { apply filter_In;split;[apply roots|apply is_root]. }
 assert (otherSize:0<length (filter (inside (negb b)) B)).
 { destruct (filter (inside (negb b)) B);cbn in *;[contradiction|lia]. }
 pose proof (two_counts b B) as partsFit.
 exists b,ns,marks,Q;split;[exact sub|];split;[exact (image_root _ _ _ img (roots b))|].
 pose proof (single_budget b prefix) as full. rewrite (count_all _ _ _ _ _ _ P) in full.
 assert (allR:marks<=branch_marks (inside b) prefix) by (rewrite E,add_marks;lia).
 split;[lia|]. split;[exact img|]. split;[lia|].
 assert (strict:6<=h -> branch_marks (inside b) (m::tail)<t).
 { intro tall.
 assert (floorR:marks<=branch_marks (inside b) prefix) by (rewrite E,add_marks;lia).
 destruct (le_dec (S (branch_marks (inside b) (m::tail))) t) as [big|little];[lia|exfalso].
 assert (noL:branch_marks (inside (negb b)) prefix=0).
 { pose proof (disjoint_spending _ _ (apart b) prefix) as disjoint.
   rewrite (count_all _ _ _ _ _ _ P) in disjoint;rewrite E,add_marks in disjoint;rewrite E;lia. }
 destruct (peak h _ _ _ _ _ b ltac:(lia) run empty (roots b)) as
   (climb&after&u&v&high&parts&charge&up&height&down).
 assert (nonempty:climb<>[]).
 { intro eq;subst;inversion up;subst;rewrite (filtered_empty _ _ empty) in height;cbn [length] in height;lia. }
 assert (bothLater:throughout both high after) by (eapply suffix_after_cross;eassumption).
 assert (L:throughout (occ b) high after) by (eapply throughout_weaken;[|exact bothLater];intros X A;apply both_side,A).
 pose proof (gplay_join _ _ _ _ _ _ _ _ _ start up) as before.
 assert (size:length high<=S h+2) by (apply (segment_end_space _ _ _ _ _ _ before);cbn;lia).
 assert (tiny:length (filter (inside (negb b)) high)<=1) by (pose proof (two_counts b high);lia).
 set (small:=nodup Nat.eq_dec (map (rename (negb b)) (filter (inside (negb b)) high))).
 assert (smallsize:length small<=1).
 { unfold small;transitivity (length (map (rename (negb b)) (filter (inside (negb b)) high)));
   [apply NoDup_incl_length;[apply NoDup_nodup|intros x X;rewrite nodup_In in X;exact X]|rewrite map_length;auto]. }
 assert (all_cost:branch_marks (inside (negb b)) (pre++climb)=0 /\ branch_marks (inside (negb b)) after=0).
 { rewrite E,parts,!add_marks in noL;rewrite add_marks;lia. }
 destruct all_cost as [early late]. destruct (in_dec Nat.eq_dec 1 small) as [r|r].
 - destruct (extract _ _ _ _ _ _ (negb b) 0 before (reserve_zero _ _ _)) as (p&n&X&back&e&im).
   rewrite Nat.sub_0_r in back;cbn [filter map nodup] in back. assert (n=0) by lia;subst n.
   apply (no_free_clean_above_six h tall p X);[replace (h+3) with (S h+2) by lia;exact back|].
   intro x;rewrite (image_singleton _ _ _ im x);apply (single_root small smallsize r x).
 - assert (keepL:reserved (inside (negb b)) 1 high after).
   { eapply reserve_if;[exact L|intros X I;apply opposite_reserves;now rewrite negb_involutive]. }
   destruct (extract _ _ _ _ _ _ (negb b) 1 down keepL) as (p&n&X&back&e&im).
   change (gplay (tpreds h) (S h+2-1) small p n X) in back;replace (S h+2-1) with (h+2) in back by lia.
   pose proof (lone_start_needs_mark _ _ _ _ _ tall smallsize r back (image_root _ _ _ im (roots (negb b))));lia.
 }
 split;[intro H;specialize (strict H);lia|].
 exists pre,C,s,(m::tail),(a+z).
 split;[exact E|]. split;[exact start|]. split;[exact empty|].
 split;[exact run|]. split;[exact other|]. auto.
Qed.

Theorem child_at_cut h prefix t B : 5<=h ->
 gplay (tpreds (S h)) (S h+2) [] prefix t B ->
 length B<S h+2 -> (forall b,In (root b) B) ->
 exists b ns marks Q, gplay (tpreds h) (h+2) [] ns marks Q /\
   In 1 Q /\ length Q<h+2 /\ BoardFolding.image (rename b) (filter (inside b) B) Q /\
   marks<=t /\ (6<=h -> marks<t).
Proof.
 intros H P L R.
 destruct (child_origin h prefix t B H P L R) as (b&ns&marks&Q&sub&found&slot&img&bound&less&_).
 exists b,ns,marks,Q;auto 8.
Qed.
Print Assumptions child_at_cut.
