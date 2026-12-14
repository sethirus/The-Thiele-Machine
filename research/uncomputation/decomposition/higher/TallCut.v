(** A lone non-root still leaves a grandchild completely empty. *)
From Coq Require Import List Lia Arith Bool.
Require Import ch22_toll TreeHome TreePrices Cut LastPeak Track BackCut PriceCut.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.
Lemma lone_start_price h C ms w D : 7<=h -> length C<=1 -> ~In 1 C ->
 gplay (tpreds h) (h+2) C ms w D -> In 1 D -> h-6<=w.
Proof.
 destruct h as [|h];[lia|];intros large small empty G hit.
 destruct (prefix_to_root _ _ _ _ _ _ G empty hit) as (pre&rest&cost&B&Eq&P&within&space&roots).
 destruct (last_branch_play _ _ _ _ _ _ P (small_start _ small) roots) as
  (b&a&s&V&tail&t&ns&z&Q&E&sum&pref&seg&off&cover&sub&less&r).
 replace (S h+2-1) with (h+2) in sub by lia.
 pose proof (all_height_last_penny_floor h ltac:(lia) _ _ _ sub r) as costFloor.
 pose proof (single_budget b tail);rewrite (count_all _ _ _ _ _ _ seg) in H;lia.
Qed.
Theorem tall_cut h prefix t B : 8<=h ->
 gplay (tpreds (S h)) (S h+2) [] prefix t B ->
 length B<S h+2 -> (forall b,In (root b) B) ->
 exists b ns marks Q, gplay (tpreds h) (h+2) [] ns marks Q /\
   In 1 Q /\ length Q<h+2 /\ BoardFolding.image (rename b) (filter (inside b) B) Q /\
   marks<=t /\ (6<=h -> marks<t) /\
 (marks+1=t -> pinned h (negb b) B).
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
 pose proof (disjoint_spending _ _ (apart b) prefix) as disjoint.
 rewrite (count_all _ _ _ _ _ _ P) in disjoint.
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
 destruct (in_dec Nat.eq_dec 1 small) as [r|r].
 - assert (rt:In (root (negb b)) high).
   { unfold small in r;rewrite nodup_In,in_map_iff in r;destruct r as (y&W&V).
     apply filter_In in V as [J K].
     assert (U:y<4) by (apply (proj2 (rename_bound (negb b) y ltac:(lia) 1));rewrite W;cbn;lia).
     destruct y as [|[|[|[|y]]]];try lia;destruct b;vm_compute in W,K |- *;try congruence;auto. }
   assert (one:length (filter (inside (negb b)) high)=1).
   { assert (In (root (negb b)) (filter (inside (negb b)) high))
       by (apply filter_In;split;[auto|apply is_root]).
     destruct (filter (inside (negb b)) high);[contradiction|simpl in *;lia]. }
   replace (S h+2) with (h+3) in before,down by lia.
   pose proof (left_price h (negb b) _ _ _ ltac:(lia) before one rt).
   rewrite E,parts,!add_marks in disjoint,allR. rewrite !add_marks in disjoint. rewrite add_marks in H.
   split;[lia|intro eq;exact (history _ _ _ _ _ _ down one rt ltac:(lia))].
 - assert (keepL:reserved (inside (negb b)) 1 high after).
   { eapply reserve_if;[exact L|intros X I;apply opposite_reserves;now rewrite negb_involutive]. }
   destruct (extract _ _ _ _ _ _ (negb b) 1 down keepL) as (p&n&X&back&e&im).
   change (gplay (tpreds h) (S h+2-1) small p n X) in back;replace (S h+2-1) with (h+2) in back by lia.
   pose proof (lone_start_price h _ _ _ _ ltac:(lia) smallsize r back (image_root _ _ _ im (roots (negb b)))).
   rewrite E,parts,!add_marks in disjoint,allR. rewrite !add_marks in disjoint. split;[lia|intro;lia].
Qed.
Print Assumptions tall_cut.
