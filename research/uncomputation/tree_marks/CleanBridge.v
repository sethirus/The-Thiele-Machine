(* Unmarked clean plays at their floor from the proved clean thresholds.

   The clock tools prove, at heights 2 to 7, the least room in which an
   unmarked clean play meets the floor 4n - 1 - 2S (Least.threshold, the
   clean column: 5, 7, 9, 13, 19 and 27 places). Their room test
   (Converse.exact_clean, Plan.room) only asks that the plan fit in the
   room, so a clean play at the floor in one room gives one in every
   larger room up to n (cleans_more). VisitBridge.forward carries the
   play into the marked game move by move, so the unmarked clean play of
   tpreds (S h) meets its floor in every room from the threshold to n
   (clean_at).

   That is a lower base for the spine of Spine.v. On the tree with 2^T
   leaves the comparison with middle budget m + 1 now holds in every room
   from max(cfloor(T - m - 1), best(T - 1) + 2) up to 2^(T - m) - 1
   (comparison_low), where cfloor is the clean threshold at heights 2 to
   7 and 2 best(B - 1) + 1 above. For the first comparison at heights 5
   to 8 the lower end becomes the visit bound best(T - 1) + 2. *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_toll Gap Zones Frontier Splice Diminish ReachRoom ReachSplit HalfRoom SmallRoom Spine.
Require ch22_tree_floors Plan Assign Converse CleanFill VisitBridge.
Import ListNotations.

(* ---------- A clean play at its floor in every larger room ---------- *)
Lemma room_more h spare s s' : Plan.room h spare s -> s <= s' -> Plan.room h spare s'.
Proof.
 intros (p&q&x&y&z&P&Q&S1&S2&T&W&U) L.
 exists p,q,x,y,z.
 refine (conj P (conj Q (conj S1 (conj S2 (conj _ (conj W _)))))).
 - lia.
 - intros u I. specialize (U u I). lia.
Qed.

Lemma cleans_more h c s : 1 <= c -> c <= s -> s <= ch22_tree_floors.tree_size (S h) ->
 Assign.cleans h c -> Assign.cleans h s.
Proof.
 intros A B C K. apply Assign.clean;[exact C|].
 apply (room_more h 1 c);[|exact B].
 exact (proj1 (Converse.exact_clean h c A ltac:(lia)) K).
Qed.

(* ---------- Into the marked game ---------- *)
Theorem from_clean h s : 1 <= h -> Assign.cleans h s -> kfloor (S h) s 0.
Proof.
 intros H1 (xs&L&A&Lx).
 pose proof (VisitBridge.n_is h H1) as En.
 destruct (VisitBridge.forward h H1 s xs _ _ (VisitBridge.corr_empty h) L) as (w&D&P&[ND Co]&Lw).
 assert (Pp:1 <= 2^h) by (pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia).
 assert (E:D = [1]).
 { apply just;[exact ND|]. intro x. rewrite Co. split.
   - intros (i&Ex&I&B). apply (proj1 (A i I)) in B. subst. left;reflexivity.
   - intros [<-|[]]. exists 0. split;[reflexivity|split;[lia|]].
     apply (proj2 (A 0 ltac:(lia))). reflexivity. }
 subst D. exists w. split;[exact P|].
 assert (W:2^(S (S h)) = 4*2^h) by (rewrite !Nat.pow_succ_r';lia).
 rewrite W, Lw. rewrite En in Lx. lia.
Qed.

(* The proved clean thresholds, from the room up to the whole tree. *)
Theorem clean_at h s : 1 <= h <= 6 -> VisitBridge.clean_stock h <= s -> s <= 4*2^h - 1 ->
 kfloor (S h) s 0.
Proof.
 intros A B C. apply (from_clean h s ltac:(lia)).
 pose proof (VisitBridge.n_is h ltac:(lia)) as En.
 apply (cleans_more h (VisitBridge.clean_stock h));
   [destruct h as [|[|[|[|[|[|[|h]]]]]]];cbn;lia|exact B|lia|].
 exact (proj2 (proj1 (VisitBridge.threshold_at h A))).
Qed.

(* ---------- The base of the spine at every height ---------- *)
Definition cfloor B :=
 match B with
 | 2 => 5 | 3 => 7 | 4 => 9 | 5 => 13 | 6 => 19 | 7 => 27
 | _ => 2 * best (B - 1) + 1
 end.

Lemma base_two b s : 2 <= b -> 2*best b + 1 <= s -> s <= 2^(S (S b)) - 1 -> kfloor (S b) s 0.
Proof.
 intros B2 A D.
 assert (Pw:2^(S (S b)) = 2*2^(S b)) by apply Nat.pow_succ_r'.
 pose proof (best_below b B2) as Bb. pose proof (best_ge b B2) as Gb.
 destruct (le_lt_dec (s-1-best b) (2^(S b)-1)) as [Lo|Hi].
 - apply (kfloor_base b (best b) s);[lia|apply rfloor_best;lia|apply rfloor_best;lia|lia|lia|lia].
 - apply (kfloor_base b (s-1-(2^(S b)-1)) s);[lia|apply rfloor_best;lia| |lia|lia|lia].
   replace (s-1-(s-1-(2^(S b)-1))) with (2^(S b)-1) by lia.
   apply rfloor_best;lia.
Qed.

Lemma kfloor_cfloor B s : 2 <= B -> cfloor B <= s -> s <= 2^(S B) - 1 -> kfloor B s 0.
Proof.
 intros B2 A C. destruct B as [|b];[lia|].
 assert (W:2^(S (S b)) = 4*2^b) by (rewrite !Nat.pow_succ_r';lia).
 destruct (le_lt_dec b 6) as [Small|Big].
 - apply clean_at;[lia| |lia].
   destruct b as [|[|[|[|[|[|[|b]]]]]]];cbn in A|-*;lia.
 - apply base_two;[lia| |exact C].
   replace (cfloor (S b)) with (2*best (S b - 1) + 1) in A
     by (do 7 (destruct b as [|b];[lia|]);reflexivity).
   replace (S b - 1) with b in A by lia. exact A.
Qed.

(* ---------- The comparison from the lower base ---------- *)
(* On the tree with 2^(B + m + 1) leaves (B >= 2), the comparison with
   middle budget m + 1 holds in every room from
   max(cfloor B, best (B + m) + 2) up to 2^(B + 1) - 1. *)
Theorem comparison_low B m s t0 t1 t2 : 2 <= B ->
 cfloor B <= s -> best (B + m) + 2 <= s -> s <= 2^(S B) - 1 ->
 least (B + m) s m t0 -> least (B + m) s (S m) t1 -> least (B + m) s (S (S m)) t2 ->
 t1 - t2 <= t0 - t1.
Proof.
 intros B2 A C D L0 L1 L2.
 pose proof (best_ge (B + m) ltac:(lia)) as G.
 apply (comparison_at (B + m) s m t0 t1 t2 ltac:(lia));[|exact L0|exact L1|exact L2].
 destruct B as [|b];[lia|].
 replace (S (S b + m)) with (S b + S m) by lia.
 apply spine;[lia|exact (kfloor_cfloor (S b) s B2 A D)|].
 intros j J.
 assert (Mj:best (S b + j) <= best (S b + m)) by (apply best_mono;lia).
 assert (Wj:2^(S (S b)) <= 2^(S (S b + j))) by (apply Nat.pow_le_mono_r;lia).
 split;[apply rfloor_best;lia|lia].
Qed.

Print Assumptions clean_at.
Print Assumptions kfloor_cfloor.
Print Assumptions comparison_low.
