(** The last-penny proposition, including the claims without a height
    ceiling. Compare actual plays, so a minimum need never be postulated. *)
From Coq Require Import List Lia Arith.
Require Import ch22_toll TreeHome TreePrices Cut Jump.
Import ListNotations LastPenny LastPennyFloor RelativeBranch.

Theorem least_room h : 1<=h ->
 (exists ms w D,gplay (tpreds h) (h+2) [] ms w D /\ In 1 D) /\
 (forall sp ms w D,gplay (tpreds h) sp [] ms w D -> In 1 D -> h+2<=sp).
Proof.
 intro H. split.
 - assert (L:h+2<=2^(S h)-1).
   { induction H;[cbn;lia|]. rewrite Nat.pow_succ_r by lia;lia. }
   destruct (FastConstruction.a_tree_meets_the_floor h (h+2) ltac:(lia)) as (ms&w&D&P&R&_).
   exists ms,w,D;auto.
 - exact (fun sp ms w D=>a_tree_takes_two_more_than_its_height h sp ms w D H).
Qed.

Theorem smaller_play h ms w D : 1<=h ->
 gplay (tpreds (S h)) (S h+2) [] ms w D -> In 1 D ->
 exists xs z B, gplay (tpreds h) (h+2) [] xs z B /\ In 1 B /\
 z<=w /\ (6<=h -> z<w).
Proof.
 intros H P R. destruct (le_dec 5 h) as [A|A].
 - destruct (prefix_to_root _ _ _ _ _ _ P ltac:(intros []) R)
    as (pre&rest&cost&B&E&Q&bound&space&roots).
   destruct (child_at_cut _ _ _ _ A Q space roots)
    as (b&xs&z&C&U&V&_&_&L&K).
   exists xs,z,C;repeat split;auto;lia.
 - destruct (last_penny h ltac:(lia)) as [_ [(xs&B&Q&U) _]].
   exists xs,(price h),B;repeat split;auto;unfold price;
     rewrite (proj2 (Nat.leb_le h 4) ltac:(lia));lia.
Qed.

Theorem one_spare h : 6<=h<=132 ->
 (exists ms D, gplay (tpreds h) (h+3) [] ms 1 D /\ sameb D [1]) /\
 forall ms w D,gplay (tpreds h) (h+3) [] ms w D -> sameb D [1] -> 1<=w.
Proof.
 intro H. split.
 - destruct (clean_through_132 h h H 1 (root_level h) (h+3) [] (empty_tidy h)
     ltac:(intros x []) ltac:(simpl;lia) [] (NoDup_nil _) (sameb_refl _))
   as (ms&D&w&P&L&R).
   destruct w;[exfalso;exact (no_free_clean_above_six h (proj1 H) ms D P R)|].
   assert (w=0) by lia;subst w. exists ms,D;auto.
 - intros ms [|w] D P R;[exfalso;exact (no_free_clean_above_six h (proj1 H) ms D P R)|lia].
Qed.

Theorem permanent_jumps h :
 (36<=h -> floor_at h (h-4)) /\ (67<=h -> floor_at h (h-3)).
Proof.
 split;intro H.
 - replace (h-4) with (price 36+(h-36)) by (unfold price;cbn;lia).
   exact (propagate 36 (price 36) h ltac:(lia) H (proj2 (prices_through_133 36 ltac:(lia)))).
 - replace (h-3) with (price 67+(h-67)) by (unfold price;cbn;lia).
   exact (propagate 67 (price 67) h ltac:(lia) H (proj2 (prices_through_133 67 ltac:(lia)))).
Qed.
Print Assumptions least_room.
Print Assumptions smaller_play.
Print Assumptions one_spare.
Print Assumptions permanent_jumps.
