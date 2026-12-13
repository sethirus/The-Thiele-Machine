From Coq Require Import Arith Lia List Bool.
Require Import ch22_toll Cut Track TreePrices.
Import ListNotations RelativeBranch LastPennyFloor TwoGuards.

Lemma after_parent h n B t rest rem D :
 5<=h -> floor_at (S h) t ->
 (exists a w, gplay (tpreds (S h)) (S h+2) [] a w B /\ w+rem<=t) ->
 gplay (tpreds (S h)) (S h+2) B (Place 1::rest) rem D ->
 finish (S h) D (repeat false n) ->
 (forall b,In (root b) B) /\ length B<S h+2 /\ guarded h (1::B) /\
 finish (S h) (1::B) (repeat false n).
Proof.
 intros tall floor (a&w&P&budget) R T.
 inversion R as [|? ? ? k ? z ? step tail];subst.
 inversion step as [C v A F ready room| |];subst.
 assert (pre:gplay (tpreds (S h)) (S h+2) [] (a++[Place 1]) (w+0) (1::B)).
 { eapply gplay_join;[exact P|]. eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor]. }
 pose proof (floor _ _ _ pre (or_introl eq_refl)) as spent.
 assert (roots:forall b,In (root b) B) by (eapply has_roots;exact ready).
 split;[exact roots|]. split;[exact room|]. split.
 - intros ms Y G.
   replace (h+3) with (S h+2) in * by lia.
   eapply cannot_empty_first.
   + exact tall.
   + cbn [length];lia.
   + intros b;right;apply roots.
   + eapply projected_tidy;exact pre.
   + replace (h+3) with (S h+2) by lia;exact G.
 - eapply return_to_first;[exact tail|lia|cbn [length];lia|exact T].
Qed.

Theorem cut_once h n t k : 5<=h -> floor_at (S h) t ->
 (h=5 -> t<=k) -> (6<=h -> t<=S k) ->
 attempt (S h) n t -> attempt h (S n) k.
Proof.
 intros tall floor small large (ms&w&D&G&budget&hit&T).
 destruct (prefix_to_root _ _ _ _ _ _ G ltac:(simpl;tauto) hit)
    as (pre&rest&z&Q&E&_);subst ms.
 destruct (gplay_split _ _ _ _ _ _ _ G) as (a&rem&B&P&R&sum).
 destruct (after_parent h n B t rest rem D tall floor
   ltac:(exists pre,a;split;[exact P|lia]) R T) as (roots&space&guard&tail).
 destruct (child_at_cut h pre a B tall P space roots)
   as (b&ns&marks&F&sub&found&slot&img&bound&less).
 exists ns,marks,F;split;[exact sub|]. split;[lia|]. split;[exact found|].
 assert (I:linked b (1::B) F).
 { unfold linked;cbn [filter];rewrite root_off;exact img. }
 pose proof (shift h (1::B) (repeat false n) b tail guard F
    (gplay_nodup _ _ _ _ _ _ sub (NoDup_nil _)) I) as done.
 change (finish h F (false::repeat false n)).
 assert (held F=true) by (apply memb_spec;auto).
 eapply stem_move with (v:=true::repeat false n).
 - rewrite H;apply near.
 - cbn [load];rewrite empty_load;lia.
 - exact done.
Qed.
Print Assumptions cut_once.

Lemma reduce_to_foot h n : 6<=h ->
 attempt h n (h-5) -> attempt 5 (n+(h-5)) 1.
Proof.
 intro tall;revert n;induction tall as [|h H IH];intros n A.
 - replace (n+(6-5)) with (S n) by lia.
   exact (cut_once 5 n 1 1 ltac:(lia) (all_height_last_penny_floor 6 ltac:(lia))
     ltac:(lia) ltac:(lia) A).
 - replace (n+(S h-5)) with (S n+(h-5)) by lia.
   apply IH. apply (cut_once h n (S h-5));try lia;auto.
   exact (all_height_last_penny_floor (S h) ltac:(lia)).
Qed.

Theorem first_jump_if_no_stem :
 ~attempt 5 31 1 -> floor_at 36 32.
Proof.
 intros exclude ms w D G R. destruct (le_dec w 31) as [L|L];[|lia].
 exfalso;apply exclude. apply (reduce_to_foot 36 0 ltac:(lia)).
 exists ms,w,D. split;[exact G|]. split;[exact L|]. split;[exact R|].
 apply reached. apply memb_spec;exact R.
Qed.
Print Assumptions first_jump_if_no_stem.
