From Coq Require Import List Lia Arith Bool.
Require Import ch22_toll Cut Track Mixed Release Retained Stranded BackCut ForwardCut PriceCut TallLimit TallCut TallGuard Thrift.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.

Definition tall_round h n :=
 exists ms w C r D v, gplay (tpreds h) (h+2) [] ms w C /\ In 1 C /\
 moves h C (repeat false n) r D v /\ w+r<=3+(h-6) /\ top (held D) v=true /\ back h D v.

Theorem tall_trip h n : 5<=h<=132 -> 69<=S h+n -> tall_round (S h) n -> tall_round h (S n).
Proof.
 intros tall total (ms&w&C&r&D&v&P&R&run&budget&goal&home).
 destruct (prefix_to_root _ _ _ _ _ _ P ltac:(simpl;tauto) R)
   as (pre&rest&z&Q&E&_);subst ms.
 destruct (gplay_split _ _ _ _ _ _ _ P) as (a&rem&B&A&G&sum).
 inversion G as [|? ? ? k ? t ? step tail];subst.
 inversion step as [X j J fresh ready space| |];subst.
 assert (before:gplay (tpreds (S h)) (S h+2) [] (pre++[Place 1]) (a+0) (1::B)).
 { eapply gplay_join;[exact A|]. eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor]. }
 pose proof (all_height_last_penny_floor (S h) ltac:(lia) _ _ _ before (or_introl eq_refl)).
 pose proof (has_roots _ _ ready) as roots.
 assert (guard:guarded h (1::B)).
 { intros moves Y path;apply (cannot_empty_first h (1::B) moves Y ltac:(lia)).
   - cbn [length];lia.
   - intros b;right;auto.
   - intros b;exact (projected_tidy _ _ _ _ _ before b).
   - replace (h+3) with (S h+2) by lia;exact path. }
 assert (choose:exists b ns marks Q, gplay (tpreds h) (h+2) [] ns marks Q /\
   In 1 Q /\ length Q<h+2 /\ linked b B Q /\
   marks<=a /\ (6<=h -> marks<a) /\
   (6<=h -> marks+1=a -> pinned h (negb b) B)).
 { destruct (le_dec 6 h).
   - destruct (tall_cut h pre a B l ltac:(lia) A space roots)
       as (b&ns&marks&Y&sub&found&slot&img&bound&less&pin).
     exists b,ns,marks,Y;split;auto;split;auto;split;auto;split;auto.
   - destruct (child_at_cut h pre a B ltac:(lia) A space roots)
       as (b&ns&marks&Y&sub&found&slot&img&bound&less).
     exists b,ns,marks,Y;split;auto;split;auto;split;auto;split;auto;split;auto;split;auto;lia. }
 destruct choose
   as (b&ns&marks&Y&sub&found&slot&img&bound&less&pin).
 assert (I:linked b (1::B) Y).
 { unfold linked;cbn [filter];rewrite root_off;exact img. }
 pose proof (tree_walk _ _ _ _ _ n tail ltac:(cbn [length];lia)) as path.
 pose proof (join_moves _ _ _ _ _ _ _ _ _ path run) as entire.
 pose proof (gplay_nodup _ _ _ _ _ _ sub (NoDup_nil _)) as nd.
 assert (link:moves h Y (repeat false (S n)) 0 Y (nest (1::B) (repeat false n))).
 { change (moves h Y (false::repeat false n) 0 Y (true::repeat false n)).
   eapply along;[| |constructor].
   - assert (held Y=true) by (apply memb_spec;auto). rewrite H0;constructor.
   - cbn [load];rewrite empty_load;lia. }
 assert (cheap:efficient (S h) (1::B) (repeat false n) (t+r)).
 { intros X u p moves goalX. destruct (le_dec (t+r) p);[lia|].
   exfalso;apply (tall_price (S h) n ltac:(lia) ltac:(lia)).
   exists (pre++[Place 1]),(a+0),(1::B),p,X,u.
   split;[exact before|]. split;[left;auto|]. split;[exact moves|split;[lia|auto]]. }
 destruct (tall_outward h b _ _ _ _ _ ltac:(lia) entire ltac:(rewrite repeat_length;lia) cheap ltac:(lia) goal home
   (fun _=>guard) Y nd I) as (F&znew&N&JE&M&saved&status).
 pose proof (join_moves _ _ _ _ _ _ _ _ _ link M) as pathF.
 assert (price:marks+znew<=3+(h-6)) by (destruct (le_dec 6 h);[specialize (less l)|];lia).
 assert (enough:6<=h -> h-4<marks+znew).
 { intro big. destruct (le_dec (marks+znew) (h-4)) as [few|many];[|lia].
   exfalso;apply (tall_price h (S n) ltac:(lia) ltac:(lia)).
   exists ns,marks,Y,znew,F,(nest D v).
   split;auto;split;auto;split;auto. }
 exists ns,marks,Y,znew,F,(nest D v).
 split;[exact sub|]. split;[exact found|]. split;[exact pathF|]. split;[exact price|].
 split;[exact goal|]. apply (return_cut h b D v ltac:(lia) home);auto.
 intro big. specialize (less big). specialize (enough big).
 apply status;[lia|]. destruct (pin big ltac:(lia)) as (xs&hiddenQ&play&linkQ).
 exists xs,hiddenQ;split;[auto|]. unfold linked;cbn [filter];rewrite root_off;exact linkQ.
Qed.
Print Assumptions tall_trip.
