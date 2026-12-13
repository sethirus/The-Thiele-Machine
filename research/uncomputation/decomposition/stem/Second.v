From Coq Require Import Arith Bool Lia List.
Require Import ch22_toll TreeHome TreePrices Cut Track Bridge FirstJump Retained
 Mixed Anchor Release Signals Five.
Import ListNotations RelativeBranch LastPennyFloor TwoGuards.

Lemma descend h n : 5<=h<=34 -> S h+n=67 ->
 play_to (S h) n (1+(S h-5)) -> play_to h (S n) (1+(1+(h-6))).
Proof.
 intros tall dist (ms&w&C&r&D&v&P&R&run&budget&goal).
 destruct (prefix_to_root _ _ _ _ _ _ P ltac:(simpl;tauto) R)
   as (pre&rest&z&Q&E&_);subst ms.
 destruct (gplay_split _ _ _ _ _ _ _ P) as (a&rem&B&A&G&sum).
 inversion G as [|? ? ? k ? t ? step tail];subst.
 inversion step as [X j J F ready space| |];subst.
 assert (before:gplay (tpreds (S h)) (S h+2) [] (pre++[Place 1]) (a+0) (1::B)).
 { eapply gplay_join;[exact A|]. eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor]. }
 pose proof (all_height_last_penny_floor (S h) ltac:(lia) _ _ _ before (or_introl eq_refl)).
 pose proof (has_roots _ _ ready) as roots.
 assert (guard:guarded h (1::B)).
 { intros moves Y path;apply (cannot_empty_first h (1::B) moves Y (proj1 tall)).
   - cbn [length];lia.
   - intros b;right;auto.
   - intros b;exact (projected_tidy _ _ _ _ _ before b).
   - replace (h+3) with (S h+2) by lia;exact path. }
 destruct (child_at_cut h pre a B (proj1 tall) A space roots)
   as (b&ns&marks&Y&sub&found&slot&img&bound&less).
 assert (I:linked b (1::B) Y).
 { unfold linked;cbn [filter];rewrite root_off;exact img. }
 assert (live:forall x,occ x (1::B)=true) by (intro x;apply occ_root;right;auto).
 assert (safe:intact h (negb b) (1::B)) by (eapply intact_start;[exact before|right;auto|apply live]).
 pose proof (tree_walk _ _ _ _ _ n tail ltac:(cbn [length];lia)) as path.
 pose proof (join_moves _ _ _ _ _ _ _ _ _ path run) as entire.
 pose proof (gplay_nodup _ _ _ _ _ _ sub (NoDup_nil _)) as nd.
 assert (link:moves h Y (repeat false (S n)) 0 Y (nest (1::B) (repeat false n))).
 { change (moves h Y (false::repeat false n) 0 Y (true::repeat false n)).
   eapply along;[| |constructor].
   - assert (held Y=true) by (apply memb_spec;auto). rewrite H0;constructor.
   - cbn [load];rewrite empty_load;lia. }
 destruct (traverse h b _ _ _ _ _ (proj1 tall) entire goal ltac:(lia)
   ltac:(intros;auto) (live _) Y nd I) as [next|[failure bad]].
 - destruct (prolong _ _ _ _ _ _ _ (t+r) link next ltac:(lia)) as (L&u&cost&done&amount&endpos).
   exists ns,marks,Y,cost,L,u. split;[exact sub|]. split;[exact found|].
   split;[exact done|]. split;[lia|auto].
 - assert (0<t+r) by (destruct (Nat.eq_dec (t+r) 0);[exfalso;apply (bad e);auto|lia]).
   exfalso;apply (cannot_break h (S n) b Y ns marks tall ltac:(lia) sub found ltac:(lia)).
   eapply earlier;eassumption.
Qed.

Theorem all_cuts h n : 6<=h<=35 -> h+n=67 ->
 play_to h n (1+(h-5)) -> play_to 5 62 2.
Proof.
 intros [lo hi];revert n hi;induction lo as [|h H IH];intros n hi sum P.
 - assert (n=61) by lia;subst n;exact (descend 5 61 ltac:(lia) eq_refl P).
 - apply (IH (S n) ltac:(lia) ltac:(lia)).
   replace (1+(h-5)) with (1+(1+(h-6))) by lia.
   exact (descend h n ltac:(lia) sum P).
Qed.

Theorem all_prices_if_foot : ~play_to 5 62 2 -> forall h,1<=h<=133 -> exact_at h.
Proof.
 intros exclude. apply second_if_cut. intro A. apply exclude.
 exact (all_cuts 35 32 ltac:(lia) eq_refl (from_attempt _ _ _ A)).
Qed.
Print Assumptions all_cuts.
Print Assumptions all_prices_if_foot.
