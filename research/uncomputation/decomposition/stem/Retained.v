(** How much of a subtree can be dismantled after a cheapest visit?
    Keep the entire free continuation, including visits at which the root
    has long since been lifted. *)
From Coq Require Import Arith List Lia Bool.
Require Import ch22_toll Cut Track Bridge TreePrices FirstJump Residue.
Import ListNotations RelativeBranch ReservedBranch ConfinedPlay LastPennyFloor TwoGuards.

Lemma follow_free h b C ms D z :
 gplay (tpreds (S h)) (S h+2) C ms z D -> z=0 ->
 guarded h C -> forall Q, NoDup Q -> linked b C Q ->
 exists xs F, gplay (tpreds h) (h+2) Q xs 0 F /\ S (length F)<=length D.
Proof.
 induction 1 as [C|C m B k ms z D H G IH];intros zero guard Q nd I.
 - exists [],Q;split;[constructor|].
   pose proof (width b C Q [] I nd (now_both h C guard));cbn [load] in H;lia.
 - assert (k=0 /\ z=0) as [-> ->] by lia.
   destruct (project_one _ _ _ _ _ _ H (now_both _ _ guard) nd I)
     as (F&N&J&step).
   destruct (IH eq_refl (guards_step _ _ _ _ guard H) F N J)
     as (xs&Y&P&size).
   destruct step as [->|(a&A)].
   + exists xs,Y;auto.
   + exists (a::xs),Y;split;[eapply gplay_cons with (w:=0) (M:=0);eassumption|exact size].
Qed.

Theorem retained h : 5<=h -> forall ms w C xs D,
 gplay (tpreds h) (h+2) [] ms w C -> w<=1+(h-6) -> In 1 C ->
 gplay (tpreds h) (h+2) C xs 0 D -> h-3<=length D.
Proof.
 intro high. induction high as [|h H IH];intros ms w C xs D P W hit G.
 - exact (two_after_root _ _ _ _ _ P W hit G).
 - destruct (prefix_to_root _ _ _ _ _ _ P ltac:(simpl;tauto) hit)
      as (pre&rest&z&Q&E&_);subst ms.
   destruct (gplay_split _ _ _ _ _ _ _ P) as (a&rem&B&R&T&sum).
   inversion T as [|? ? ? k ? t ? step tail];subst.
   inversion step as [X v A F ready space| |];subst.
   assert (preplay:gplay (tpreds (S h)) (S h+2) [] (pre++[Place 1]) (a+0) (1::B)).
   { eapply gplay_join;[exact R|]. eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor]. }
   pose proof (all_height_last_penny_floor (S h) ltac:(lia) _ _ _ preplay (or_introl eq_refl)).
   assert (t=0) by lia;subst t.
   pose proof (has_roots _ _ ready) as roots.
   assert (guard:guarded h (1::B)).
   { intros moves Y run;apply (cannot_empty_first h (1::B) moves Y H).
     - cbn [length];lia.
     - intros b;right;auto.
     - intros b;exact (projected_tidy _ _ _ _ _ preplay b).
     - replace (h+3) with (S h+2) by lia;exact run. }
   destruct (child_at_cut h pre a B H R space roots)
      as (b&ns&marks&F0&sub&found&slot&img&bound&less).
   assert (J:linked b (1::B) F0).
   { unfold linked;cbn [filter];rewrite root_off;exact img. }
   pose proof (gplay_join _ _ _ _ _ _ _ _ _ tail G) as after.
   destruct (follow_free _ b _ _ _ _ after eq_refl guard F0
     (gplay_nodup _ _ _ _ _ _ sub (NoDup_nil _)) J) as (ys&Y&run&size).
   specialize (IH _ _ _ _ _ sub ltac:(lia) found run);lia.
Qed.
Print Assumptions retained.

(** Remove the last square only until its first use. At that move the
    preceding square has already been reached. *)
Lemma shorter_step p u v :
 toggle p (u++[false]) v -> top p u=true \/
 exists t,v=t++[false] /\ toggle p u t.
Proof.
 revert p v;induction u as [|x u IH];intros p v T;cbn [app] in T;inversion T;subst.
 - left;reflexivity.
 - match goal with K:toggle _ [] _ |- _ => inversion K end.
 - right;exists (negb x::u);split;[reflexivity|constructor].
 - match goal with K:toggle _ (u++[false]) _ |- _ => destruct (IH _ _ K) as [hit|(t&->&step)] end.
   + left;exact hit.
   + right;exists (x::t);split;[reflexivity|constructor;exact step].
Qed.
Lemma load_tail xs : load (xs++[false])=load xs.
Proof. induction xs as [|[|] xs L];cbn;auto. Qed.


Lemma shorter h C v : finish h C v ->
 forall u,v=u++[false] -> finish h C u.
Proof.
 intro T;induction T as [C v H|C D m v H size R IH|C v z H size R IH];
 intros xs E;subst v.
 - exfalso. revert H;generalize (held C);clear;induction xs as [|x xs IH];intros p;cbn;[discriminate|apply IH].
 - assert (load (xs++[false])=load xs) by apply load_tail.
   eapply tree_move;[exact H|lia|apply IH;auto].
 - destruct (shorter_step _ xs _ H) as [hit|(ys&->&next)];[constructor;auto|].
   assert (load (ys++[false])=load ys) by apply load_tail.
   eapply stem_move;[exact next|lia|apply IH;auto].
Qed.

Lemma shorter_attempt h n price : attempt h (S n) price -> attempt h n price.
Proof.
 intros (ms&w&D&G&W&R&T).
 exists ms,w,D;split;[auto|];split;[auto|];split;[auto|].
 eapply shorter;[exact T|]. replace (S n) with (n+1) by lia;rewrite repeat_app;reflexivity.
Qed.

Theorem last_position h n :
 5<=h -> attempt h n (1+(h-6)) -> h+n<=35.
Proof.
 intros high A.
 assert (F:attempt 5 (n+(h-5)) 1).
 { destruct (Nat.eq_dec h 5) as [->|E].
   - replace (n+(5-5)) with n by lia;exact A.
   - apply reduce_to_foot;[lia|]. replace (h-5) with (1+(h-6)) by lia;auto. }
 assert (L:forall k,31<=k -> ~attempt 5 k 1).
 { intros k H;induction H;[exact no_attempt|]. intro T;apply IHle;apply shorter_attempt;auto. }
 destruct (le_dec 31 (n+(h-5))) as [G|G];[exfalso;exact (L _ G F)|lia].
Qed.

Theorem reduce_second h n :
 35<=h -> attempt h n (h-4) -> attempt 35 (n+(h-35)) 31.
Proof.
 intro H;revert n;induction H as [|h H IH];intros n A.
 - replace (n+(35-35)) with n by lia;auto.
 - replace (n+(S h-35)) with (S n+(h-35)) by lia.
   apply IH. apply (cut_once h n (S h-4));try lia;auto.
   replace (S h-4) with (32+(S h-36)) by lia.
   exact (propagate 36 32 (S h) ltac:(lia) ltac:(lia) first_jump).
Qed.

Theorem second_if_cut : ~attempt 35 32 31 ->
 forall h,1<=h<=133 -> exact_at h.
Proof.
 intros N;apply last_jump_only. apply (no_spare 66 62 ltac:(lia)).
 intros ms w D G R. destruct (le_dec w 63) as [L|L];[|lia].
 exfalso;apply N;apply (reduce_second 67 0 ltac:(lia)).
 exists ms,w,D;split;[exact G|];split;[exact L|];split;[exact R|].
 apply reached;apply memb_spec;exact R.
Qed.
Print Assumptions last_position.
Print Assumptions second_if_cut.
