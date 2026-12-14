From Coq Require Import List Lia Arith Bool.
Require Import ch22_toll Cut Track Mixed Release Stranded Signals Restart Thrift Anchor.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.

Lemma no_waste h A C u k D v : 5<=h -> both A=false ->
 moves (S h) C u k D v -> 69<=S h+length u ->
 top (held D) v=true -> back (S h) D v -> efficient (S h) C u k ->
 forall pre w xs z,
 gplay (tpreds (S h)) (S h+2) A pre w C -> w+k<=1 ->
 gplay (tpreds (S h)) (h+2) (branches A) xs z (branches C) ->
 exists ms y B, gplay (tpreds (S h)) (h+3) (branches C) ms y B /\
    (forall b,In (root b) B) /\ thrifty (branches C) ms /\ omit h C u k D v ms.
Proof.
 intros T off M. induction M as [C u|C u m F a r D v H size tail IH|
   C u t r D v tick size tail IH|C u t r D v tick size tail IH];
   intros high goal home E pre w xs z P cost Q.
 - pose proof (stays_lit h _ A C pre w T high off P u 0 C u (rest _ _ _) eq_refl cost goal home) as live.
   destruct (regain _ _ _ T home live) as (ms&B&G&roots).
   exists ms,0,B;split;auto;split;auto;split;[exact (free_thrifty _ _ _ _ _ _ G eq_refl)|].
   intros b;exists 0;split;[constructor|].
   pose proof (single_budget b ms);rewrite (count_all _ _ _ _ _ _ G) in H;lia.
 - assert (one:gplay (tpreds (S h)) (S h+2) C [m] (a+0) F) by (econstructor;[exact H|constructor]).
   pose proof (gplay_join _ _ _ _ _ _ _ _ _ P one) as path.
   pose proof (stays_lit h _ A F _ _ T high off path u r D v tail eq_refl ltac:(lia) goal home) as live.
   destruct (restricted _ _ _ _ _ H (inner_bound _ _ _ live size)) as (j&step).
   assert (EF:efficient (S h) F u r).
   { intros B t p G hit;pose proof (E _ _ _ (tree _ _ _ _ _ _ _ _ _ H size G) hit);lia. }
   destruct (IH high goal home EF _ _ _ _ path ltac:(lia) (gplay_join _ _ _ _ _ _ _ _ _ Q step))
      as (ms&y&B&G&roots&K&O).
   pose proof (omit_one _ _ _ _ _ _ _ _ _ _ H size (too_narrow _ _ _ _ _ T (below_off _ off) Q) O) as O1.
   destruct (glue _ _ _ _ _ _ _ step (filter_length_le _ _) K (unpaid _ _ _ _ _ _ _ E goal O1) y G)
      as (s&J&U).
   exists (branch_trace below_parent [m]++ms),s,B;auto.
 - assert (L:length u=length t) by (clear - tick;induction tick;cbn;auto).
   assert (EF:efficient (S h) C t r).
   { intros B s p G hit;exact (E _ _ _ (along _ _ _ _ _ _ _ tick size G) hit). }
   destruct (IH ltac:(lia) goal home EF _ _ _ _ P cost Q) as (ms&y&B&G&roots&K&O).
   exists ms,y,B;split;auto;split;auto;split;auto.
   intro b;destruct (O b) as (j&V&J). exists j;split;auto.
   eapply along;[rewrite hide_held;exact tick| |exact V].
   unfold without,branch_board;pose proof (filter_length_le (hide b) C);lia.
 - assert (L:length u=length t) by (clear - tick;induction tick;cbn;auto).
   assert (EF:efficient (S h) C t r).
   { intros B s p G hit;pose proof (E _ _ _ (pay _ _ _ _ _ _ _ tick size G) hit);lia. }
   destruct (IH ltac:(lia) goal home EF _ _ _ _ P ltac:(lia) Q) as (ms&y&B&G&roots&K&O).
   exists ms,y,B;split;auto;split;auto;split;auto.
   intro b;destruct (O b) as (j&V&J). exists (S j);split;[|lia].
   eapply pay;[exact tick| |exact V].
   unfold without,branch_board;pose proof (filter_length_le (hide b) C);lia.
Qed.

Theorem keep_both h C u k D v : 5<=h -> moves (S h) C u k D v ->
 69<=S h+length u -> top (held D) v=true -> back (S h) D v ->
 efficient (S h) C u k -> (1<k -> guarded h C) -> both C=true.
Proof.
 intros T P high goal R E K. destruct (le_dec k 1) as [few|];[|apply now_both with h;apply K;lia].
 destruct (both C) eqn:F;auto;exfalso.
 destruct (no_waste h C C u k D v T F P high goal R E [] 0 [] 0 (gplay_nil _ _ _) few (gplay_nil _ _ _))
   as (ms&y&B&G&roots&U&_).
 exact (thrift_blocks _ _ _ _ _ T (below_off _ F) G U roots).
Qed.
Print Assumptions keep_both.
