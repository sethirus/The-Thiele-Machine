From Coq Require Import Arith List Lia Bool.
Require Import ch22_toll Cut Track Layout Bridge Mixed Anchor.
Import ListNotations RelativeBranch LastPennyFloor TwoGuards ReservedBranch ConfinedPlay.

Lemma keep_elsewhere C D b m k h :
 gmstep (tpreds (S h)) (S h+2) C m D k ->
 inside b (sq m)=false -> filter (inside b) D=filter (inside b) C.
Proof.
 intros H;destruct H;cbn [sq];intro V.
 - cbn [filter];rewrite V;auto.
 - change (branch_board (inside b) (del v C)=filter (inside b) C);rewrite filtered_del,V;auto.
 - change (branch_board (inside b) (del v C)=filter (inside b) C);rewrite filtered_del,V;auto.
Qed.

Lemma outside_intact C D b m k h :
 gmstep (tpreds (S h)) (S h+2) C m D k ->
 inside b (sq m)=false -> intact h b C -> intact h b D.
Proof.
 intros G V (A&ms&F&T&L&R&P&I).
 exists A,ms,F;split;[auto|];split;[auto|];split;[auto|];split;[auto|].
 unfold linked;rewrite (keep_elsewhere _ _ _ _ _ _ G V);auto.
Qed.

Lemma side_only C D b m k h Q u :
 gmstep (tpreds (S h)) (S h+2) C m D k ->
 inside (negb b) (sq m)=true -> linked b C Q ->
 linked b D Q /\ nest C u=nest D u.
Proof.
 intros G V I. pose proof (apart _ _ V) as X. rewrite negb_involutive in X.
 split;[unfold linked;rewrite (keep_elsewhere _ _ _ _ _ _ G X);exact I|].
 assert (sq m<>1) by (intro E;rewrite E,root_off in V;discriminate).
 unfold nest,held;f_equal;destruct G;cbn [sq] in *;symmetry.
 - apply TriangleFive.add_member;auto.
 - apply TriangleFive.lift_member;auto.
 - apply TriangleFive.lift_member;auto.
Qed.

Lemma last_action h C D b m k :
 gmstep (tpreds (S h)) (S h+2) C m D k ->
 occ b C=true -> occ b D=false -> inside b (sq m)=true.
Proof.
 intros step start stop. destruct (inside b (sq m)) eqn:E;auto.
 pose proof (keep_elsewhere _ _ _ _ _ _ step E) as F.
 rewrite (filtered_empty _ _ stop) in F.
 apply existsb_exists in start as (x&X&K).
 assert (In x (filter (inside b) C)) by (apply filter_In;auto).
 rewrite <- F in H;contradiction.
Qed.

Definition broken h b Q u :=
 exists B v F, moves h Q u 0 F (nest B v) /\ NoDup F /\ linked b B F /\
   occ (negb b) B=false /\ finish (S h) B v.

Lemma earlier h b Q u F v : moves h Q u 0 F v ->
 broken h b F v -> broken h b Q u.
Proof.
 intros P (B&w&D&G&A).
 exists B,w,D;split;[exact (join_moves _ _ _ _ _ _ _ _ _ P G)|exact A].
Qed.

Definition complete h Q u k :=
 exists F v j,moves h Q u j F v /\ j<=k /\ top (held F) v=true.

Lemma prolong h Q u k D v z r : moves h Q u k D v ->
 complete h D v z -> k+z<=r -> complete h Q u r.
Proof.
 intros P (F&x&j&G&L&T) R.
 exists F,x,(k+j);split;[exact (join_moves _ _ _ _ _ _ _ _ _ P G)|split;[lia|auto]].
Qed.

(** If projection stops, every retained move of the continuation was
    free. A paid move in the retained part would have left the hidden
    child intact. *)
Theorem traverse h b C u k D v :
 5<=h -> moves (S h) C u k D v -> top (held D) v=true ->
 k<=1 -> (0<k -> guarded h C /\ intact h (negb b) C) ->
 occ (negb b) C=true -> forall Q, NoDup Q -> linked b C Q ->
 complete h Q (nest C u) k \/
 (broken h b Q (nest C u) /\ (k=0 -> ~intact h (negb b) C)).
Proof.
 intros tall path.
 induction path as [C u|C u m B a r D v step size rest IH|
   C u t r D v tick size rest IH|C u t r D v tick size rest IH];
   intros goal budget safe cover Q N I.
 - left;exists Q,(nest C u),0;split;[constructor|split;[lia|exact goal]].
 - assert (liveC:live h C u).
   { destruct (Nat.eq_dec (a+r) 0) as [zero|pos].
     - right;exact (free_finish _ _ _ _ _ _ (tree (S h) _ _ _ _ _ _ _ _ step size rest) zero goal).
     - left;apply safe;lia. }
   assert (preserve:a=0 -> intact h (negb b) C -> intact h (negb b) B).
   { intro E;subst a;apply (intact_step h _ _ m B u tall liveC size step). }
   assert (safeB:0<r -> guarded h B /\ intact h (negb b) B).
   { intro pos;destruct (safe ltac:(lia)) as [G K].
     assert (a=0) by lia;subst a;split;[eapply guards_step;eassumption|auto]. }
   destruct (occ (negb b) B) eqn:coverB.
   + destruct (inside (negb b) (sq m)) eqn:side.
     * destruct (side_only _ _ _ _ _ _ Q u step side I) as [J E].
       rewrite E. destruct (IH goal ltac:(lia) safeB eq_refl Q N J) as [(F&x&j&G&L&T)|[failure bad]].
       -- left;exists F,x,j;split;[exact G|split;[lia|auto]].
       -- right;split;[exact failure|]. intros Z K;apply (bad ltac:(lia));apply preserve;auto;lia.
     * destruct (stays h _ _ _ _ b Q u step cover coverB size N I) as (F&z&N'&J&L&G).
       destruct (IH goal ltac:(lia) safeB eq_refl F N' J) as [next|[failure bad]].
       -- left;eapply prolong;[exact G|exact next|lia].
       -- assert (a=0).
          { destruct a;auto;exfalso. apply (bad ltac:(lia)).
            apply (outside_intact _ _ _ _ _ _ step side);apply safe;lia. }
          assert (z=0) by lia;subst z. right;split;[eapply earlier;eassumption|].
          intros Z K;apply (bad ltac:(lia));apply preserve;auto.
   + assert (r=0).
     { destruct r;auto;exfalso;destruct (safeB ltac:(lia)) as [_ K].
       pose proof (cannot_vanish _ _ _ tall K);congruence. }
     pose proof (last_action _ _ _ _ _ _ step cover coverB) as side.
     destruct (side_only _ _ _ _ _ _ Q u step side I) as [J E].
     right;split.
     * exists B,u,Q. rewrite E. split;[constructor|]. split;[exact N|]. split;[exact J|].
       split;[exact coverB|eapply free_finish;eassumption].
     * intros Z K. pose proof (cannot_vanish _ _ _ tall (preserve ltac:(lia) K));congruence.
 - assert (fit:length Q+load (nest C t)<=h+2) by
     (pose proof (held_width b C Q t I N cover);lia).
   assert (one:moves h Q (nest C u) 0 Q (nest C t))
      by (eapply along;[apply far;exact tick|exact fit|constructor]).
   destruct (IH goal budget safe cover Q N I) as [A|[A B]].
   + left;eapply prolong;[exact one|exact A|lia].
   + right;split;[eapply earlier;eassumption|exact B].
 - destruct (IH goal ltac:(lia) ltac:(intros;exfalso;lia) cover Q N I) as [A|[A B]].
   + left. assert (fit:length Q+load (nest C t)<=h+2) by
       (pose proof (held_width b C Q t I N cover);lia).
     assert (one:moves h Q (nest C u) 1 Q (nest C t))
        by (eapply pay;[apply later;exact tick|exact fit|constructor]).
     eapply prolong;[exact one|exact A|lia].
   + exfalso;apply (B ltac:(lia));apply safe;lia.
Qed.
Print Assumptions traverse.
