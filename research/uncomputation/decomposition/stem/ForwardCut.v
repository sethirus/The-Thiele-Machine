(** A projected mark that disappears is counted as a strict saving.
    When none disappears the hidden lone root still has its free history. *)
From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll Cut Track Mixed Anchor Release Stranded BackCut.
Import ListNotations RelativeBranch ConfinedPlay ReservedBranch LastPennyFloor TwoGuards.

Lemma protected h C u k D v :
 5<=h -> moves (S h) C u k D v -> top (held D) v=true -> back (S h) D v ->
 (0<k -> guarded h C) -> both C=true.
Proof.
 intros T P goal R K. destruct k;[exact (no_escape h C u 0 D v T P eq_refl goal R)|apply now_both with h;apply K;lia].
Qed.

Lemma carry h b C m B a :
 gmstep (tpreds (S h)) (S h+2) C m B a ->
 both C=true -> (inside (negb b) (sq m)=true -> a=0) ->
 pinned h (negb b) C -> pinned h (negb b) B.
Proof.
 intros H Y K I. destruct (inside (negb b) (sq m)) eqn:S.
 - specialize (K eq_refl);subst a. eapply (pinned_step h _ C m B);[exact I| |apply both_side;exact Y].
   inversion H;subst;constructor;auto;lia.
 - destruct I as (xs&Q&P&L). exists xs,Q;split;auto. unfold linked.
   rewrite (keep_elsewhere _ _ _ _ _ _ H S);exact L.
Qed.

Lemma outward h b C u k D v :
 5<=h -> moves (S h) C u k D v -> k<=1 -> top (held D) v=true ->
 back (S h) D v -> (0<k -> guarded h C) ->
 forall Q,NoDup Q -> linked b C Q ->
 exists F z,NoDup F /\ linked b D F /\ moves h Q (nest C u) z F (nest D v) /\
   z<=k /\ (z=k -> pinned h (negb b) C -> pinned h (negb b) D).
Proof.
 intros T P.
 induction P as [C u|C u m B a r D v H size tail IH|
   C u t r D v tick size tail IH|C u t r D v tick size tail IH];
   intros budget goal R K Q N I.
 - exists Q,0;split;auto;split;auto;split;[constructor|auto].
 - assert (next:0<r -> guarded h B).
   { intro L. assert (a=0) by lia;subst a;exact (guards_step _ _ _ _ (K ltac:(lia)) H). }
   assert (live:both C=true).
   { eapply protected;[exact T|eapply tree;[exact H|exact size|exact tail]|auto|auto|auto]. }
   pose proof (protected h B u r D v T tail goal R next) as afterB.
   destruct (inside (negb b) (sq m)) eqn:on.
   + destruct (side_only _ _ _ _ _ _ Q u H on I) as [J E].
     destruct (IH ltac:(lia) goal R next Q N J) as (F&z&W&A&P&Z&V).
     exists F,z;split;auto;split;auto;split;[rewrite E;auto|]. split;[lia|].
     intros eq pin;apply V;[lia|apply (carry _ _ _ _ _ _ H live);auto;lia].
   + destruct (stays h C m B a b Q u H (both_side _ _ live) (both_side _ _ afterB) size N I)
       as (M&j&U&J&cost&step).
     destruct (IH ltac:(lia) goal R next M U J) as (F&z&W&A&P&Z&V).
     exists F,(j+z);split;auto;split;auto;split;[eapply join_moves;eassumption|].
     split;[lia|]. intros eq pin;apply V;[lia|apply (carry _ _ _ _ _ _ H live);auto;congruence].
 - destruct (IH budget goal R K Q N I) as (F&z&W&A&P&Z&V).
   pose proof (protected h C t r D v T tail goal R K).
   exists F,z;split;auto;split;auto;split;[|tauto].
   eapply (along h Q (nest C u) (nest C t));[apply far;exact tick|pose proof (held_width _ _ _ t I N (both_side _ _ H));lia|exact P].
 - assert (next:0<r -> guarded h C) by (intros;exfalso;lia).
   destruct (IH ltac:(lia) goal R next Q N I) as (F&z&W&A&P&Z&V).
   pose proof (protected h C t r D v T tail goal R next).
   exists F,(S z);split;auto;split;auto;split;[|split;[lia|intro E;apply V;lia]].
   eapply (pay h Q (nest C u) (nest C t));[apply later;exact tick|pose proof (held_width _ _ _ t I N (both_side _ _ H));lia|exact P].
Qed.
