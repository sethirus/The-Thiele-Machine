From Coq Require Import Arith List Lia Bool.
Require Import ch22_toll Track Layout Mixed Retained Anchor Signals Release.
Import ListNotations RelativeBranch ReservedBranch LastPennyFloor ConfinedPlay.

Definition paid_child h b C :=
 exists a w A ms F, gplay (tpreds h) (h+2) [] a w A /\ w<=1+(h-6) /\ In 1 A /\
   gplay (tpreds h) (h+2) A ms 0 F /\ linked b C F.

Lemma keep_child h b C m D u :
 5<=h -> live h C u -> length D+load u<=S h+2 ->
 gmstep (tpreds (S h)) (S h+2) C m D 0 ->
 paid_child h b C -> paid_child h b D.
Proof.
 intros high ok room step (a&w&A&ms&F&T&L&R&P&I).
 pose proof (sheltered h C u b high ok) as bound.
 assert (slice:gplay (tpreds (S h)) (h+2) (branch_board (inside b) C)
   (branch_trace (inside b) [m]) (branch_marks (inside b) [m]) (branch_board (inside b) D)).
 { destruct (Nat.eq_dec (load u) 0) as [absent|held].
   - replace (h+2) with (S h+2-1) by lia.
     eapply held_outside_reduces_room with (M:=0).
     + apply local_feeder.
     + eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor].
     + cbn [reserved];split;[destruct m;auto;intros;lia|auto].
   - assert (smaller:gmstep (tpreds (S h)) (h+2) C m D 0)
       by (inversion step;subst;constructor;auto;cbn [length] in room;lia).
     eapply restrict_play with (M:=0);[apply local_feeder|].
     eapply gplay_cons with (w:=0) (M:=0);[exact smaller|constructor]. }
 destruct (reindex _ _ _ _ _ _ _ slice (trace_inside _ _) F
   (gplay_nodup _ _ _ _ _ _ P (gplay_nodup _ _ _ _ _ _ T (NoDup_nil _))) I) as (ns&z&Q&Z&_&B&J).
 assert (z=0) by (inversion step;subst;cbn [branch_marks] in B;lia).
 subst z;exists a,w,A,(ms++ns),Q. split;[exact T|]. split;[exact L|]. split;[exact R|].
 split;[exact (gplay_join _ _ _ _ _ _ _ _ _ P Z)|exact J].
Qed.

Lemma five_slots h b C u :
 5<=h -> paid_child h b C -> length C+load u<=S h+2 ->
 1<=load (firstn (35-h) (nest C u)) ->
 load (skipn (35-h) (nest C u))<=5.
Proof.
 intros high (a&w&A&ms&F&T&L&R&P&I) room low.
 pose proof (retained h high _ _ _ _ _ T L R P) as size.
 assert (N:NoDup F) by (eapply gplay_nodup;[exact P|eapply gplay_nodup;[exact T|constructor]]).
 assert (small:length F<=length (filter (inside b) C)).
 { rewrite <- (map_length (rename b) (filter (inside b) C)).
   apply NoDup_incl_length;auto. intros x X;apply I in X as (y&Y&E).
   apply in_map_iff;exists y;auto. }
 pose proof (count_split (inside b) C).
 pose proof (load_parts (nest C u) (35-h)) as parts.
 unfold nest in *. cbn [load] in parts. destruct (held C) eqn:on;[|lia].
 assert (1<=outside_count (inside b) C).
 { assert (In 1 (filter (fun v=>negb (inside b v)) C)).
   { apply filter_In;split;[apply memb_spec;exact on|rewrite root_off;auto]. }
   unfold outside_count;destruct (filter (fun v=>negb (inside b v)) C);[contradiction|cbn;lia]. }
 lia.
Qed.

Lemma fixed h B C ms :
 5<=h -> both B=false -> gplay (tpreds (S h)) (S h+2) B ms 0 C -> held C=held B.
Proof.
 intros tall empty G. replace (S h+2) with (h+3) in G by lia.
 pose proof (ReleasedSide.frozen_parent _ _ _ _ tall empty G).
 unfold held. destruct (memb 1 C) eqn:A,(memb 1 B) eqn:D;auto;
 try apply memb_spec in A;try apply memb_false in A;
 try apply memb_spec in D;try apply memb_false in D;tauto.
Qed.

Lemma hit_suffix u k p : k<length u -> top p u=true ->
 In (length u-k) (strip 1 (skipn k u)).
Proof.
 revert u p;induction k as [|k IH];intros [|x u] p L T;cbn [length] in L;try lia.
 - pose proof (strip_top _ 1 _ T ltac:(discriminate)) as A.
   replace (length (x::u)-0) with (1+length (x::u)-1) by lia;exact A.
 - apply (IH u x);[lia|exact T].
Qed.

Lemma final_run h b B C u : 5<=h<=34 -> both B=false ->
 finish (S h) C u -> forall ms,
 gplay (tpreds (S h)) (S h+2) B ms 0 C ->
 paid_child h b C -> length (nest C u)=67-h ->
 1<=load (firstn (35-h) (nest C u)) ->
 exists D,reach 5 (strip 1 (skipn (35-h) (nest C u))) 0 D /\ In 32 D.
Proof.
 intros tall off done.
 induction done as [C u goal|C D m u step size rest IH|C u t tick size rest IH];
 intros ms G child L low.
 - eexists;split;[constructor|].
   pose proof (hit_suffix (nest C u) (35-h) false ltac:(lia) goal) as J.
   replace (length (nest C u)-(35-h)) with 32 in J by lia. exact J.
 - assert (after:gplay (tpreds (S h)) (S h+2) B (ms++[m]) 0 D).
   { change (gplay (tpreds (S h)) (S h+2) B (ms++[m]) (0+0) D).
     eapply gplay_join;[exact G|]. eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor]. }
   assert (same:nest C u=nest D u).
   { unfold nest;rewrite (fixed _ _ _ _ (proj1 tall) off G),(fixed _ _ _ _ (proj1 tall) off after);auto. }
   pose proof (keep_child h b C m D u (proj1 tall)
     (or_intror (tree_move (S h) C D m u step size rest)) size step child) as next.
   rewrite same in *;exact (IH _ after next L low).
 - assert (T:toggle false (nest C u) (nest C t)) by (constructor;exact tick).
   pose proof (still_lit _ _ _ T low) as next.
   pose proof (proj1 (changing _ _ _ T 1)) as len.
   destruct (IH _ G child ltac:(lia) next) as (F&R&I).
   exists F;split;[|auto].
   destruct (suffix _ _ _ T (35-h)) as [->|(p&K)];[exact R|].
   eapply reach_step with (w:=0) (M:=0);[|exact R].
   apply (step_strip p _ _ K). exact (five_slots h b C t (proj1 tall) child size next).
Qed.

Lemma blank_strip u : load u=0 -> strip 1 u=[].
Proof. intro H;apply length_zero_iff_nil;rewrite strip_length;auto. Qed.

Theorem cannot_break h n b Q ms w :
 5<=h<=34 -> h+n=67 -> gplay (tpreds h) (h+2) [] ms w Q ->
 In 1 Q -> w<=1+(h-6) ->
 ~broken h b Q (repeat false n).
Proof.
 intros tall distance P R W (B&u&F&M&N&I&off&T).
 pose proof (nothing_high _ _ _ _ _ _ _ (proj1 tall) P R W M) as empty.
 pose proof (proj1 (crop _ _ _ _ _ _ M eq_refl)) as lengthEq.
 rewrite repeat_length in lengthEq.
 assert (bad:both B=false).
 { unfold both. apply andb_false_iff. destruct b;cbn [negb] in off;auto. }
 assert (low:1<=load (firstn (35-h) (nest B u))).
 { pose proof (load_parts (nest B u) (35-h)) as parts.
   assert (load (nest B u)<>0).
   { unfold nest;cbn [load]. destruct (held B) eqn:state;[lia|].
     exact (stranded h B (proj1 tall) bad state B u T [] (gplay_nil _ _ _)). }
   lia. }
 assert (child:paid_child h b B).
 { destruct (erase_strip _ _ _ _ _ _ M) as (xs&z&G&bound).
   assert (z=0) by lia;subst z. exists ms,w,Q,xs,F;auto. }
 destruct (final_run h b B B u tall bad T [] (gplay_nil _ _ _) child ltac:(lia) low)
    as (D&G&hit).
 rewrite (blank_strip _ empty) in G.
 pose proof (space_merge_upper_bound 5 0 32 ltac:(lia) (ex_intro _ D (conj G hit))).
 cbn in H;lia.
Qed.
Print Assumptions cannot_break.
