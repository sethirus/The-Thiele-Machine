(** A continuation before the last mark. Each tree move follows the
    ordinary board rules. A strip lift may be charged unconditionally,
    since we need only an upper bound on its projected price. *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_toll Cut Track Bridge Layout TreePrices FirstJump Retained.
Import ListNotations RelativeBranch LastPennyFloor TwoGuards ReservedBranch ConfinedPlay.

Inductive wipe : list bool -> list bool -> Prop :=
 | first u : wipe (true::u) (false::u)
 | later x u v : wipe u v -> wipe (x::u) (x::v).

Inductive moves (h:nat) : list nat -> list bool -> nat -> list nat -> list bool -> Prop :=
 | rest C u : moves h C u 0 C u
 | tree C u m D k r E v : gmstep (tpreds h) (h+2) C m D k ->
     length D+load u<=h+2 -> moves h D u r E v -> moves h C u (k+r) E v
 | along C u t r E v : toggle (held C) u t -> length C+load t<=h+2 ->
     moves h C t r E v -> moves h C u r E v
 | pay C u t r E v : wipe u t -> length C+load t<=h+2 ->
     moves h C t r E v -> moves h C u (S r) E v.

Definition play_to h n price :=
 exists ms w C r D v, gplay (tpreds h) (h+2) [] ms w C /\ In 1 C /\
 moves h C (repeat false n) r D v /\ w+r<=price /\ top (held D) v=true.

Lemma finish_path h C u : finish h C u ->
 exists D v,moves h C u 0 D v /\ top (held D) v=true.
Proof.
 induction 1 as [C u hit|C D m u H L T (F&v&P&hit)|C u t H L T (F&v&P&hit)].
 - exists C,u;split;[constructor|auto].
 - exists F,v;split;[eapply tree with (k:=0) (r:=0);eassumption|auto].
 - exists F,v;split;[eapply along;eassumption|auto].
Qed.
Lemma from_attempt h n price : attempt h n price -> play_to h n price.
Proof.
 intros (ms&w&C&P&B&R&T). destruct (finish_path _ _ _ T) as (D&v&G&A).
 exists ms,w,C,0,D,v;repeat split;auto;lia.
Qed.

Lemma free_finish h C u r E v : moves h C u r E v ->
 r=0 -> top (held E) v=true -> finish h C u.
Proof.
 induction 1;intros L K.
 - constructor;auto.
 - assert (k=0 /\ r=0) as [-> ->] by lia. eapply tree_move;eauto.
 - eapply stem_move;eauto.
 - lia.
Qed.

Lemma join_moves h C u k D v r E x :
 moves h C u k D v -> moves h D v r E x -> moves h C u (k+r) E x.
Proof.
 intros P;induction P;intro G;cbn;auto.
 - rewrite <-Nat.add_assoc;eapply tree;eauto.
 - eapply along;eauto.
 - apply pay with (t:=t);auto.
Qed.

Lemma erase_strip h C u k D v : moves h C u k D v ->
 exists ms w,gplay (tpreds h) (h+2) C ms w D /\ w<=k.
Proof.
 induction 1 as [C u|C u m D k r E v H L T (ms&w&P&B)|
   C u t r E v H L T IH|C u t r E v H L T (ms&w&P&B)].
 - exists [],0;split;[constructor|lia].
 - exists (m::ms),(k+w);split;[econstructor;eassumption|lia].
 - exact IH.
 - exists ms,w;split;[exact P|lia].
Qed.

Lemma tree_walk h C ms w D n : gplay (tpreds h) (h+2) C ms w D ->
 length C<=h+2 -> moves h C (repeat false n) w D (repeat false n).
Proof.
 induction 1;intros size;[constructor|].
 assert (L:length C1<=h+2) by (destruct H;cbn;try lia;pose proof (del_length_le v C);lia).
 eapply tree;[exact H|rewrite empty_load;lia|apply IHgplay;auto].
Qed.

Lemma held_width b C Q u :
 BoardFolding.image (rename b) (filter (inside b) C) Q ->
 NoDup Q -> occ (negb b) C=true ->
 length Q+load (nest C u)+1 <= length C+load u.
Proof.
 intros I N B.
 assert (size:length Q<=length (filter (inside b) C)).
 { rewrite <- (map_length (rename b) (filter (inside b) C)).
   apply NoDup_incl_length;auto. intros x X;apply I in X as (y&Y&E).
   apply in_map_iff;exists y;auto. }
 pose proof (count_split (inside b) C).
 rename B into other.
 unfold nest;cbn [load]. destruct (held C) eqn:K.
 - apply memb_spec in K;pose proof (one_and_other b C K other);lia.
 - pose proof (opposite_reserves b C other);lia.
Qed.
Lemma restrict_step h b C m D k Q :
 gmstep (tpreds (S h)) (S h+2) C m D k -> occ (negb b) C=true ->
 NoDup Q -> linked b C Q ->
 exists F, NoDup F /\ linked b D F /\
   (F=Q \/ exists a j,gmstep (tpreds h) (h+2) Q a F j /\ j<=k).
Proof.
 intros H B N I.
 assert (R:gplay (tpreds (S h)) (S h+2) C [m] (k+0) D) by (econstructor;[exact H|constructor]).
 assert (hold:reserved (inside b) 1 C [m]).
 { cbn [reserved];split;[destruct m;auto;intro;apply opposite_reserves;exact B|exact Logic.I]. }
 pose proof (held_outside_reduces_room _ _ (local_feeder h b) _ _ _ _ _ _ R hold) as S0.
 replace (S h+2-1) with (h+2) in S0 by lia.
 destruct (reindex _ _ _ _ _ _ _ S0 (trace_inside _ _) Q N I) as (ns&z&F&P&L&T&E).
 assert (z<=k) by (pose proof (single_budget b [m]);rewrite (count_all _ _ _ _ _ _ R) in H0;lia).
 exists F;split;[eapply gplay_nodup;eassumption|]. split;auto.
 pose proof (filter_length_le (fun m=>inside b (sq m)) [m]) as len.
 unfold branch_trace in L. destruct ns as [|a [|d ns]].
 - inversion P;auto.
 - right. inversion P as [|? ? ? j ? w ? act endplay];subst.
   inversion endplay;subst. exists a,j;split;[assumption|lia].
 - cbn [length] in L,len;lia.
Qed.

Lemma stays h C m D k b Q u :
 gmstep (tpreds (S h)) (S h+2) C m D k ->
 occ (negb b) C=true -> occ (negb b) D=true ->
 length D+load u<=S h+2 -> NoDup Q -> linked b C Q ->
 exists F z, NoDup F /\ linked b D F /\ z<=k /\ moves h Q (nest C u) z F (nest D u).
Proof.
 intros step live endLive space nd I.
 destruct (Nat.eq_dec (sq m) 1) as [root1|other].
 - assert (J:linked b D Q).
   { inversion step;subst;cbn [sq] in root1;subst v;unfold linked.
     - cbn [filter];rewrite root_off;exact I.
     - change (BoardFolding.image (rename b) (branch_board (inside b) (del 1 C)) Q).
       rewrite filtered_del,root_off;exact I.
     - change (BoardFolding.image (rename b) (branch_board (inside b) (del 1 C)) Q).
       rewrite filtered_del,root_off;exact I. }
   exists Q,k;split;[assumption|];split;[assumption|];split;[lia|].
   assert (fit:length Q+load (nest D u)<=h+2) by
      (pose proof (held_width b D Q u J nd endLive);lia).
   destruct k.
   + destruct (first_bit h m C D b Q u step root1 I) as [_ T].
     eapply along;[exact T|exact fit|constructor].
   + inversion step;subst. cbn [sq] in root1;subst v.
     assert (held C=true) as on by (apply memb_spec;auto).
     assert (held (del 1 C)=false) as off by (apply memb_false;intro J0;apply in_del in J0;tauto).
     eapply pay;[|exact fit|constructor]. unfold nest;rewrite on,off;constructor.
 - assert (same:nest C u=nest D u).
   { unfold nest,held;f_equal;inversion step;subst;cbn [sq] in other;symmetry.
     - apply TriangleFive.add_member;auto.
     - apply TriangleFive.lift_member;auto.
     - apply TriangleFive.lift_member;auto. }
   rewrite same. destruct (restrict_step h b C m D k Q step live nd I) as (F&N&J&A).
   destruct A as [->|(a&j&P&bound)].
   + exists Q,0;split;[auto|];split;[auto|];split;[lia|constructor].
   + exists F,(j+0);split;[auto|];split;[auto|];split;[lia|].
     eapply tree;[exact P|pose proof (held_width b D F u J N endLive);lia|constructor].
Qed.
