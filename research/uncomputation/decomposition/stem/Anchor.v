(** A successful suffix must always have a penny outside either child.
    Before the last mark, both children still occupy room.
    Afterwards a bare parent and an empty stem would strand the play. *)
From Coq Require Import Arith List Lia Bool.
Require Import ch22_toll Cut Track Bridge Mixed.
Import ListNotations RelativeBranch LastPennyFloor TwoGuards ReservedBranch ConfinedPlay.

Lemma unlit u : load u=0 ->
 top false u=false /\ forall v,~toggle false u v.
Proof.
 induction u as [|[|] u IH];cbn [load top];intro E.
 - split;[auto|intros v T;inversion T].
 - discriminate.
 - destruct (IH E) as [A B]. split;auto. intros v T;inversion T;subst;eapply B;eassumption.
Qed.

Lemma stranded h A : 5<=h -> both A=false -> held A=false ->
 forall C u, finish (S h) C u ->
 forall ms,gplay (tpreds (S h)) (S h+2) A ms 0 C -> load u<>0.
Proof.
 intros high empty off C u T.
 assert (no:forall ms C, gplay (tpreds (S h)) (S h+2) A ms 0 C -> held C=false).
 { intros ms D G;unfold held;apply memb_false.
   replace (S h+2) with (h+3) in G by lia.
   unfold held in off;apply memb_false in off.
   rewrite (ReleasedSide.frozen_parent _ _ _ _ high empty G);auto. }
 induction T as [C u Y|C D m u step size R IH|C u t step size R IH];intros ms G L.
 - rewrite (no _ _ G),(proj1 (unlit u L)) in Y;discriminate.
 - refine (IH (ms++[m]) _ L).
   change (gplay (tpreds (S h)) (S h+2) A (ms++[m]) (0+0) D).
   eapply gplay_join;[exact G|]. eapply gplay_cons with (w:=0) (M:=0);[exact step|constructor].
 - rewrite (no _ _ G) in step;exact (proj2 (unlit u L) t step).
Qed.

Definition live h C u := guarded h C \/ finish (S h) C u.

Lemma sheltered h C u b : 5<=h -> live h C u ->
 1<=outside_count (inside b) C+load u.
Proof.
 intros tall ok. destruct (both C) eqn:B.
 - pose proof (opposite_reserves b C (both_side _ _ B));lia.
 - destruct ok as [guard|T];[pose proof (now_both _ _ guard);congruence|].
   destruct (held C) eqn:on.
   + unfold held in on;apply memb_spec in on.
     assert (In 1 (filter (fun v=>negb (inside b v)) C)) by
       (apply filter_In;split;[assumption|rewrite root_off;auto]).
     unfold outside_count;destruct (filter _ C);[contradiction|cbn [length];lia].
   + pose proof (stranded h C tall B on C u T [] (gplay_nil _ _ _));lia.
Qed.

(** A child which has never been charged since it held its root. *)
Definition intact h b C :=
 exists A ms F, tidy h A /\ length A<=h+2 /\ In 1 A /\
   gplay (tpreds h) (h+2) A ms 0 F /\ linked b C F.

Lemma cannot_vanish h b C : 5<=h -> intact h b C -> occ b C=true.
Proof.
 intros high (A&ms&F&T&L&R&P&I).
 destruct (occ b C) eqn:E;auto;exfalso.
 assert (F=[]).
 { destruct F;auto. exfalso.
   assert (In n (n::F)) by (left;auto). apply I in H as (x&X&_).
   rewrite (filtered_empty _ _ E) in X;contradiction. }
 subst F. destruct (gplay_back _ _ _ _ _ _ P eq_refl T L [] (NoDup_nil _) (sameb_refl _))
   as (xs&D&G&_&J).
 pose proof (no_free_root_above_five h high _ _ _ G (proj2 (J 1) R));lia.
Qed.

Lemma intact_start h b ms w C :
 gplay (tpreds (S h)) (S h+2) [] ms w C ->
 In (root b) C -> occ (negb b) C=true -> intact h b C.
Proof.
 intros P R O. exists (subboard b C),[],(subboard b C).
 pose proof (projected_size b C).
 pose proof (count_split (inside b) C).
 pose proof (opposite_reserves b C O).
 pose proof (segment_end_space _ _ _ _ _ _ P (Nat.le_0_l _)).
 split;[eapply projected_tidy;exact P|]. split;[lia|].
 split;[eapply image_root;[apply initial_image|exact R]|].
 split;[constructor|apply initial_image].
Qed.

Lemma intact_step h b C m D u :
 5<=h -> live h C u -> length D+load u<=S h+2 ->
 gmstep (tpreds (S h)) (S h+2) C m D 0 ->
 intact h b C -> intact h b D.
Proof.
 intros high ok room step (A&ms&F&T&L&R&P&I).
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
   (gplay_nodup _ _ _ _ _ _ P (proj1 T)) I) as (ns&z&Q&Z&_&B&J).
 assert (z=0) by (inversion step;subst;cbn [branch_marks] in B;lia).
 subst z;exists A,(ms++ns),Q. split;[exact T|]. split;[exact L|]. split;[exact R|].
 split;[exact (gplay_join _ _ _ _ _ _ _ _ _ P Z)|exact J].
Qed.
