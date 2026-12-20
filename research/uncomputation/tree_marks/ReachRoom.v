(* ReachRoom.v: first visits in a room that holds as many pennies as
   there are leaves.

   A first visit to the root is a play from the empty board to any board
   holding the root. On the tree of height h + 1, with a = 2^(h+1) leaves
   and N = 2a - 1 sites, every site has to be placed at some point, and
   every placement not still on the final board was lifted again. The
   final board holds at most min(S, N) pennies. So every visit, with any
   number of marks, takes at least 2N - min(S, N) moves (reach_floor).
   When S >= a, LeafDrop.fill reaches the root in exactly that many moves
   with no mark at all (reach_build). So in those rooms the least visit
   time is the same for every budget, and every extra mark saves nothing
   (reach_savings_vanish). *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier Splice Diminish BigRoom LeafDrop.
Import ListNotations.

Section Reach.
Variable h : nat.
Local Notation tree := (tpreds (S h)).
Local Notation a := (2^(S h)).

Definition reaches s m t :=
 (exists w k B, gplay tree s [] w k B /\ In 1 B /\ k<=m /\ length w=t) /\
 (forall w k B, gplay tree s [] w k B -> In 1 B -> k<=m -> t<=length w).

Lemma reaches_unique s m t t' : reaches s m t -> reaches s m t' -> t=t'.
Proof.
 intros [(w&k&B&P&I&K&<-) L] [(w'&k'&B'&P'&I'&K'&<-) L'].
 specialize (L _ _ _ P' I' K'). specialize (L' _ _ _ P I K). lia.
Qed.

Theorem reach_floor s w k B : gplay tree s [] w k B -> In 1 B ->
 2*(2*a-1) - Nat.min s (2*a-1) <= length w.
Proof.
 intros P I1.
 assert (Held:forall v, In v B -> In v (placed w)).
 { intros v V. destruct (gplay_held _ _ _ _ _ _ _ P V) as [[]|[I _]];auto. }
 assert (A:forall x y, In x (placed w) -> child tree x y -> In y (placed w)).
 { intros x y X E. destruct (past _ _ _ _ _ _ P x X y E) as [[]|W];auto. }
 assert (I:In 1 (placed w)) by (apply Held;exact I1).
 pose proof (left_branch h) as L. pose proof (right_branch h) as R.
 destruct L as [_ [H J]]. destruct R as [_ [H' U]].
 assert (Y:forall x, In x (nodes h 2) -> In x (placed w)) by (apply J;eauto).
 assert (Z:forall x, In x (nodes h 3) -> In x (placed w)) by (apply U;eauto).
 assert (Sub:incl (1::nodes h 2++nodes h 3) (placed w)).
 { intros x [<-|X];[exact I|]. apply in_app_iff in X;destruct X;auto. }
 assert (ND1:NoDup (1::nodes h 2++nodes h 3)) by exact (distinct (S h) 1 ltac:(lia)).
 pose proof (NoDup_incl_length ND1 Sub) as LP. rewrite whole_size in LP.
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)) as Cn. cbn [length] in Cn.
 pose proof (gplay_within _ _ _ _ _ _ P ltac:(cbn;lia)) as Wn.
 pose proof (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _)) as ND.
 pose proof (NoDup_incl_length ND Held) as BP.
 lia.
Qed.

Theorem reach_build s : 1<=h -> a<=s ->
 exists w B, gplay tree s [] w 0 B /\ In 1 B /\ length w = 2*(2*a-1) - Nat.min s (2*a-1).
Proof.
 intros H1 S0. assert (E:a=2*2^h) by (rewrite Nat.pow_succ_r';lia).
 assert (Q:1<=2^h) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero;lia).
 remember (Nat.min s (2*a-1)+1) as T eqn:TE.
 assert (X:xreach h s [] (seq 1 (T-1)) (4*2^h-1+(4*2^h-T))).
 { rewrite E in TE,S0. apply fill;lia. }
 destruct (play_of h s _ _ X) as (w&D&P&L&N&Sm).
 exists w,D. split;[exact P|]. split;[apply Sm;rewrite in_seq;lia|]. rewrite L. lia.
Qed.

Theorem reach_exact s m : 1<=h -> a<=s -> reaches s m (2*(2*a-1) - Nat.min s (2*a-1)).
Proof.
 intros H1 S0. split.
 - destruct (reach_build s H1 S0) as (w&B&P&I&L). exists w,0,B. split;[exact P|]. split;[exact I|].
   split;[lia|exact L].
 - intros w k B P I _. exact (reach_floor s w k B P I).
Qed.

Theorem reach_savings_vanish s m t0 t1 t2 : 1<=h -> a<=s ->
 reaches s m t0 -> reaches s (S m) t1 -> reaches s (S (S m)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros H1 S0 R0 R1 R2.
 rewrite (reaches_unique _ _ _ _ R0 (reach_exact s m H1 S0)).
 rewrite (reaches_unique _ _ _ _ R1 (reach_exact s (S m) H1 S0)).
 rewrite (reaches_unique _ _ _ _ R2 (reach_exact s (S (S m)) H1 S0)). lia.
Qed.
End Reach.
Print Assumptions reach_floor.
Print Assumptions reach_exact.
Print Assumptions reach_savings_vanish.
