(* SCOPE NOTE: standalone proof scope. These inequalities concern two numerical
   sequences. The split hypotheses must be checked separately before
   applying them to a tree with charged erasures. *)
(* Two consecutive savings can be compared without assuming that the
   middle optimum can itself be split. The first feasible child budgets
   may differ, and the calculation uses no values below either one. *)
From Coq Require Import Arith Lia.

Definition diminishing (f:nat->nat) lo hi :=
 forall i, lo<=i -> i+2<=hi -> f (i+1)+f (i+1)<=f i+f (i+2).

Lemma transfer f lo hi a b :
 diminishing f lo hi -> lo<=a -> a+2<=b -> b<=hi ->
 f (a+1)+f (b-1)<=f a+f b.
Proof.
 intros D L A B. induction b as [|b IH]; [lia|].
 replace (S b-1) with b by lia.
 destruct (Nat.eq_dec (a+1) b) as [E|E].
 - subst b. specialize (D a L ltac:(lia)).
   replace (S (a+1)) with (a+2) by lia. lia.
 - specialize (IH ltac:(lia) ltac:(lia)).
   specialize (D (b-1) ltac:(lia) ltac:(lia)).
   replace (b-1+1) with b in D by lia.
   replace (b-1+2) with (S b) in D by lia. lia.
Qed.

Section Crossing.
Variables L R : nat -> nat.
Variables lmin lmax rmin rmax : nat.
Definition split m t :=
 exists a b, lmin<=a<=lmax /\ rmin<=b<=rmax /\
             a+b+1=m /\ L a+R b+2=t.
Definition below_splits m t := forall u, split m u -> t<=u.

Theorem middle m x y z :
 diminishing L lmin lmax -> diminishing R rmin rmax ->
 split m x -> below_splits (m+1) y -> split (m+2) z ->
 y+y<=x+z.
Proof.
 intros DL DR (a&b&A&B&N&X) H (c&d&C&D&M&Z).
 destruct (le_dec (a+2) c) as [G|G].
 - pose proof (transfer L lmin lmax a c DL ltac:(lia) G ltac:(lia)).
   assert (y<=L (a+1)+R b+2) by (apply H;exists (a+1),b;lia).
   assert (y<=L (c-1)+R d+2) by (apply H;exists (c-1),d;lia). lia.
 - destruct (le_dec (b+2) d) as [K|K].
   + pose proof (transfer R rmin rmax b d DR ltac:(lia) K ltac:(lia)).
     assert (y<=L a+R (b+1)+2) by (apply H;exists a,(b+1);lia).
     assert (y<=L c+R (d-1)+2) by (apply H;exists c,(d-1);lia). lia.
   + assert (y<=L a+R d+2) by (apply H;exists a,d;lia).
     assert (y<=L c+R b+2) by (apply H;exists c,b;lia). lia.
Qed.

Corollary obstruction m x y z :
 diminishing L lmin lmax -> diminishing R rmin rmax ->
 below_splits (m+1) y -> x+z<y+y ->
 ~(split m x /\ split (m+2) z).
Proof.
 intros A B C D [E F]. pose proof (middle m x y z A B E C F). lia.
Qed.
End Crossing.

(* Budget zero needs its own comparison. Constant child costs of 1
   make a split cost 4 from one mark on. An unsplit play taking 3
   at budget two can break diminishing returns at 0, 1, 2. *)
Example zero_boundary :
 let f:=fun _:nat=>1 in
 diminishing f 0 2 /\ split f f 0 2 0 2 1 4 /\
 below_splits f f 0 2 0 2 1 4 /\
 ~split f f 0 2 0 2 0 4 /\ 4+3<4+4.
Proof.
 cbn. split;[unfold diminishing;lia|]. split;[exists 0,0;lia|].
 split;[intros u (a&b&A&B&C&D);lia|]. split;[intros (a&b&A&B&C&D);lia|lia].
Qed.
Print Assumptions middle.
Print Assumptions obstruction.
Print Assumptions zero_boundary.
