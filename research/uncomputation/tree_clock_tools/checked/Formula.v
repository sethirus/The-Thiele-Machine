(* A clean parent certifies the optimality of all three terms of
   the clean formula if the terms have the displayed witnesses. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch22_tree_floors TreeView Fold Crossing Recover Watch Exchange
  Fast Meeting Savings.
Import Trade.
Module Terms.

Definition joint h r n :=
 exists i j x,came h (S r) i x /\ came h r j x /\ top x=true /\ i+j=n.
Definition best (P:nat->Prop) n := P n /\ forall m,P m -> n<=m.

Lemma put h r a b m :
 clean h (S (S r)) a -> clean h (S r) b -> joint h r m ->
 clean (S h) (S (S r)) (a+b+1+m).
Proof.
 intros A B (i&j&x&X&Y&T&Z).
 replace (a+b+1+m) with (S (a+i)+(j+b)) by lia.
 exact (assemble h r (S (S r)) (S r) _ _ _ _ _ ltac:(lia) ltac:(lia) A B X Y T).
Qed.

Definition formula h r a b m cost :=
 cost=a+b+1+m /\
 best (clean h (S (S r))) a /\ best (clean h (S r)) b /\ best (joint h r) m.

Lemma terms h r a b m cost :
 clean h (S (S r)) a -> clean h (S r) b -> joint h r m ->
 cost=a+b+1+m ->
 (forall t,clean (S h) (S (S r)) t -> cost<=t) ->
 formula h r a b m cost.
Proof.
 intros A B M E L. split;[auto|]. split.
 - split;[exact A|]. intros t T. pose proof (L _ (put h r _ _ _ T B M));lia.
 - split;split;auto.
   + intros t T. pose proof (L _ (put h r _ _ _ A T M));lia.
   + intros t T. pose proof (L _ (put h r _ _ _ A B T));lia.
Qed.
Print Assumptions terms.

Definition endpoint h w := view h 0 (run empty w).
Definition checked h s w :=
 check_count (tree_size h) (heap_kids (tree_size h)) s empty 0 w.
Lemma path h s w : checked h s w=true ->
 came h s (length w) (endpoint h w).
Proof.
 intro H. apply to_trip;[unfold held;rewrite filter_empty;lia|exact (start_count _ _ _ _ H)].
Qed.

Lemma four h r a b m cost (A B X Y:list nat) :
 checked h (S (S r)) A=true -> checked h (S r) B=true ->
 checked h (S r) X=true -> checked h r Y=true ->
 load (endpoint h A)=1 -> top (endpoint h A)=true ->
 load (endpoint h B)=1 -> top (endpoint h B)=true ->
 top (endpoint h X)=true -> endpoint h X=endpoint h Y ->
 length A=a -> length B=b -> length X+length Y=m -> cost=a+b+1+m ->
 (forall t,clean (S h) (S (S r)) t -> cost<=t) ->
 formula h r a b m cost.
Proof.
 intros P Q R V LA TA LB TB TX XY <- <- <- E.
 apply terms;[| | |exact E].
 - exists (endpoint h A);split;[apply path;auto|auto].
 - exists (endpoint h B);split;[apply path;auto|auto].
 - exists (length X),(length Y),(endpoint h X).
   split;[apply path;auto|]. split;[rewrite XY;apply path;auto|auto].
Qed.
Print Assumptions four.
End Terms.
