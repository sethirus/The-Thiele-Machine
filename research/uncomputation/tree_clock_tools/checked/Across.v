(* One finite obstruction propagates to every higher fork. *)
From Coq Require Import Arith Lia Bool PArith.
Require Import ch22_tree_floors TreeView Crossing Recover Watch Exchange Fold Lower5_7.

Lemma no_marked h s g : valid h s g -> every (fun _ r=>negb (marked r)) g=true ->
 forall p,small h s p -> top p=true -> False.
Proof.
 intros [rep [start M]] H p [n T] A.
 assert (P:forall i x y t,rep x i -> trip s x t y -> top y=true -> False).
 { intros i x y t R W;induction W in i,R|-*;
   destruct (M _ _ R) as (z&G&[_ E]&D).
   - rewrite E. pose proof (every_get _ _ _ _ H G). cbn in H0. congruence || destruct (marked z);discriminate.
   - match goal with Q:tick _ _ |- _ =>
       destruct (D _ Q ltac:(assumption)) as (j&_&U); exact (IHW j U) end. }
 exact (P _ _ _ _ (start 0) T A).
Qed.

Theorem exclude h : 5<=h -> forall p,small h (h+2) p -> top p=true -> False.
Proof.
 induction h as [|h IH];[lia|]. intro H.
 destruct (Nat.eq_dec h 4) as [->|N].
 - exact (no_marked _ _ _ l5 no_hit).
 - intros p [t T]. apply (wait_case h (h+2) (IH ltac:(lia)) _ (proj1 (initial (S h)))
     ltac:(rewrite (proj2 (initial (S h)));lia) ltac:(reflexivity) _ _ T).
Qed.
Print Assumptions exclude.

Theorem across h : 7<=h ->
 let k:=h-1 in let a:=h+3 in let N:=tree_size h in
 forall t,(exists ms,legal N (heap_kids N) a empty ms /\ run empty ms 0=true /\ length ms<=t)
 <->
 exists c r,attains k a 1 c /\ attains k (a-1) (a-2) r /\ S (c+r)<=t.
Proof.
 destruct h as [|[|h]];try lia.
 intro H. cbv zeta.
 replace (S (S h)-1) with (S h) by lia.
 replace (S (S h)+3-1) with (S (S (h+2))) by lia.
 replace (S (S h)+3-2) with (S (h+2)) by lia.
 replace (S (S h)+3) with (S (S (S (h+2)))) by lia.
 exact (factor h (h+2) (exclude h ltac:(lia))).
Qed.
Print Assumptions across.
