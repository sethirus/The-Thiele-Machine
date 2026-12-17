(* Check a branch's quoted price on every possible visit, including
   paths that first return to the empty branch. *)
From Coq Require Import List Arith Lia Bool PArith.
Require Import ch22_tree_floors TreeView Fold Weave Supply Offers Drawer VisitCards
 Distances VisitPairs VisitCut VisitBranch.
Import ListNotations.

(* Retain the first cap even when it equals the stock. The initial
   zero-price row absorbs any prefix before the last empty board.
   Each later change is at the number of entries already consumed. *)
Fixpoint changes i last (p:list nat) : cuts :=
 match p with
 | []=>[]
 | b::q=> if last=?b then changes (S i) b q else (i,b)::changes (S i) b q
 end.
Definition limits p : cuts :=
 match p with []=>[] | a::q=>(0,a)::changes 1 a q end.

Lemma listed_change i last p j b : In (j,b) (changes i last p) ->
 exists k,k<length p /\ j=i+k /\ nth k p 0=b.
Proof.
 induction p as [|a p IH] in i,last|-*;[cbn;tauto|].
 cbn [changes]. intro W.
 assert (E:(i,a)=(j,b) \/ In (j,b) (changes (S i) a p))
  by (destruct (last=?a);[right;auto|exact W]).
 destruct E as [E|E].
 - inversion E;subst. exists 0;cbn;auto with arith.
 - destruct (IH (S i) a E) as (k&K&J&B).
   exists (S k);cbn;intuition lia.
Qed.

Lemma drop_at p i n : In (i,n) (limits p) -> i<length p /\ nth i p 0=n.
Proof.
 destruct p as [|a p];[cbn;tauto|]. intros [E|E].
 - inversion E;subst;cbn;auto with arith.
 - destruct (listed_change _ _ _ _ _ E) as (k&K&->&B);cbn;auto with arith.
Qed.

Fixpoint legal_limits i s (cs:cuts) : bool :=
 match cs with
 | []=>true
 | (j,n)::rest => (i<=?j)&&(j<=?n)&&(n<=?s)&&legal_limits j n rest
 end.
Lemma ordered_limits i s cs : legal_limits i s cs=true -> ordered i s cs.
Proof.
 induction cs as [|[j n] cs IH] in i,s|-*;[cbn;auto|].
 cbn [legal_limits ordered]. rewrite !andb_true_iff,!Nat.leb_le;intuition.
Qed.

Definition menu_ok s (prices:list ticket) :=
 forallb (fun item=>legal_limits 0 s (limits (snd item))) prices.
Example sorted11 : menu_ok 11 Replay11.prices=true.
Proof. vm_compute;reflexivity. Qed.
Example sorted12 : menu_ok 12 Replay12.prices=true.
Proof. vm_compute;reflexivity. Qed.

Lemma obeys_supply xs p s : under s xs -> obey xs p -> passes s (limits p) xs.
Proof.
 intros A B;split;[exact A|].
 intros i n I u P. destruct (drop_at _ _ _ I) as [L E].
 rewrite <- E. eapply Nat.le_trans;[apply entry_bound;exact P|exact (B i L)].
Qed.

Lemma within s x y t xs : VisitCut.trip s x y t xs -> under s xs.
Proof. induction 1;intros u [<-|I];auto;try contradiction;apply IHtrip;auto. Qed.

(* A table is an integer potential. No shortest-path algorithm has
   to be trusted, and one can reuse the same graph for every ticket. *)
Definition certifies s g size (item:ticket) (price:nat->nat->nat) :=
 let cs:=limits (snd item) in
 price (length cs) 1=0 /\
 Distances.check (weight g) (next g) size price s cs=true /\
 forall c,c<size -> finish g c=true -> weight g c=length (snd item) ->
   fst item <= price 0 c.

Theorem all_prices h s g size cap prices :
 valid h s g -> 1<size -> weight g 1=0 ->
 menu_ok s prices=true ->
 (forall item,In item prices -> exists price,certifies s g size item price) ->
 VisitBranch.lower h s cap prices.
Proof.
 intros V A Z OK C i z t xs T R P D k p I L O.
 destruct (follow _ _ _ _ _ _ _ V T) as (c&path&count&root).
 destruct (Distances.forward _ _ _ _ _ path) as (tail&E&sequence).
 destruct (C (k,p) I) as (price&start&check&endrow).
 unfold menu_ok in OK. apply forallb_forall with (x:=(k,p)) in OK;[|exact I].
 cbn [fst snd] in start,check,endrow,OK.
 pose proof (obeys_supply xs p s (within _ _ _ _ _ T) O) as fits.
 rewrite E in fits.
 apply (proj1 (schedule 0 s (limits p) 0 tail (ordered_limits _ _ _ OK) ltac:(lia))) in fits.
 replace 0 with (weight g 1) in fits by auto.
 destruct (Distances.lower _ _ _ _ _ _ _ _ _ _ check A sequence fits) as [lo hi].
 specialize (endrow c lo ltac:(congruence) ltac:(congruence));lia.
Qed.
Print Assumptions all_prices.

Lemma blank_weight h s g : valid h s g -> weight g 1=0.
Proof.
 intros [rep [start move]]. destruct (move _ _ (start 0)) as (r&G&[U _]&_).
 unfold weight. change 1 with (Pos.to_nat xH).
 rewrite (read_row _ _ _ G),<-U. exact (proj2 (proj2 (clear_row h 0))).
Qed.

Theorem priced11 g bound drawers size :
 valid 5 11 g -> 1<size ->
 Drawer.check 1 bound 251 11 (weight g) (next g) (VisitBranch.ready 11 g)
   drawers Replay11.offers=true ->
 (forall item,In item Replay11.prices -> exists price,certifies 11 g size item price) ->
 forall ms,legal 127 (heap_kids 127) 11 empty ms -> run empty ms 0=true -> 369<=length ms.
Proof.
 intros V A D T. eapply first11;[exact V|exact D|].
 exact (all_prices _ _ _ _ _ _ V A (blank_weight _ _ _ V) sorted11 T).
Qed.
Theorem priced12 g bound drawers size :
 valid 5 12 g -> 1<size ->
 Drawer.check 1 bound 227 12 (weight g) (next g) (VisitBranch.ready 12 g)
   drawers Replay12.offers=true ->
 (forall item,In item Replay12.prices -> exists price,certifies 12 g size item price) ->
 forall ms,legal 127 (heap_kids 127) 12 empty ms -> run empty ms 0=true -> 344<=length ms.
Proof.
 intros V A D T. eapply first12;[exact V|exact D|].
 exact (all_prices _ _ _ _ _ _ V A (blank_weight _ _ _ V) sorted12 T).
Qed.
Print Assumptions priced11.
Print Assumptions priced12.
