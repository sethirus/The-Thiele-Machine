(* Check edge and supply prices on the binary card table itself. The
   numbered route theorem expects a check over all natural addresses,
   including zero and holes in the table. Neither address is skipped. *)
From Coq Require Import List Bool Arith PArith NArith Lia.
Require Import Fold VisitCards Supply Distances.
Import ListNotations.
Module CardDistances.
Definition prices := nat -> table N.
Definition cost (g:graph) (p:prices) k i :=
 match get g i with
 | None=>0%N
 | Some _=>match get (p k) i with Some x=>x | None=>0%N end
 end.
Definition bill g p k i := N.to_nat (cost g p k (Pos.of_nat i)).
Definition load (g:graph) i := match get g i with Some r=>used r | None=>0 end.

Section GraphCheck.
Variables (g:graph) (lim:positive) (p:prices).
Definition edges_ok cap k (i:positive) (r:row) :=
 let top:=N.succ (cost g p k i) in
 forallb (fun j=> Pos.ltb j lim &&
   ((cap <? load g j) || N.leb (cost g p k j) top)) (edges r).
Definition link_ok cap (cs:cuts) i r :=
 edges_ok cap (length cs) i r &&
 match cs with
 | []=>true
 | (n,_)::tail=>(n <? used r) || N.leb (cost g p (length tail) i) (cost g p (length cs) i)
 end.
Fixpoint checks cap (cs:cuts) :=
 every (link_ok cap cs) g &&
 match cs with []=>true | (_,s)::tail=>checks s tail end.

Lemma edges_sound cap k c r :
 edges_ok cap k (Pos.of_nat c) r = true ->
 lookup g c = r ->
 move_test (weight g) (next g) (Pos.to_nat lim) (bill g p) cap k c=true.
Proof.
 intros H R. unfold edges_ok in H. unfold move_test,next. rewrite R.
 apply forallb_forall. intros d M. apply in_map_iff in M as [j [<- G]].
 apply forallb_forall with (x:=j) in H;auto.
 apply andb_true_iff in H as [A B]. apply andb_true_iff. split.
 - now apply Nat.ltb_lt,Pos2Nat.inj_lt,Pos.ltb_lt.
 - unfold weight,lookup,bill. rewrite Pos2Nat.id.
   apply orb_true_iff in B as [L|C];apply orb_true_iff.
   + left. unfold load in L. destruct (get g j);exact L.
   + right. apply Nat.leb_le. apply N.leb_le in C.
     rewrite <-N2Nat.inj_succ. lia.
Qed.

Theorem sound cap cs : checks cap cs=true ->
 Distances.check (weight g) (next g) (Pos.to_nat lim) (bill g p) cap cs=true.
Proof.
 induction cs as [|[n s] tail IH] in cap|-*;cbn [checks Distances.check];
 rewrite !andb_true_iff; intros [A B]; split;try reflexivity;try now apply IH.
 - apply forallb_forall. intros c _.
   destruct (get g (Pos.of_nat c)) as [r|] eqn:E.
   + apply andb_true_iff. split;[|reflexivity].
     apply (edges_sound _ _ _ r);[|unfold lookup;now rewrite E].
     pose proof (every_get _ _ _ _ A E) as W. unfold link_ok in W. now apply andb_true_iff in W as [W _].
   + unfold move_test,next,lookup. now rewrite E.
 - apply forallb_forall. intros c _.
   destruct (get g (Pos.of_nat c)) as [r|] eqn:E.
   + pose proof (every_get _ _ _ _ A E) as W.
     unfold link_ok in W. apply andb_true_iff in W as [X Y].
     apply andb_true_iff. split.
     * apply (edges_sound _ _ _ r);[exact X|unfold lookup;now rewrite E].
     * apply orb_true_iff in Y as [L|C];apply orb_true_iff.
       -- left. unfold weight,lookup. now rewrite E.
       -- right. apply N.leb_le in C. apply Nat.leb_le. unfold bill. lia.
   + unfold move_test,next,weight,lookup,bill,cost. rewrite E. reflexivity.
Qed.
End GraphCheck.
End CardDistances.
Print Assumptions CardDistances.sound.

(* Include both a real hole and the alias of the empty card at zero.
   The top price may rise by one on a move, never on a free change. *)
Module PriceControls.
Import CardDistances.
Definition pair a b : table N :=
 Node (Some a) (Node (Some b) End End) End.
Definition regular : prices := fun _=>pair 0%N 1%N.
Definition jumps : prices := fun k=>if k=?0 then pair 1%N 1%N else regular k.
Definition high : prices := fun _=>pair 0%N 2%N.
Definition holes : prices :=
 fun k=>Node (Some 0%N) (Node (Some 1%N) End End)
   (Node (Some (if k=?0 then 1%N else 0%N)) End End).
Example controls :
 checks leaves 4 regular 1 [(0,1)] = true /\
 checks leaves 4 jumps 1 [(0,1)] = false /\
 checks leaves 4 high 1 [] = false /\
 checks leaves 4 high 0 [] = true /\
 checks leaves 2 regular 1 [] = false /\
 checks leaves 4 holes 1 [(0,1)] = true /\
 bill leaves holes 0 3 = 0 /\ bill leaves jumps 0 0 = 1.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example includes_holes :
 Distances.check (weight leaves) (next leaves) 4 (bill leaves holes) 1 [(0,1)] = true.
Proof. exact (sound leaves 4%positive holes 1 [(0,1)] eq_refl). Qed.
End PriceControls.
Print Assumptions PriceControls.controls.
Print Assumptions PriceControls.includes_holes.
