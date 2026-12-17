(* Look up a price without trying every correction at each predecessor.
   Only invariance under exchanging branches matters for the key. A
   collision is resolved by testing equivalence in the bucket. *)
From Coq Require Import List Bool PArith Arith.
Require Import TreeView Fold Supply BoardSwap LocalRaises Raised.
Import ListNotations LocalCosts.
Module Bucket.
Fixpoint cat (a b:positive) :=
 match a with xH=>b | xO u=>xO (cat u b) | xI u=>xI (cat u b) end.
Definition tag b v := if b:bool then xI v else xO v.
Definition merge b l r := tag b (cat (Pos.min l r) (Pos.max l r)).
Fixpoint key t :=
 match t with
 | tip b=>tag b xH
 | fork b x y=>merge b (key x) (key y)
 end.
Lemma same_key x y : alike x y -> key x=key y.
Proof.
 induction 1;cbn [key];try congruence.
 unfold merge. rewrite IHalike1,IHalike2,Pos.min_comm,Pos.max_comm;reflexivity.
Qed.

Definition boxes:=Fold.table (list entry).
Definition unpack (t:boxes) p := match get t p with Some xs=>xs | None=>[] end.
Fixpoint put (t:boxes) (p:positive) (v:list entry) : boxes :=
 let '(a,l,r) := match t with End=>(None,End,End) | Node x y z=>(x,y,z) end in
 match p with
 | xH=>Node (Some v) l r
 | xO i=>Node a (put l i v) r
 | xI i=>Node a l (put r i v)
 end.
Lemma read_put p : forall t q v, unpack (put t p v) q =
   if Pos.eqb p q then v else unpack t q.
Proof.
 unfold unpack. induction p;intros [|a l r] [q|q|] v;cbn;auto.
Qed.
Fixpoint bank xs : boxes :=
 match xs with
 | []=>End
 | e::ys=>let t:=bank ys in let p:=key (fst e) in put t p (e::unpack t p)
 end.
Definition price t x := lift (unpack t (key x)) x.
Theorem value xs x : price (bank xs) x=lift xs x.
Proof.
 unfold price. induction xs as [|[y d] xs IH];[reflexivity|].
 cbn [bank fst]. rewrite read_put.
 destruct (Pos.eqb (key y) (key x)) eqn:E.
 - apply Pos.eqb_eq in E. rewrite E. cbn [lift]. now rewrite IH.
 - cbn [lift]. destruct (LocalCosts.eqb x y) eqn:F;auto.
   apply eqb_yes in F. rewrite (same_key x y F), Pos.eqb_refl in E. discriminate.
Qed.

Definition ask t k y d : list request :=
 if d <=? price t y then [] else [(k,(y,d))].
Definition adjacent t k s (e:entry) :=
 flat_map (fun y=>if load y <=? s then ask t k y (pred (snd e)) else []) (moves (fst e)).
Definition drop t k i (e:entry) :=
 if load (fst e) <=? i then ask t (S k) (fst e) (snd e) else [].
Fixpoint requests (rows:nat->list entry) stock (cs:cuts) : list request :=
 let k:=length cs in
 let t:= bank (rows k) in
 flat_map (adjacent t k stock) (rows k) ++
 match cs with
 | []=>[]
 | (i,s)::rest=>flat_map (drop t (length rest) i) (rows (length rest)) ++ requests rows s rest
 end.

Lemma all_same {A B:Type} (f g:A->list B) xs :
 (forall x,f x=g x) -> flat_map f xs=flat_map g xs.
Proof. intro E. induction xs;cbn;congruence. Qed.
Lemma move_same rows k s :
 flat_map (adjacent (bank (rows k)) k s) (rows k)=
 flat_map (neighbours rows k s) (rows k).
Proof.
 apply all_same. intro e. unfold adjacent,neighbours.
 apply all_same. intro y. unfold ask,need,charge. now rewrite value.
Qed.
Theorem same rows s cs : requests rows s cs=remaining rows s cs.
Proof.
 induction cs as [|[i c] rest IH] in s|-*;cbn [requests remaining];rewrite move_same;auto.
 rewrite IH. f_equal. f_equal. apply all_same.
 intro e. unfold drop,change,ask,need,charge. now rewrite value.
Qed.
End Bucket.
Print Assumptions Bucket.same.
