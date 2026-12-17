(* What still has to be checked at an address after all the individual
   boards above its price have been considered? *)
From Coq Require Import List Arith Lia Bool PArith.
Require Import ch22_tree_floors TreeView BoardSwap Supply CheckedPrices Raised.
Import ListNotations.
Module LocalCosts.

Lemma chain x y : alike x y -> forall z,alike y z -> alike x z.
Proof.
 induction 1;intros z e;inversion e;subst;eauto using alike.
Qed.
Fixpoint eqb (x y:picture) : bool :=
 match x,y with
 | tip a,tip b => Bool.eqb a b
 | fork a l r,fork b u v =>
   if Bool.eqb a b then
      if eqb l u && eqb r v then true else eqb l v && eqb r u
   else false
 | _,_ => false
 end.
Lemma eqb_yes x : forall y, eqb x y=true <-> alike x y.
Proof.
 induction x as [a|a l L r R];intros [b|b u v];cbn [eqb].
 - rewrite Bool.eqb_true_iff. split;intro e;[subst|inversion e];auto using alike.
 - split;intro e;inversion e.
 - split;intro e;inversion e.
 - destruct (Bool.eqb a b) eqn:E.
   + rewrite Bool.eqb_true_iff in E;subst.
     destruct (eqb l u && eqb r v) eqn:H.
     * rewrite andb_true_iff,L,R in H. destruct H;split;auto using alike.
     * rewrite andb_true_iff,L,R. split;[intros [];now constructor 3|].
       intro e. inversion e;subst;auto. exfalso.
       apply Bool.not_true_iff_false in H. apply H. now rewrite andb_true_iff,L,R.
   + split;[discriminate|intro e;inversion e;subst;rewrite Bool.eqb_reflx in E;discriminate].
Qed.

Fixpoint moves (x:picture) :=
 match x with
 | tip a => [tip (negb a)]
 | fork a l r =>
   (if top l && top r then [fork (negb a) l r] else []) ++
   map (fun y=>fork a y r) (moves l) ++ map (fork a l) (moves r)
 end.
Lemma complete x y : tick x y -> In y (moves x).
Proof.
 induction 1 as [b|b x y H H0|b x z y a I|b x y z a I];cbn [moves].
 - now left.
 - rewrite H,H0. simpl;auto.
 - apply in_or_app;right;apply in_or_app;left;apply in_map_iff;eauto.
 - apply in_or_app;right;apply in_or_app;right;now apply in_map.
Qed.

Definition entry := (picture*nat)%type.
Fixpoint lift (xs:list entry) x :=
 match xs with
 | []=>0
 | (y,d)::ys=>if eqb x y then d else lift ys x
 end.
Lemma same_lift xs x y : alike x y -> lift xs x=lift xs y.
Proof.
 intro A. induction xs as [|[z d] xs H];cbn [lift];auto.
 destruct (eqb x z) eqn:E,(eqb y z) eqn:F;auto.
 - assert (eqb y z=true) by (apply eqb_yes;apply eqb_yes in E;eauto using reverse,chain).
   congruence.
 - assert (eqb x z=true) by (apply eqb_yes;apply eqb_yes in F;eauto using chain).
   congruence.
Qed.
Lemma witness xs x : 0<lift xs x -> exists y,alike x y /\ In (y,lift xs x) xs.
Proof.
 induction xs as [|[z d] xs H];cbn [lift];[lia|].
 destruct (eqb x z) eqn:E.
 - intro. apply eqb_yes in E. exists z;simpl;auto.
 - intro K. destruct (H K) as [y []]. exists y;simpl;auto.
Qed.

(* A request (k,(y,d)) needs a lower bound of d on the projected
   price of y with k changes still available. *)
Definition request := (nat*entry)%type.
Section Rows.
Variable rows:nat -> list entry.
Definition charge k := lift (rows k).
Definition need k y d : list request :=
 if d <=? charge k y then [] else [(k,(y,d))].
Definition neighbours k s (e:entry) :=
 flat_map (fun y=>if load y <=? s then need k y (pred (snd e)) else []) (moves (fst e)).
Definition change k i (e:entry) :=
 if load (fst e) <=? i then need (S k) (fst e) (snd e) else [].
Fixpoint remaining stock (cs:cuts) : list request :=
 flat_map (neighbours (length cs) stock) (rows (length cs)) ++
 match cs with
 | []=>[]
 | (i,t)::rest=>flat_map (change (length rest) i) (rows (length rest)) ++ remaining t rest
 end.

Variables (code:picture->nat) (base:nat->nat->nat).
Definition due (rs:list request) :=
 forall k y d, In (k,(y,d)) rs -> d<=base k (code y).
Lemma enough k y d : due (need k y d) -> d <= BoardPrice.value code base charge k y.
Proof.
 unfold need, BoardPrice.value. destruct (d<=?charge k y) eqn:E.
 - rewrite Nat.leb_le in E;lia.
 - intro H. specialize (H k y d ltac:(now left)). lia.
Qed.
Lemma split_due xs ys : due (xs++ys) -> due xs /\ due ys.
Proof. unfold due; split;intros;apply H;apply in_or_app;auto. Qed.
Lemma part {A:Type} (f:A->list request) xs e :
 due (flat_map f xs) -> In e xs -> due (f e).
Proof. unfold due;intros D E k y d B. apply D. apply in_flat_map. eauto. Qed.

Hypothesis sym:forall x y, alike x y -> code x=code y.
Lemma stable k : BoardPrice.stable code base charge k.
Proof.
 intros x y A. unfold BoardPrice.value,charge.
 now rewrite (sym x y A),(same_lift _ x y A).
Qed.
Theorem verify (present:picture->Prop) rank stock cs :
 due (remaining stock cs) -> BoardPrice.sparse code present rank base charge stock cs.
Proof.
 induction cs as [|[i t] rest IH] in stock|-*;
  cbn [remaining BoardPrice.sparse];intros D;
  apply split_due in D as [D R];split;[apply stable| |apply stable|];split.
 - intros x H. destruct (witness _ _ H) as [y [A Y]].
   pose proof (same_lift (rows 0) x y A) as E.
   exists y; split;[exact A|]. split;[exact E|]. intros w T L.
   pose proof (part _ _ _ D Y) as B.
   unfold neighbours in B.
   pose proof (part _ _ w B (complete _ _ T)) as N. cbn [fst snd] in N.
   rewrite (proj2 (Nat.leb_le _ _) L) in N.
   apply enough in N. unfold charge in *. cbn [length] in *. lia.
 - trivial.
 - intros x H. destruct (witness _ _ H) as [y [A Y]].
   pose proof (same_lift (rows (length ((i,t)::rest))) x y A) as E.
   exists y; split;[exact A|]. split;[exact E|]. intros w T L.
   pose proof (part _ _ _ D Y) as B.
   unfold neighbours in B.
   pose proof (part _ _ w B (complete _ _ T)) as N. cbn [fst snd] in N.
   rewrite (proj2 (Nat.leb_le _ _) L) in N.
   apply enough in N. unfold charge in *. lia.
 - apply split_due in R as [R Rest]. split;[|now apply IH].
   intros x _ _ L. destruct (Nat.eq_dec (charge (length rest) x) 0) as [Z|Z].
   + rewrite Z. lia.
   + destruct (witness (rows (length rest)) x ltac:(unfold charge in Z;lia)) as [y [A Y]].
     pose proof (part _ _ _ R Y) as B.
     unfold change in B. cbn [fst snd] in B.
     rewrite <-(loads _ _ A),(proj2 (Nat.leb_le _ _) L) in B.
     apply enough in B. rewrite (stable _ _ _ A). exact B.
Qed.
End Rows.
End LocalCosts.
Print Assumptions LocalCosts.complete.
Print Assumptions LocalCosts.eqb_yes.
Print Assumptions LocalCosts.verify.

Module Receipts.
Import LocalCosts.
(* The address is binary. The price is small. Pair the quoted values
   with requests in their computed order, not just by comparing counts. *)
Definition quote := (positive*nat)%type.
Fixpoint pays (qs:list quote) (rs:list request) :=
 match qs,rs with
 | [],[]=>true
 | (_,d)::more,(_,(_,cost))::rest=>(cost<=?d) && pays more rest
 | _,_=>false
 end.
Definition accurate (code:picture->nat) (base:nat->nat->nat) :=
 Forall2 (fun (q:quote) (r:request) =>
     code (fst (snd r)) = Pos.to_nat (fst q) /\ snd q <= base (fst r) (Pos.to_nat (fst q))).
Lemma cover code base qs rs : accurate code base qs rs -> pays qs rs=true -> due code base rs.
Proof.
 intro A. induction A as [|[j d] [k [x p]] l r [J B] A IH].
 - intros _ a y z E. inversion E.
 - cbn [pays]. rewrite andb_true_iff,Nat.leb_le. intros [E F] a y z H.
   destruct H as [H|H].
   + inversion H;subst. cbn [fst snd] in J,B. rewrite J. lia.
   + exact (IH F a y z H).
Qed.
Theorem checked code base present rank rows s cs qs :
 (forall x y,alike x y -> code x=code y) ->
 pays qs (remaining rows s cs)=true ->
 accurate code base qs (remaining rows s cs) ->
 BoardPrice.sparse code present rank base (charge rows) s cs.
Proof.
 intros E P A. apply verify;auto. eapply cover;eauto.
Qed.
End Receipts.
Print Assumptions Receipts.checked.

Module Bundle.
Import LocalCosts Receipts.
Definition row := (list nat * list (list entry) * list quote)%type.
Definition table (r:row) k := nth k (snd (fst r)) [].
Definition tests (r:row) := limits (fst (fst r)).
Definition boundary (r:row) := remaining (table r) 12 (tests r).
Definition pass r := pays (snd r) (boundary r).
Theorem checked_all (rs:list row) : forallb pass rs=true ->
 forall r,In r rs -> forall code base present rank,
 (forall x y,alike x y -> code x=code y) ->
 accurate code base (snd r) (boundary r) ->
 BoardPrice.sparse code present rank base (charge (table r)) 12 (tests r).
Proof.
 intros H r R code base present rank sym A.
 apply forallb_forall with (x:=r) in H;[|exact R].
 exact (checked _ _ _ _ _ _ _ _ sym H A).
Qed.
End Bundle.
Print Assumptions Bundle.checked_all.
