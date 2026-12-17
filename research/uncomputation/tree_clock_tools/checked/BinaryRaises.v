(* These operations only decode concrete data. The proof about the
   decoded board neither assumes injectivity nor uses machine arithmetic
   axioms. A card and its lower price can repeat on consecutive moves. *)
From Coq Require Import List PArith NArith.
Require Import IndexedRaises TreeView BoardSwap LocalRaises Raised CheckedPrices.
Import ListNotations LocalCosts Receipts.
Module Packed.
Definition number := N.to_nat.
Fixpoint read (h:nat) (w i:N) : picture :=
 let b:=N.testbit w i in
 match h with
 | 0=>tip b
 | S k=>fork b (read k w (2*i+1)%N) (read k w (2*i+2)%N)
 end.
Definition pair := (N*N)%type.
Definition unpack (p:pair) : entry := (read 5 (fst p) 0%N,number (snd p)).
Definition entries (ps:list (list pair)) := flat_map (map unpack) ps.
Definition copies (q:N) : list quote :=
 let j:=match N.shiftr q 20%N with N0=>xH | Npos p=>p end in
 let d:=number (N.land (N.shiftr q 10%N) 1023%N) in
 repeat (j,d) (number (N.land q 1023%N)).
Definition bills (qs:list (list N)) :=flat_map (flat_map copies) qs.
Definition fast (r:Bundle.row) :=
 pays (snd r) (Bucket.requests (Bundle.table r) 11 (Bundle.tests r)).
Theorem certify r : fast r=true ->
 forall code base present rank,
 (forall x y,alike x y -> code x=code y) ->
 accurate code base (snd r) (Bucket.requests (Bundle.table r) 11 (Bundle.tests r)) ->
 BoardPrice.sparse code present rank base (charge (Bundle.table r)) 11 (Bundle.tests r).
Proof.
 unfold fast. rewrite Bucket.same. intros H code base present rank sym A.
 exact (checked _ _ _ _ _ _ _ _ sym H A).
Qed.
End Packed.
Print Assumptions Packed.certify.
