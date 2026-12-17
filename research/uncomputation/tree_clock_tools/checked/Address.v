(* Separate the board lookup from the price comparison. Every request,
   including repeated requests, must match its own quoted card. *)
From Coq Require Import List PArith.
Require Import GridCode IndexCards LocalRaises.
Import LocalCosts Receipts.
Module Address.
Fixpoint matches (f:GridCodeProof.encoder) (qs:list quote) (rs:list request) :=
 match qs,rs with
 | nil,nil=>true
 | (i,_)::more,(_, (x,_))::rest=>
    match f x with
    | Some j=>andb (Pos.eqb i j) (matches f more rest)
    | None=>false
    end
 | _,_=>false
 end.
Definition prices (base:nat->nat->nat) :=
 Forall2 (fun (q:quote) (r:request) =>
   snd q <= base (fst r) (Pos.to_nat (fst q))).
Theorem checked f base qs rs : matches f qs rs=true ->
 prices base qs rs -> accurate (Encoder.number f) base qs rs.
Proof.
 intros E P. induction P as [|[i d] [k [x p]] l m B P IH].
 - constructor.
 - cbn [matches] in E. destruct (f x) as [j|] eqn:F;try discriminate.
   apply Bool.andb_true_iff in E as [A R]. apply Pos.eqb_eq in A.
   constructor;[split;[|exact B]|exact (IH R)].
   cbn [fst snd]. unfold Encoder.number. now rewrite F,A.
Qed.
End Address.
Print Assumptions Address.checked.
