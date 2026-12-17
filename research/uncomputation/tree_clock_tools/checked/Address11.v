Require Import Sides11 Address SwapCode IndexCards LocalRaises
               IndexedRaises BinaryRaises Raised.
Import Bundle.
Lemma mirrors : SwapCode.respects code5.
Proof.
 unfold code5,code4,code3,code2,code1,code0.
 do 5 (apply SwapCode.join;[vm_compute;reflexivity|vm_compute;reflexivity|]).
 apply SwapCode.first.
Qed.
Definition obligations r := Bucket.requests (table r) 11 (tests r).
Definition correct r := Address.matches code5 (snd r) (obligations r).
Theorem corrections r : Packed.fast r=true -> correct r=true ->
 forall base present rank, Address.prices base (snd r) (obligations r) ->
 BoardPrice.sparse (Encoder.number code5) present rank base
   (LocalCosts.charge (table r)) 11 (tests r).
Proof.
 intros H A base present rank P.
 apply (Packed.certify _ H _ _ _ _ (SwapCode.code _ mirrors)).
 exact (Address.checked _ _ _ _ A P).
Qed.
Print Assumptions mirrors.
Print Assumptions corrections.
