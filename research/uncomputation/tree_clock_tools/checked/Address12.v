From Coq Require Import List.
Require Import Sides12 Cert12 Address SwapCode IndexCards LocalRaises Raised.
Import Bundle.
Lemma mirrors : SwapCode.respects code5.
Proof.
 unfold code5,code4,code3,code2,code1,code0.
 do 5 (apply SwapCode.join;[vm_compute;reflexivity|vm_compute;reflexivity|]).
 apply SwapCode.first.
Qed.
Definition correct (r:row) := Address.matches code5 (snd r) (boundary r).
Lemma addresses : forallb correct cases=true.
Proof. vm_compute. reflexivity. Qed.
Theorem corrections : forall r,In r cases -> forall base present rank,
 Address.prices base (snd r) (boundary r) ->
 BoardPrice.sparse (Encoder.number code5) present rank base
    (LocalCosts.charge (table r)) 12 (tests r).
Proof.
 intros r R base present rank P.
 apply (Cert12.twelve _ R _ _ _ _ (SwapCode.code _ mirrors)).
 apply Address.checked;[|exact P].
 exact (proj1 (forallb_forall _ _) addresses r R).
Qed.
Print Assumptions mirrors.
Print Assumptions addresses.
Print Assumptions corrections.
