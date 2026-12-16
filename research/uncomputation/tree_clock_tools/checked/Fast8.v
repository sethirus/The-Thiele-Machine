From Coq Require Import Lia.
Require Import Totals Speed.
Theorem height8 : minimum 7 0 36 /\ minimum 7 1 37.
Proof. apply (both_ok 37);[lia|lia|rewrite <-quick_ok; vm_compute;reflexivity]. Qed.
Print Assumptions height8.
