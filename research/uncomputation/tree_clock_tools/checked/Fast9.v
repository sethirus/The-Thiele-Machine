From Coq Require Import Lia.
Require Import Totals Speed.
Theorem height9 : minimum 8 0 52 /\ minimum 8 1 53.
Proof. apply (both_ok 53);[lia|lia|rewrite <-quick_ok; vm_compute;reflexivity]. Qed.
Print Assumptions height9.
