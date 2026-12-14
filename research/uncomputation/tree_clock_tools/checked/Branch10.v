Require Import Fold Crossing Join Fork Sides10 Slips10.
Definition visit_cases := (Ask (Space 0) Done (Ask (Space 8) (Ask (Peak false 2 2) (Ask (Peak false 1 1) Done (Ask (Peak false 1 0) (Ask (Space 2) Done (Ask (Peak false 0 0) Done Done)) (Ask (Space 2) Done Done))) (Ask (Peak false 1 1) (Ask (Peak false 0 1) (Ask (Space 7) (Ask (Space 6) Done Done) Done) (Ask (Peak false 0 0) (Ask (Space 7) (Ask (Space 6) Done Done) Done) (Ask (Space 7) (Ask (Space 6) Done Done) Done))) Done)) Done)).
Definition clean_cases := (Ask (Space 0) Done (Ask (Space 8) (Ask (Peak true 1 1) (Ask (Peak true 0 0) Done (Ask (Peak false 0 0) Done Done)) (Ask (Peak true 0 0) (Ask (Peak false 0 0) Done Done) Done)) Done)).
Lemma coupled : meet g5 routes 10 402 1001.
Proof. apply (certified g5 routes _ _ _ visit_cases clean_cases). vm_compute. reflexivity. Qed.
Print Assumptions coupled.
