Require Import Fold Crossing Quick Sides11 Slips11.
Lemma labels_ok : ready g5 routes.
Proof. apply inspect_ok. vm_compute. reflexivity. Qed.
Print Assumptions labels_ok.
