Require Import Fold Crossing Quick Sides12 Split12.
Lemma labels_ok : ready g5 routes.
Proof. apply inspect_ok. vm_compute. reflexivity. Qed.
Print Assumptions labels_ok.
