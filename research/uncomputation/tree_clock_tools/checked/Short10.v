Require Import Fold Crossing Five Sides10 Slips10 Ready10 Branch10 Both.
Theorem time6_10 : exact_times 6 10 402 (Some 1001).
Proof.
  split; [exact (last_root _ _ _ _ _ _ l5 labels_ok coupled)|].
  split; [exists reach6_10; exact visits|exists clean6_10; exact alone].
Qed.
Print Assumptions time6_10.
