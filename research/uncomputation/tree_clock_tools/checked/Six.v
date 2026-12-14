Require Import Crossing Fold Prices Quick Five NoReturn Visit Sides Slips9.

Lemma labels_ok : ready g5 routes.
Proof. apply inspect_ok. vm_compute. reflexivity. Qed.
Lemma rates_ok : costs g5 routes=true.
Proof. vm_compute. reflexivity. Qed.
Lemma needs_eight : high_at_top 8 g5 routes=true.
Proof. vm_compute. reflexivity. Qed.

Theorem time6_9 : exact_times 6 9 531 None.
Proof.
  split; [exact (no_return _ _ _ _ _ l5 labels_ok (together_price _ _ labels_ok rates_ok) needs_eight)|].
  split; [exists reach6_9; exact reachable|exact I].
Qed.
Print Assumptions time6_9.
