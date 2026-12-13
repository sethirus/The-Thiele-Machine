(** Free moves preserve each layer. A paid lift moves to the next layer. *)
Require Export LongBoard.
Require Import Shared Two.

Lemma ok0 : accepts layer0 0 0=true.
Proof. vm_compute. reflexivity. Qed.
Lemma ok1 : accepts layer1 0 0=true.
Proof. vm_compute. reflexivity. Qed.
Lemma ok2 : accepts layer2 0 0=true.
Proof. vm_compute. reflexivity. Qed.

Lemma stable0 : stable two0 = true.
Proof. exact (root_stable _ ok0). Qed.
Lemma stable1 : stable two1 = true.
Proof. exact (root_stable _ ok1). Qed.
Lemma stable2 : stable two2 = true.
Proof. exact (root_stable _ ok2). Qed.
Lemma discard0 : discard two0 two1 = true.
Proof. apply (lifts_ok _ _ ok0 ok1). vm_compute. reflexivity. Qed.
Lemma discard1 : discard two1 two2 = true.
Proof. apply (lifts_ok _ _ ok1 ok2). vm_compute. reflexivity. Qed.
