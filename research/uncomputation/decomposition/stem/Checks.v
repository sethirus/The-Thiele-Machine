From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll StemBoard Upper.
Import ListNotations TriangleFive.
Definition stable t := forallb (fun v =>
    preserves (rules_for cells graph v true) 0 6 t t &&
    preserves (rules_for cells graph v false) 0 7 t t) cells.
Definition loose v := if v=?0 then [] else [0].
Lemma stable0 : stable inv0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma discard : forallb (fun v =>
    preserves (rules_for cells loose v false) 0 7 inv0 inv1) cells=true.
Proof. vm_compute. reflexivity. Qed.
Lemma stable1 : stable inv1 = true.
Proof. vm_compute. reflexivity. Qed.
