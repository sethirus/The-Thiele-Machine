From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard Shared SixStrip.
Import ListNotations TriangleFive.
Definition line := SixtyFour.field.
Lemma six_ok : Six.accepts layer6 0 0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma six_closed v : In v line -> forall b,
 preserves (rules_for line graph v b) 0 (if b then 5 else 6) two6 two6=true.
Proof.
 intro H. pose proof (proj2 (Six.checked _ _ _ six_ok)) as W.
 intros [];apply (W v H);unfold Six.allowance, SixtyFour.slots;lia.
Qed.
Lemma far_empty : follow 0 true two6=Leaf false.
Proof. vm_compute;reflexivity. Qed.
