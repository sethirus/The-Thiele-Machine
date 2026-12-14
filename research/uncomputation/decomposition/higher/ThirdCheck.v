From Coq Require Import List Bool.
Require Import ch22_toll LongBoard Shared Two SixStrip Carry.
Import ListNotations TriangleFive.
Notation check := (fun t =>  (inspect 62 47 7 true t (Nat.iter 17 (edge false) two6) two0)).
Lemma check0 : check two0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma check1 : check two1=true.
Proof. vm_compute;reflexivity. Qed.
Lemma check2 : check two2=true.
Proof. vm_compute;reflexivity. Qed.
