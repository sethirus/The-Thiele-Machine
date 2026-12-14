(** A final paid lift either locks the foot or leaves the strip inside
    the six-penny invariant. The latter cannot get past position 63. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard Shared Two Double StepProof Footprint StripLock SixStrip SixLaw SixForward Carry ThirdCheck BridgeSix Jump Ending.
Import ListNotations TriangleFive.

Lemma valid j : j<=2 -> dense 0 (layers j) /\ check (layers j)=true.
Proof.
 intros H;destruct j as [|[|[|j]]];[split;[exact d0|exact check0]| | |lia].
 - split;[cbn [layers];unfold two1;exact (proj1 (checked _ _ _ ok1))|exact check1].
 - split;[cbn [layers];unfold two2;exact (proj1 (checked _ _ _ ok2))|exact check2].
Qed.

Lemma third C v j : j<=2 -> length C<=7 -> admits (layers j) C ->
 bounded 147 C -> In v C -> fits (del v C) \/ SixForward.safe (del v C).
Proof.
 intros J L H U V. destruct (valid j J) as [A B].

 apply (BridgeSix.combine C (del v C) (layers j) A H L);[|exact (drops C v cells distinct V)|exact B].
 intros x I;apply U;apply in_del in I;tauto.
Qed.


Theorem at64 C ms w v :
 gplay graph 7 [] ms w C -> w<=3 -> 163<=v -> In v C ->
 forall ns D, gplay graph 8 C ns 0 D -> up D.
Proof.
 apply checked64. intros j X x;exact (third X x j).
Qed.
Print Assumptions at64.
