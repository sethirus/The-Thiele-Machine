From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll.
Import ListNotations TriangleFive.
Definition graph v :=
  if v <? 100 then BoardFolding.triangle 5 v
  else if v =? 100 then [BoardFolding.cell 0 0] else [v-1].
Definition cells := rev (seq 100 31) ++ nodes.
