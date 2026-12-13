From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll.
Import ListNotations TriangleFive.
Definition graph v :=
  if v <? 100 then BoardFolding.triangle 5 v
  else if v =? 100 then [BoardFolding.cell 0 0] else [v-1].
Definition cells := rev (seq 100 47) ++ firstn 15 nodes.
Definition fringe := skipn 10 (firstn 15 nodes).
Definition supply v := if memb v fringe then 5 else 7.
Definition stable t := forallb (fun v =>
    preserves (rules_for cells graph v true) 0 (supply v-1) t t &&
    preserves (rules_for cells graph v false) 0 (supply v) t t) cells.
Definition loose v := if v=?0 then [] else [0].
Definition discard src dst := forallb (fun v =>
    preserves (rules_for cells loose v false) 0 7 src dst) cells.
