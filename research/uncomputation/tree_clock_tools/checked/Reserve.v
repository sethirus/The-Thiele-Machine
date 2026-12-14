From Coq Require Import List Lia.
Require Import ch22_tree_floors TreeView Fold Crossing NoReturn Sides Slips9 Six.

Lemma less_room h low high g : low<=high -> valid h high g -> valid h low g.
Proof.
  intros L (rep&E&K). exists rep. split;[exact E|].
  intros t a X. destruct (K _ _ X) as (r&R&F&N).
  exists r. split;[exact R|]. split;[exact F|].
  intros u T U. apply N;[exact T|lia].
Qed.

Theorem no_reservation ms :
  legal 127 (heap_kids 127) 8 empty ms -> run empty ms 0 = true -> False.
Proof.
  intros L H.
  assert (M:meet g5 routes 8 (S (length ms)) 0).
  { intros i j a b t I J A B _ (x&y&X&Y&_&_&_&F).
    destruct (top_peak _ _ _ _ _ _ needs_eight I A X) as [U P].
    destruct (top_peak _ _ _ _ _ _ needs_eight J B Y) as [V Q].
    specialize (F 0 0 U V). lia. }
  pose proof (less_room 5 8 9 g5 ltac:(lia) l5) as G.
  pose proof (proj1 (last_root _ _ _ _ _ _ G labels_ok M ms L H)). lia.
Qed.
Print Assumptions no_reservation.
