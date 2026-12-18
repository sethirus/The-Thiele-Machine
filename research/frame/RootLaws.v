(** One law for each game machine.

    Each law puts in a single statement what the files before it prove of
    one machine: that it is a member, that the move which keeps the answer
    sends two states to one (from [Root.raise_merges]), that any reading of
    the whole state which never falls is raised only by a priced move (from
    [Root.no_return]), and the game's wall as a bound on the total price of
    a run.

    The first three parts rest on the machine's definition and the root.
    The walls are the games' own theorems, carried over to runs; [planted]
    is such a wall alone, and the check of which proofs reach the machine
    must reject it. *)
From Kernel Require AxCore AxThiele.
Require Root RootStrip RootGraph RootTree RootMix.

Definition strip_law :=
  conj (@RootStrip.strip_member)
 (conj (@RootStrip.commit_merges_by_the_root)
 (conj (@RootStrip.every_kept_reading_is_paid)
 (conj (@RootStrip.reach_ceiling)
       (@RootStrip.strip_ceiling)))).

Definition tree_law :=
  conj (@RootTree.tree_member)
 (conj (@RootGraph.gcommit_merges_by_the_root)
 (conj (@RootTree.tree_kept_reading_is_paid)
 (conj (@RootTree.tree_reach_floor)
       (@RootTree.tree_settle_floor)))).

Definition mix_law :=
  conj (@RootMix.mix_member)
 (conj (@RootMix.keep_merges_by_the_root)
 (conj (@RootMix.mix_every_kept_reading_is_paid)
 (conj (@RootMix.mix_ceiling)
       (@RootMix.keep_ceiling)))).

(** A wall on the machine's runs, with no membership and no part of the root. *)
Definition planted := @RootStrip.reach_ceiling.

Set Printing Width 100.
Check strip_law.
Check tree_law.
Check mix_law.
Print Assumptions strip_law.
Print Assumptions tree_law.
Print Assumptions mix_law.
