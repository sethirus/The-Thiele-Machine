(* Three visits faster than every one-block-per-child decomposition. *)
From Coq Require Import List.
Require Import ch22_toll.
Import ListNotations.

Definition moves3 : list nat := [
  32;33;16;34;35;17;8;16;32;33;17;34;35;36;37;18;
  38;39;19;9;4;8;9;18;36;37;19;38;39;40;41;20;
  42;43;21;10;20;40;41;21;42;43;44;45;22;46;47;23;
  11;5;10;11;22;44;45;23;46;47;48;49;24;50;51;25;
  12;24;48;49;25;50;51;52;53;26;54;55;27;13;26;52;
  53;27;54;55;56;57;28;56;57;58;59;29;14;28;29;58;
  59;60;61;30;60;61;62;63;31;15;31;62;63;7;6;3;
  6;7;2;1].
Theorem price3 : exists ms B, gplay (tpreds 5) 10 [] ms 3 B /\
  In 1 B /\ length ms=116.
Proof.
  assert (trace:CountedPlays.replay (tpreds 5) 10 [] moves3=
    Some (3,[1;2;3;15;30;14;13;12;5;4])) by (vm_compute;reflexivity).
  destruct (CountedPlays.replay_sound _ _ _ _ _ _ trace) as (ms&P&Q).
  exists ms. eexists. split;[exact P|split;[left;reflexivity|exact Q]].
Qed.
Print Assumptions price3.

Definition moves2 : list nat := [
  32;33;16;34;35;17;8;16;32;33;17;34;35;36;37;18;
  38;39;19;9;4;8;9;18;36;37;19;38;39;40;41;20;
  42;43;21;10;20;40;41;21;42;43;44;45;22;46;47;23;
  11;5;10;11;22;44;45;23;46;47;48;49;24;50;51;25;
  12;24;48;49;25;50;51;52;53;26;54;55;27;13;26;52;
  53;27;54;55;56;57;28;56;58;59;29;14;29;58;59;56;
  28;56;57;60;61;30;60;61;62;63;31;15;31;62;63;7;
  6;3;6;7;2;1].
Theorem price2 : exists ms B, gplay (tpreds 5) 10 [] ms 2 B /\
  In 1 B /\ length ms=118.
Proof.
  assert (trace:CountedPlays.replay (tpreds 5) 10 [] moves2=
    Some (2,[1;2;3;15;30;14;13;12;5;4])) by (vm_compute;reflexivity).
  destruct (CountedPlays.replay_sound _ _ _ _ _ _ trace) as (ms&P&Q).
  exists ms. eexists. split;[exact P|split;[left;reflexivity|exact Q]].
Qed.
Print Assumptions price2.

Definition moves1 : list nat := [
  32;33;16;32;33;34;35;17;34;35;8;36;37;18;36;38;
  39;19;9;4;8;9;19;38;39;36;18;36;37;32;33;16;
  32;33;34;35;17;34;35;40;41;20;42;43;21;10;20;40;
  41;21;42;43;44;45;22;46;47;23;11;5;10;11;22;44;
  45;23;46;47;48;49;24;50;51;25;12;24;48;49;25;50;
  51;52;53;26;54;55;27;13;26;52;53;27;54;55;56;57;
  28;56;58;59;29;14;29;58;59;56;28;56;57;60;61;30;
  60;61;62;63;31;15;31;62;63;7;6;3;6;7;2;1].
Theorem price1 : exists ms B, gplay (tpreds 5) 10 [] ms 1 B /\
  In 1 B /\ length ms=128.
Proof.
  assert (trace:CountedPlays.replay (tpreds 5) 10 [] moves1=
    Some (1,[1;2;3;15;30;14;13;12;5;4])) by (vm_compute;reflexivity).
  destruct (CountedPlays.replay_sound _ _ _ _ _ _ trace) as (ms&P&Q).
  exists ms. eexists. split;[exact P|split;[left;reflexivity|exact Q]].
Qed.
Print Assumptions price1.
