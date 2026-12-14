(* The two photographs actually exist. Number the 63 places from zero. *)
From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors Fast.
Import ListNotations.
Definition photo10 : list nat := [
  31; 32; 15; 33; 34; 35; 36; 17; 37; 38; 31; 16; 35; 18; 32; 7;
  37; 36; 8; 3; 8; 37; 7; 16; 18; 39; 40; 19; 33; 41; 37; 42;
  34; 20; 38; 9; 19; 20; 31; 32; 39; 15; 35; 36; 41; 40; 43; 44;
  42; 21; 17; 45; 31; 46; 35; 22; 32; 10; 36; 4; 10; 21; 22; 47;
  48; 23; 43; 49; 45; 50; 44; 24; 46; 11; 23; 24; 47; 39; 40; 19;
  49; 41; 48; 42; 50; 20; 9; 19; 20; 55; 56; 27; 39; 57; 41; 58;
  40; 28; 42; 13; 27; 28; 55; 51; 52; 25; 51; 53; 57; 54; 56; 26;
  58; 12; 26; 51; 25; 51; 59; 60; 53; 29; 59; 61; 60; 62; 52; 30;
  54; 14; 30; 61; 62; 6; 5; 2; 6; 5; 1].
Definition photo9 : list nat := [
  31; 32; 15; 33; 34; 16; 31; 35; 36; 17; 35; 37; 38; 36; 18; 33;
  8; 32; 34; 7; 3; 8; 18; 35; 36; 17; 31; 7; 32; 15; 33; 31;
  34; 16; 35; 33; 47; 48; 23; 47; 51; 48; 52; 37; 25; 51; 49; 52;
  50; 32; 24; 49; 53; 50; 54; 36; 26; 53; 12; 34; 11; 38; 5; 12;
  53; 26; 51; 53; 52; 25; 47; 11; 48; 23; 49; 47; 50; 24; 49; 39;
  40; 51; 19; 48; 41; 52; 42; 50; 20; 54; 9; 19; 20; 39; 55; 56;
  27; 55; 57; 41; 58; 40; 28; 42; 13; 28; 55; 27; 55; 43; 44; 57;
  21; 43; 45; 44; 46; 56; 22; 45; 46; 10; 4; 58; 1; 4; 43; 10;
  44; 21; 43; 59; 60; 44; 29; 59; 45; 60; 46; 22; 61; 45; 62; 46;
  30; 61; 62; 14; 6; 14; 2].

Definition sitting (ms:list nat) := filter (run empty ms) (seq 0 63).
Theorem photographs :
  legal 63 (heap_kids 63) 10 empty photo10 /\
  legal 63 (heap_kids 63) 9 empty photo9 /\
  length photo10=139 /\ length photo9=151 /\
  sitting photo10=[1;2;3;4;11;12;13;14;29] /\
  sitting photo9=[1;2;3;5;6;9;13;29;30] /\
  can_toggle 63 (heap_kids 63) 10 (run empty photo10) 1 /\
  ~can_toggle 63 (heap_kids 63) 10 (run empty photo9) 1.
Proof.
  split;[apply start_count;vm_compute;reflexivity|].
  split;[apply start_count;vm_compute;reflexivity|].
  do 4 (split;[vm_compute;reflexivity|]).
  split.
  - split; [lia|]. split.
    + intros k K. change (In k [3;4]) in K. destruct K as [<-|[<-|[]]];vm_compute;reflexivity.
    + intro E. vm_compute in E; discriminate.
  - intros [_ [F _]]. specialize (F 4 ltac:(change (In 4 [3;4]);now right;left)).
    vm_compute in F; discriminate.
Qed.
Print Assumptions photographs.
