(* The lower certificate gives a bound even with extra arrows. The two
   upper witnesses use individual toggles on the original heap. *)
From Coq Require Import List.
Require Import ch22_tree_floors TreeView Fold Crossing Fast Five.
Require Below12 FastCheck12 CheckMeet12.
Import ListNotations.

Definition reach5_12 : list nat := [
  31; 32; 15; 33; 34; 16; 7; 15; 47; 48; 23; 49; 50; 24; 16; 11;
  23; 31; 35; 36; 33; 17; 24; 37; 47; 38; 49; 18; 48; 8; 50; 3;
  8; 17; 18; 51; 52; 25; 35; 53; 37; 54; 32; 26; 36; 12; 34; 5;
  12; 25; 26; 39; 40; 19; 51; 41; 53; 42; 52; 20; 54; 9; 19; 20;
  39; 55; 56; 27; 41; 57; 40; 58; 38; 28; 42; 13; 27; 28; 55; 43;
  44; 21; 43; 45; 57; 46; 56; 22; 58; 10; 22; 43; 21; 43; 59; 60;
  45; 29; 59; 61; 60; 62; 44; 30; 46; 14; 30; 61; 62; 6; 2; 6;
  4; 1; 4; 0].

Definition clean5_12 : list nat := [
  31; 32; 15; 33; 34; 16; 7; 15; 39; 40; 19; 41; 42; 20; 16; 9;
  19; 31; 35; 36; 33; 17; 20; 37; 39; 38; 41; 18; 40; 8; 42; 3;
  8; 17; 18; 43; 44; 21; 35; 45; 37; 46; 32; 22; 36; 10; 34; 4;
  38; 1; 4; 10; 21; 47; 48; 23; 22; 49; 43; 50; 45; 24; 44; 11;
  23; 24; 47; 55; 56; 27; 49; 57; 48; 58; 50; 28; 46; 13; 27; 28;
  55; 51; 52; 25; 51; 53; 52; 54; 57; 26; 56; 12; 58; 5; 12; 26;
  51; 52; 25; 51; 59; 60; 53; 29; 59; 61; 60; 62; 52; 30; 61; 62;
  14; 6; 14; 54; 2; 0; 2; 14; 6; 59; 14; 60; 29; 59; 43; 44;
  60; 21; 43; 61; 44; 62; 30; 45; 61; 46; 62; 22; 45; 46; 10; 4;
  1; 43; 4; 44; 10; 21; 45; 46; 22; 43; 55; 56; 45; 27; 55; 57;
  44; 58; 46; 28; 13; 55; 27; 28; 55; 39; 40; 19; 57; 41; 56; 42;
  58; 20; 9; 19; 20; 51; 52; 25; 39; 53; 41; 54; 40; 26; 42; 12;
  5; 12; 25; 35; 36; 17; 26; 37; 51; 38; 53; 18; 52; 8; 3; 8;
  17; 31; 32; 15; 18; 33; 35; 34; 37; 16; 7; 15; 16; 47; 48; 23;
  31; 49; 33; 50; 32; 24; 11; 23; 24; 47; 49; 36; 48; 34; 50; 38;
  54].

Theorem time5_12 : exact_times 5 12 116 (Some 241).
Proof.
  split; [exact (last_root _ _ _ _ _ _ Below12.l4 FastCheck12.routes_ok CheckMeet12.coupled)|]. split.
  - exists reach5_12. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exists clean5_12. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time5_12.
