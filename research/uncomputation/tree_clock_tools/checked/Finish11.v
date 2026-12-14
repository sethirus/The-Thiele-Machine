(* The lower certificate gives a bound even with extra arrows. The two
   upper witnesses use individual toggles on the original heap. *)
From Coq Require Import List.
Require Import ch22_tree_floors TreeView Fold Crossing Fast Five.
Require Below11 FastCheck11 CheckMeet11.
Import ListNotations.

Definition reach5_11 : list nat := [
  31; 32; 15; 33; 34; 16; 35; 36; 17; 37; 38; 35; 18; 31; 32; 7;
  36; 8; 3; 7; 8; 16; 47; 48; 23; 18; 49; 33; 50; 37; 24; 34;
  11; 23; 24; 47; 51; 52; 25; 49; 53; 48; 50; 31; 32; 15; 54; 31;
  26; 38; 12; 32; 5; 12; 25; 26; 55; 56; 27; 51; 57; 53; 52; 35;
  36; 17; 58; 35; 28; 36; 13; 27; 28; 55; 39; 40; 19; 57; 41; 56;
  42; 54; 20; 58; 9; 19; 20; 39; 59; 60; 29; 59; 61; 41; 62; 40;
  30; 42; 14; 30; 59; 29; 59; 43; 44; 61; 21; 43; 45; 44; 46; 60;
  22; 62; 10; 22; 45; 46; 4; 1; 4; 6; 2; 6; 0].

Definition clean5_11 : list nat := [
  31; 32; 15; 33; 34; 16; 35; 36; 17; 37; 38; 35; 18; 31; 32; 7;
  36; 8; 3; 7; 8; 16; 39; 40; 19; 18; 41; 33; 42; 37; 20; 34;
  9; 19; 20; 35; 36; 39; 17; 31; 32; 41; 40; 43; 44; 42; 21; 15;
  45; 35; 46; 31; 22; 36; 10; 32; 4; 38; 1; 4; 10; 21; 47; 48;
  23; 22; 49; 43; 50; 45; 24; 44; 11; 23; 24; 47; 55; 56; 27; 49;
  57; 48; 58; 50; 28; 46; 13; 27; 28; 55; 51; 52; 25; 51; 53; 52;
  54; 57; 26; 56; 12; 58; 5; 12; 26; 51; 52; 25; 51; 59; 60; 53;
  29; 59; 61; 60; 62; 52; 30; 61; 62; 14; 6; 14; 54; 2; 0; 2;
  14; 6; 59; 14; 60; 29; 59; 43; 44; 60; 21; 43; 61; 44; 62; 30;
  45; 61; 46; 62; 22; 45; 46; 10; 4; 1; 43; 4; 44; 10; 21; 45;
  46; 22; 43; 55; 56; 45; 27; 55; 57; 44; 58; 46; 28; 13; 55; 27;
  28; 55; 39; 40; 19; 57; 41; 56; 42; 58; 20; 9; 19; 20; 51; 52;
  25; 39; 53; 41; 54; 40; 26; 42; 12; 5; 12; 25; 47; 48; 23; 26;
  49; 51; 50; 53; 24; 11; 23; 24; 31; 32; 15; 47; 31; 33; 34; 32;
  16; 49; 7; 16; 33; 35; 36; 34; 17; 48; 37; 52; 38; 50; 18; 54;
  8; 3; 8; 17; 33; 34; 16; 7; 16; 31; 32; 15; 18; 31; 35; 33;
  37; 32; 36; 34; 38].

Theorem time5_11 : exact_times 5 11 125 (Some 261).
Proof.
  split; [exact (last_root _ _ _ _ _ _ Below11.l4 FastCheck11.routes_ok CheckMeet11.coupled)|]. split.
  - exists reach5_11. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exists clean5_11. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time5_11.
