(* Same sixteen occupied sites on both visits. Each copy can
   temporarily release a leaf until it is needed again. *)
From Coq Require Import List Arith.
Require Import ch22_tree_floors.
Import ListNotations.

Definition base : list nat := [
  63; 64; 31; 65; 66; 32; 15; 67; 68; 33; 69; 70; 34; 16;
  7; 15; 31; 63; 64; 32; 65; 66; 16; 33; 67; 68; 34; 69;
  70; 79; 80; 39; 81; 82; 40; 19; 83; 84; 41; 85; 86; 42;
  20; 9; 19; 39; 79; 80; 40; 81; 82; 20; 41; 83; 84; 42;
  85; 86; 95; 96; 47; 97; 98; 48; 23; 99; 100; 49; 101; 102;
  50; 24; 11; 23; 47; 95; 96; 48; 97; 98; 24; 49; 99; 100;
  50; 101; 102; 111; 112; 55; 113; 114; 56; 27; 115; 116; 57; 117;
  118; 58; 28; 13; 27; 55; 111; 112; 56; 113; 114; 28; 57; 115;
  116; 58; 117; 118; 103; 104; 51; 105; 106; 52; 25; 51; 103; 104;
  52; 105; 106; 107; 108; 53; 109; 110; 54; 26; 12; 5; 12; 26;
  53; 107; 108; 54; 109; 110; 71; 72; 35; 73; 74; 36; 17; 35;
  71; 72; 36; 73; 74; 75; 76; 37; 77; 78; 38; 18; 8; 3;
  8; 18; 37; 75; 76; 38; 77; 78; 87; 88; 43; 89; 90; 44;
  21; 43; 87; 88; 44; 89; 90; 91; 92; 45; 93; 94; 46; 22;
  45; 91; 92; 46; 93; 94; 123; 124; 61; 125; 126; 62; 30; 61;
  123; 124; 62; 125; 126; 119; 120; 59; 119; 120; 121; 122; 60; 29;
  60; 121; 122; 10; 4; 1; 4; 10; 14; 6; 14; 2].

Definition loan i j u (w:list nat) :=
 firstn i w ++ [u] ++ firstn (j-i) (skipn i w) ++ [u] ++ skipn j w.
Definition outside := loan 101 113 118 base.
Definition inside := loan 72 84 102 (loan 100 114 118
                    (loan 101 113 117 (loan 208 212 126 base))).
Definition trip := outside ++ [0] ++ rev inside.
Theorem five_loans :
 legal (tree_size 6) (heap_kids (tree_size 6)) 17 empty trip /\
 (forall u, u < tree_size 6 -> (run empty trip u = true <-> u = 0)) /\
 length trip = 483.
Proof.
 split; [apply legalb_sound; vm_compute; reflexivity|].
 split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions five_loans.
