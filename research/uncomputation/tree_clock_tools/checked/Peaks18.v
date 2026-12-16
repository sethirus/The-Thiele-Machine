(* Reuse the 18-place reach walk on both sides of the last placement. *)
From Coq Require Import List Arith.
Require Import ch22_tree_floors.
Import ListNotations.

Definition outward18 : list nat := [
  95; 96; 47; 97; 98; 48; 23; 99; 100; 49; 101; 102; 50; 24; 11;
  23; 47; 95; 96; 48; 97; 98; 24; 49; 99; 100; 50; 101; 102; 103;
  104; 51; 105; 106; 52; 25; 107; 108; 53; 109; 110; 54; 26; 12; 5;
  12; 25; 51; 103; 104; 52; 105; 106; 26; 53; 107; 108; 54; 109; 110;
  111; 112; 55; 113; 114; 56; 27; 115; 116; 57; 117; 118; 58; 28; 13;
  27; 55; 111; 112; 56; 113; 114; 28; 57; 115; 116; 58; 117; 118; 119;
  120; 59; 121; 122; 60; 29; 59; 119; 120; 60; 121; 122; 123; 124; 61;
  125; 126; 62; 30; 14; 6; 2; 6; 14; 30; 61; 123; 124; 62; 125;
  126; 63; 64; 31; 65; 66; 32; 15; 31; 63; 64; 32; 65; 66; 67;
  68; 33; 69; 70; 34; 16; 7; 16; 33; 67; 68; 34; 69; 70; 71;
  72; 35; 73; 74; 36; 17; 35; 71; 72; 36; 73; 74; 75; 76; 37;
  77; 78; 38; 18; 8; 3; 8; 18; 37; 75; 76; 38; 77; 78; 87;
  88; 43; 89; 90; 44; 21; 43; 87; 88; 44; 89; 90; 91; 92; 45;
  93; 94; 46; 22; 10; 22; 45; 91; 92; 46; 93; 94; 79; 80; 39;
  81; 82; 40; 19; 39; 79; 80; 40; 81; 82; 83; 84; 41; 83; 84;
  85; 86; 42; 20; 9; 20; 42; 85; 4; 1].

(* With one place held back, lend a leaf for exactly two toggles. *)
Definition lend (i leaf : nat) (w : list nat) :=
 firstn i w ++ [leaf] ++ firstn 2 (skipn i w) ++ [leaf] ++ skipn (i+2) w.
Definition inside17 := lend 199 93 (lend 213 82 (lend 229 85 outward18)).
Definition trip := outward18 ++ [0] ++ rev inside17.

Theorem three_loans :
 legal (tree_size 6) (heap_kids (tree_size 6)) 18 empty trip /\
 (forall u, u < tree_size 6 -> (run empty trip u = true <-> u = 0)) /\
 length trip = 477.
Proof.
 split; [apply legalb_sound; vm_compute; reflexivity|].
 split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions three_loans.
