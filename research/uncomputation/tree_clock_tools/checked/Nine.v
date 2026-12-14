From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors TreeView Fold Fast.
Require Lower5_9.
Import ListNotations.

(* Both halves of each claim use exactly the same legal moves. None
   excludes a clean finish at every time, not just before a cutoff. *)
Definition exact_times h s r c :=
  bounds h s r c /\
  (exists ms, legal (tree_size h) (heap_kids (tree_size h)) s empty ms /\
              run empty ms 0=true /\ length ms=r) /\
  match c with
  | None => True
  | Some d => exists ms, legal (tree_size h) (heap_kids (tree_size h)) s empty ms /\
                         (forall u, u<tree_size h -> (run empty ms u=true <-> u=0)) /\
                         length ms=d
  end.


Definition reach5_9 : list nat := [
  31; 32; 15; 33; 34; 16; 31; 35; 36; 17; 35; 37; 38; 36; 18; 33;
  8; 32; 34; 7; 3; 8; 18; 35; 36; 17; 31; 7; 32; 15; 33; 31;
  34; 16; 35; 33; 47; 48; 23; 47; 51; 48; 52; 37; 25; 51; 49; 52;
  50; 32; 24; 49; 53; 50; 54; 36; 26; 53; 12; 34; 11; 38; 5; 12;
  53; 26; 51; 53; 52; 25; 47; 11; 48; 23; 51; 39; 40; 47; 19; 39;
  41; 40; 42; 52; 20; 41; 43; 42; 44; 48; 21; 43; 49; 44; 50; 24;
  45; 49; 46; 50; 22; 45; 9; 46; 10; 54; 4; 9; 39; 10; 40; 19;
  43; 39; 44; 21; 41; 43; 42; 20; 45; 41; 46; 22; 45; 55; 56; 40;
  27; 55; 57; 44; 58; 42; 28; 46; 13; 28; 55; 27; 55; 59; 60; 57;
  29; 59; 61; 60; 62; 56; 30; 58; 14; 30; 61; 62; 6; 2; 6; 1;
  0].

Definition clean5_9 : list nat := [
  31; 32; 15; 33; 34; 16; 31; 35; 36; 17; 35; 37; 38; 36; 18; 33;
  8; 32; 34; 7; 3; 8; 18; 35; 36; 17; 31; 7; 32; 15; 33; 31;
  34; 16; 35; 33; 47; 48; 23; 47; 51; 48; 52; 37; 25; 51; 49; 52;
  50; 32; 24; 49; 53; 50; 54; 36; 26; 53; 12; 34; 11; 38; 5; 12;
  53; 26; 47; 11; 48; 23; 47; 39; 40; 53; 19; 39; 41; 40; 42; 48;
  20; 54; 9; 20; 49; 41; 50; 24; 43; 42; 44; 49; 21; 43; 51; 44;
  52; 25; 45; 51; 46; 50; 22; 45; 46; 10; 4; 52; 1; 4; 43; 10;
  44; 21; 41; 43; 42; 44; 20; 9; 20; 39; 40; 19; 39; 45; 46; 22;
  41; 55; 56; 45; 27; 55; 57; 40; 58; 42; 28; 46; 13; 28; 55; 27;
  55; 59; 60; 57; 29; 59; 61; 60; 62; 56; 30; 61; 62; 14; 6; 14;
  58; 2; 0; 2; 14; 6; 59; 14; 60; 29; 59; 55; 56; 60; 27; 55;
  61; 56; 62; 30; 57; 61; 58; 62; 28; 13; 28; 55; 56; 27; 55; 39;
  40; 57; 19; 39; 41; 40; 42; 56; 20; 58; 9; 20; 41; 43; 44; 42;
  21; 43; 39; 44; 40; 19; 45; 39; 46; 40; 22; 45; 46; 10; 4; 1;
  43; 4; 44; 10; 21; 45; 46; 22; 43; 39; 40; 45; 19; 39; 41; 44;
  42; 46; 20; 9; 39; 19; 20; 39; 47; 48; 23; 47; 51; 48; 52; 41;
  25; 51; 49; 52; 50; 40; 24; 49; 53; 50; 54; 42; 26; 53; 11; 54;
  12; 5; 47; 11; 48; 23; 49; 47; 50; 24; 51; 12; 52; 25; 49; 31;
  32; 51; 15; 31; 33; 32; 34; 48; 16; 33; 35; 34; 36; 52; 17; 35;
  53; 36; 54; 26; 37; 53; 38; 50; 18; 54; 8; 18; 7; 3; 18; 8;
  18; 35; 36; 17; 31; 7; 32; 15; 33; 31; 34; 16; 35; 33; 37; 32;
  36; 34; 38].

Theorem time5_9 : exact_times 5 9 161 (Some 339).
Proof.
  split; [exact Lower5_9.lower|]. split.
  - exists reach5_9. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exists clean5_9. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time5_9.
