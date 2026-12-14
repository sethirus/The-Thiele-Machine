From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors TreeView Fold Fast.
Require Lower3_5 Lower3_6 Lower4_6 Lower4_7 Lower4_8 Lower5_8.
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

Lemma on_both_floors h s ms xs : paced h s ms -> tidy h s xs ->
  exact_times h s (2*tree_size h-s) (Some (4*tree_size h-1-2*s)).
Proof.
  intros P T. split.
  - intros ys L G. split; [now apply tree_reach_floor|apply tree_clean_floor;assumption].
  - split; [exists ms|exists xs];assumption.
Qed.

Definition reach3_5 : list nat := [
  7; 8; 3; 9; 10; 7; 4; 8; 1; 4; 9; 11; 12; 10; 5; 11;
  7; 12; 8; 3; 13; 7; 14; 8; 6; 13; 14; 2; 0].

Theorem time3_5 : exact_times 3 5 29 None.
Proof.
  split; [exact Lower3_5.lower|]. split.
  - exists reach3_5. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exact I.
Qed.
Print Assumptions time3_5.

Definition clean3_6 : list nat := [
  7; 8; 3; 9; 10; 4; 7; 1; 4; 7; 3; 7; 11; 12; 9; 5;
  11; 13; 12; 14; 8; 6; 13; 2; 10; 0; 2; 13; 6; 13; 7; 8;
  14; 3; 7; 11; 8; 12; 5; 9; 11; 10; 12; 4; 1; 4; 7; 8;
  3; 7; 9; 8; 10].

Theorem time3_6 : exact_times 3 6 24 (Some 53).
Proof.
  split; [exact Lower3_6.lower|]. split.
  - exists (work3 ++ [0]). exact reach3.
  - exists clean3_6. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time3_6.

Theorem time3_7 : exact_times 3 7 23 (Some 45).
Proof.
  exact (on_both_floors _ _ _ _ extra3 clean3).
Qed.
Print Assumptions time3_7.

Definition reach4_6 : list nat := [
  15; 16; 7; 17; 18; 8; 15; 3; 8; 15; 7; 15; 19; 20; 17; 9;
  19; 21; 20; 22; 16; 10; 21; 4; 18; 1; 4; 21; 10; 21; 15; 16;
  22; 7; 15; 19; 16; 20; 9; 17; 19; 18; 20; 8; 3; 8; 15; 16;
  7; 15; 23; 24; 17; 11; 23; 25; 24; 26; 16; 12; 18; 5; 12; 25;
  27; 28; 26; 13; 27; 23; 28; 24; 11; 29; 23; 30; 24; 14; 29; 30;
  6; 2; 6; 0].

Theorem time4_6 : exact_times 4 6 84 None.
Proof.
  split; [exact Lower4_6.lower|]. split.
  - exists reach4_6. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exact I.
Qed.
Print Assumptions time4_6.

Definition reach4_7 : list nat := [
  15; 16; 7; 17; 18; 8; 3; 7; 8; 15; 23; 24; 11; 23; 25; 17;
  26; 16; 12; 18; 5; 12; 23; 11; 23; 19; 20; 25; 9; 19; 21; 20;
  22; 24; 10; 21; 4; 26; 1; 4; 21; 10; 21; 27; 28; 22; 13; 27;
  19; 28; 20; 9; 29; 19; 30; 20; 14; 29; 30; 6; 2; 6; 0].

Definition clean4_7 : list nat := [
  15; 16; 7; 17; 18; 8; 15; 19; 20; 17; 9; 19; 21; 20; 22; 16;
  10; 21; 18; 3; 22; 4; 1; 3; 15; 4; 16; 7; 19; 15; 20; 9;
  17; 19; 18; 8; 21; 17; 22; 10; 21; 23; 24; 16; 11; 23; 25; 20;
  26; 18; 12; 22; 5; 12; 23; 11; 23; 27; 28; 25; 13; 27; 29; 28;
  30; 24; 14; 29; 30; 6; 26; 2; 0; 2; 27; 6; 28; 13; 27; 23;
  24; 28; 11; 23; 29; 24; 30; 14; 25; 29; 26; 30; 12; 5; 12; 23;
  24; 11; 23; 15; 16; 25; 7; 15; 17; 16; 18; 24; 8; 26; 3; 8;
  17; 19; 20; 18; 9; 19; 15; 20; 16; 7; 21; 15; 22; 16; 10; 21;
  4; 1; 21; 4; 10; 19; 20; 9; 19; 15; 16; 21; 7; 15; 17; 20;
  18; 22; 8; 3; 15; 7; 8; 15; 17; 16; 18].

Theorem time4_7 : exact_times 4 7 63 (Some 155).
Proof.
  split; [exact Lower4_7.lower|]. split.
  - exists reach4_7. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exists clean4_7. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time4_7.

Definition clean4_8 : list nat := [
  15; 16; 7; 17; 18; 8; 3; 7; 8; 23; 24; 11; 15; 25; 17; 26;
  16; 12; 18; 5; 11; 12; 23; 19; 20; 9; 19; 21; 25; 22; 24; 10;
  26; 4; 10; 19; 9; 19; 27; 28; 21; 13; 27; 29; 28; 30; 20; 14;
  29; 30; 6; 2; 6; 22; 1; 0; 1; 6; 2; 27; 6; 28; 13; 27;
  15; 16; 28; 7; 15; 29; 16; 30; 14; 17; 29; 18; 30; 8; 3; 8;
  15; 16; 7; 15; 23; 24; 17; 11; 23; 25; 16; 26; 18; 12; 5; 23;
  11; 12; 23; 19; 20; 9; 25; 21; 24; 22; 26; 10; 4; 9; 10; 19;
  21; 20; 22].

Theorem time4_8 : exact_times 4 8 54 (Some 115).
Proof.
  split; [exact Lower4_8.lower|]. split.
  - exists (work4 ++ [0]). exact reach4.
  - exists clean4_8. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time4_8.

Theorem time4_9 : exact_times 4 9 53 (Some 105).
Proof.
  exact (on_both_floors _ _ _ _ extra4 clean4).
Qed.
Print Assumptions time4_9.

Definition reach5_8 : list nat := [
  31; 32; 15; 33; 34; 16; 7; 15; 16; 39; 40; 19; 31; 41; 33; 42;
  32; 20; 34; 9; 19; 20; 39; 35; 36; 17; 35; 37; 41; 38; 40; 18;
  42; 8; 18; 35; 17; 35; 43; 44; 37; 21; 43; 45; 44; 46; 36; 22;
  45; 46; 10; 4; 10; 38; 3; 1; 3; 10; 4; 43; 10; 44; 21; 43;
  31; 32; 44; 15; 31; 45; 32; 46; 22; 33; 45; 34; 46; 16; 7; 16;
  31; 32; 15; 31; 39; 40; 33; 19; 39; 41; 32; 42; 34; 20; 9; 39;
  19; 20; 39; 35; 36; 17; 41; 37; 40; 38; 42; 18; 8; 17; 18; 47;
  48; 23; 35; 47; 51; 52; 48; 25; 51; 49; 52; 50; 37; 24; 49; 53;
  50; 54; 36; 26; 53; 11; 54; 12; 38; 5; 11; 47; 12; 48; 23; 51;
  47; 52; 25; 49; 51; 50; 24; 53; 49; 54; 26; 53; 55; 56; 48; 27;
  55; 57; 52; 58; 50; 28; 54; 13; 28; 55; 27; 55; 59; 60; 57; 29;
  59; 61; 60; 62; 56; 30; 58; 14; 30; 61; 62; 6; 2; 0].

Definition clean5_8 : list nat := [
  31; 32; 15; 33; 34; 16; 7; 15; 16; 39; 40; 19; 31; 41; 33; 42;
  32; 20; 34; 9; 19; 20; 39; 35; 36; 17; 35; 37; 41; 38; 40; 18;
  42; 8; 18; 35; 17; 35; 43; 44; 37; 21; 43; 45; 44; 46; 36; 22;
  45; 46; 10; 4; 10; 38; 3; 1; 3; 10; 4; 43; 10; 44; 21; 43;
  31; 32; 44; 15; 31; 45; 32; 46; 22; 33; 45; 34; 46; 16; 7; 16;
  31; 32; 15; 31; 39; 40; 33; 19; 39; 41; 32; 42; 34; 20; 9; 39;
  19; 20; 39; 35; 36; 17; 41; 37; 40; 38; 42; 18; 8; 17; 18; 47;
  48; 23; 35; 47; 51; 52; 48; 25; 51; 49; 52; 50; 37; 24; 49; 53;
  50; 54; 36; 26; 53; 11; 54; 12; 38; 5; 11; 47; 12; 48; 23; 51;
  47; 52; 25; 49; 51; 50; 24; 53; 49; 54; 26; 53; 55; 56; 48; 27;
  55; 57; 52; 58; 50; 28; 54; 13; 28; 55; 27; 55; 59; 60; 57; 29;
  59; 61; 60; 62; 56; 30; 61; 62; 14; 6; 14; 58; 2; 0; 2; 14;
  6; 59; 14; 60; 29; 59; 55; 56; 60; 27; 55; 61; 56; 62; 30; 57;
  61; 58; 62; 28; 13; 28; 55; 56; 27; 55; 47; 48; 57; 23; 47; 49;
  48; 50; 56; 24; 58; 11; 24; 49; 51; 52; 50; 25; 51; 47; 52; 48;
  23; 53; 47; 54; 48; 26; 53; 12; 5; 53; 12; 26; 51; 52; 25; 51;
  47; 48; 53; 23; 47; 49; 52; 50; 54; 24; 11; 47; 23; 24; 47; 31;
  32; 15; 31; 33; 49; 34; 48; 16; 50; 7; 16; 31; 15; 31; 35; 36;
  33; 17; 35; 37; 36; 38; 32; 18; 37; 8; 34; 3; 8; 37; 18; 37;
  31; 32; 38; 15; 31; 35; 32; 36; 17; 33; 35; 34; 36; 16; 7; 16;
  31; 32; 15; 31; 39; 40; 33; 19; 39; 41; 40; 42; 32; 20; 34; 9;
  20; 41; 43; 44; 42; 21; 43; 39; 44; 40; 19; 45; 39; 46; 40; 22;
  45; 46; 10; 4; 1; 43; 4; 44; 10; 21; 45; 46; 22; 43; 39; 40;
  45; 19; 39; 41; 44; 42; 46; 20; 9; 39; 19; 20; 39; 31; 32; 15;
  31; 35; 32; 36; 41; 17; 35; 33; 36; 34; 40; 16; 33; 37; 34; 38;
  42; 18; 37; 7; 38; 8; 3; 31; 7; 32; 15; 33; 31; 34; 16; 35;
  8; 36; 17; 37; 35; 38; 18; 33; 37; 32; 36; 34; 38].

Theorem time5_8 : exact_times 5 8 190 (Some 429).
Proof.
  split; [exact Lower5_8.lower|]. split.
  - exists reach5_8. split; [apply start_count; vm_compute; reflexivity|].
    split; vm_compute; reflexivity.
  - exists clean5_8. split; [apply start_count; vm_compute; reflexivity|].
    split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions time5_8.
