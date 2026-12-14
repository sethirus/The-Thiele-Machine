(* Unmarked moves, heap addresses starting at zero. In each list the last
   root placement is omitted. At heights 3, 4, 6 and 7 we also try leaving
   the last lift out. This fits in the larger stock, shortens the visit by
   one and gives a reversible prefix small enough to undo beside the root.
   At height 5 the original prefix already fits beside the root.

   Each witness is a list of individual toggles. We use no correctness
   assumption about the program which proposed the moves. The theorems
   paced_opt and tidy_opt turn matching a floor into minimality at this
   stock. They do not imply this is the first stock to attain the floor. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_tree_floors.
Import ListNotations.

(* The board remains the book's predicate on places. Count the pennies
   once per move instead of scanning every vertex after each placement.
   Even an upper bound on the count suffices to justify the next move. *)
Lemma lift_frees n b v : v < n -> b v = true ->
  S (held n (toggle v b)) <= held n b.
Proof.
  intros V B. unfold held.
  change (length (v :: filter (toggle v b) (seq 0 n)) <= length (filter b (seq 0 n))).
  assert (bare : toggle v b v = false) by (unfold toggle; now rewrite Nat.eqb_refl,B).
  apply NoDup_incl_length.
  - constructor; [intro I; apply filter_In in I as [_ H]; congruence |apply NoDup_filter,seq_NoDup].
  - intros u [<-|I].
    + apply filter_In. split; [apply in_seq;lia|assumption].
    + apply filter_In in I as [U X]. apply filter_In. split; [exact U|].
      unfold toggle in X. destruct (Nat.eqb_spec u v) as [->|D];assumption.
Qed.

Fixpoint check_count n kids room (b:board) (load:nat) (ms:list nat) :=
  match ms with
  | [] => true
  | v::rest =>
      let used := b v in
      (v <? n) && forallb b (kids v) && (used || (load <? room)) &&
      check_count n kids room (toggle v b) (if used then pred load else S load) rest
  end.

Lemma count_safe n kids room ms : forall b load,
  held n b <= load -> check_count n kids room b load ms = true ->
  legal n kids room b ms.
Proof.
  induction ms as [|v ms IH];intros b load L H;[exact I|].
  cbn [check_count] in H. apply andb_true_iff in H as [H R].
  apply andb_true_iff in H as [H F]. apply andb_true_iff in H as [V X].
  apply Nat.ltb_lt in V. split.
  - split; [exact V|]. split.
    + now apply forallb_forall.
    + intro E. rewrite E in F. cbn [orb] in F. apply Nat.ltb_lt in F. lia.
  - eapply IH; [|exact R]. destruct (b v) eqn:E.
    + pose proof (lift_frees n b v V E). lia.
    + destruct (held_toggle n b v). lia.
Qed.

Lemma start_count n kids room ms :
  check_count n kids room empty 0 ms = true -> legal n kids room empty ms.
Proof. apply count_safe. unfold held. now rewrite filter_empty. Qed.
Print Assumptions start_count.

Definition paced h s moves :=
 legal (tree_size h) (heap_kids (tree_size h)) s empty moves /\
 run empty moves 0 = true /\ length moves = 2*tree_size h-s.

Definition tidy h s moves :=
 legal (tree_size h) (heap_kids (tree_size h)) s empty moves /\
 (forall u, u<tree_size h -> (run empty moves u=true <-> u=0)) /\
 length moves = 4*tree_size h-1-2*s.

Lemma paced_opt h s ms : paced h s ms -> forall ys,
 legal (tree_size h) (heap_kids (tree_size h)) s empty ys ->
 run empty ys 0 = true -> length ms <= length ys.
Proof.
 intros [_ [_ E]] ys L G. rewrite E. exact (tree_reach_floor h s ys L G).
Qed.
Lemma tidy_opt h s ms : tidy h s ms -> forall ys,
 legal (tree_size h) (heap_kids (tree_size h)) s empty ys ->
 (forall u, u<tree_size h -> (run empty ys u=true <-> u=0)) -> length ms <= length ys.
Proof.
 intros [_ [_ E]] ys L G. rewrite E. exact (tree_clean_floor h s ys L G).
Qed.
Print Assumptions paced_opt.
Print Assumptions tidy_opt.

Definition work3 : list nat := [
  11; 12; 5; 11; 12; 13; 14; 6; 2; 6; 13; 14; 7; 8; 3; 7;
  8; 9; 10; 4; 9; 10; 1].
Theorem reach3 : paced 3 6 (work3 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions reach3.
Definition omit_lift3 := firstn 21 work3 ++ skipn 22 work3.
Theorem clean3 : tidy 3 7 (omit_lift3 ++ [0] ++ rev omit_lift3).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions clean3.
Theorem extra3 : paced 3 7 (omit_lift3 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions extra3.

Definition work4 : list nat := [
  23; 24; 11; 25; 26; 12; 5; 11; 23; 24; 12; 25; 26; 15; 16; 7;
  17; 18; 8; 3; 7; 15; 16; 8; 17; 18; 19; 20; 9; 19; 20; 21;
  22; 10; 4; 1; 4; 10; 21; 22; 27; 28; 13; 27; 28; 29; 30; 14;
  29; 30; 6; 2; 6].
Theorem reach4 : paced 4 8 (work4 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions reach4.
Definition omit_lift4 := firstn 52 work4 ++ skipn 53 work4.
Theorem clean4 : tidy 4 9 (omit_lift4 ++ [0] ++ rev omit_lift4).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions clean4.
Theorem extra4 : paced 4 9 (omit_lift4 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions extra4.

Definition work5 : list nat := [
  47; 48; 23; 49; 50; 24; 11; 23; 47; 48; 24; 49; 50; 51; 52; 25;
  53; 54; 26; 12; 5; 12; 25; 51; 52; 26; 53; 54; 55; 56; 27; 57;
  58; 28; 13; 27; 55; 56; 28; 57; 58; 59; 60; 29; 61; 62; 30; 14;
  6; 2; 6; 14; 29; 59; 60; 30; 61; 62; 39; 40; 19; 41; 42; 20;
  9; 19; 39; 40; 20; 41; 42; 31; 32; 15; 33; 34; 16; 7; 15; 31;
  32; 16; 33; 34; 35; 36; 17; 35; 36; 37; 38; 18; 8; 3; 8; 18;
  37; 38; 43; 44; 21; 43; 44; 45; 46; 22; 45; 46; 10; 4; 10; 1].
Theorem reach5 : paced 5 13 (work5 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions reach5.
Theorem clean5 : tidy 5 13 (work5 ++ [0] ++ rev work5).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions clean5.

Definition work6 : list nat := [
  95; 96; 47; 97; 98; 48; 23; 99; 100; 49; 101; 102; 50; 24; 11; 23;
  47; 95; 96; 48; 97; 98; 24; 49; 99; 100; 50; 101; 102; 103; 104; 51;
  105; 106; 52; 25; 107; 108; 53; 109; 110; 54; 26; 12; 5; 12; 25; 51;
  103; 104; 52; 105; 106; 26; 53; 107; 108; 54; 109; 110; 111; 112; 55; 113;
  114; 56; 27; 115; 116; 57; 117; 118; 58; 28; 13; 27; 55; 111; 112; 56;
  113; 114; 28; 57; 115; 116; 58; 117; 118; 119; 120; 59; 121; 122; 60; 29;
  59; 119; 120; 60; 121; 122; 123; 124; 61; 125; 126; 62; 30; 14; 6; 2;
  6; 14; 30; 61; 123; 124; 62; 125; 126; 63; 64; 31; 65; 66; 32; 15;
  31; 63; 64; 32; 65; 66; 67; 68; 33; 69; 70; 34; 16; 7; 16; 33;
  67; 68; 34; 69; 70; 71; 72; 35; 73; 74; 36; 17; 35; 71; 72; 36;
  73; 74; 75; 76; 37; 77; 78; 38; 18; 8; 3; 8; 18; 37; 75; 76;
  38; 77; 78; 87; 88; 43; 89; 90; 44; 21; 43; 87; 88; 44; 89; 90;
  91; 92; 45; 93; 94; 46; 22; 10; 22; 45; 91; 92; 46; 93; 94; 79;
  80; 39; 81; 82; 40; 19; 39; 79; 80; 40; 81; 82; 83; 84; 41; 83;
  84; 85; 86; 42; 20; 9; 20; 42; 85; 4; 1].
Theorem reach6 : paced 6 18 (work6 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions reach6.
Definition omit_lift6 := firstn 232 work6 ++ skipn 233 work6.
Theorem clean6 : tidy 6 19 (omit_lift6 ++ [0] ++ rev omit_lift6).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions clean6.
Theorem extra6 : paced 6 19 (omit_lift6 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions extra6.

Definition work7 : list nat := [
  223; 224; 111; 225; 226; 112; 55; 227; 228; 113; 229; 230; 114; 56; 27; 55;
  111; 223; 224; 112; 225; 226; 56; 113; 227; 228; 114; 229; 230; 231; 232; 115;
  233; 234; 116; 57; 235; 236; 117; 237; 238; 118; 58; 28; 13; 28; 57; 115;
  231; 232; 116; 233; 234; 58; 117; 235; 236; 118; 237; 238; 239; 240; 119; 241;
  242; 120; 59; 243; 244; 121; 245; 246; 122; 60; 29; 59; 119; 239; 240; 120;
  241; 242; 60; 121; 243; 244; 122; 245; 246; 247; 248; 123; 249; 250; 124; 61;
  251; 252; 125; 253; 254; 126; 62; 30; 14; 6; 14; 30; 61; 123; 247; 248;
  124; 249; 250; 62; 125; 251; 252; 126; 253; 254; 191; 192; 95; 193; 194; 96;
  47; 195; 196; 97; 197; 198; 98; 48; 23; 47; 95; 191; 192; 96; 193; 194;
  48; 97; 195; 196; 98; 197; 198; 199; 200; 99; 201; 202; 100; 49; 203; 204;
  101; 205; 206; 102; 50; 24; 11; 24; 49; 99; 199; 200; 100; 201; 202; 50;
  101; 203; 204; 102; 205; 206; 215; 216; 107; 217; 218; 108; 53; 219; 220; 109;
  221; 222; 110; 54; 26; 53; 107; 215; 216; 108; 217; 218; 54; 109; 219; 220;
  110; 221; 222; 127; 128; 63; 129; 130; 64; 31; 131; 132; 65; 133; 134; 66;
  32; 15; 31; 63; 127; 128; 64; 129; 130; 32; 65; 131; 132; 66; 133; 134;
  143; 144; 71; 145; 146; 72; 35; 147; 148; 73; 149; 150; 74; 36; 17; 35;
  71; 143; 144; 72; 145; 146; 36; 73; 147; 148; 74; 149; 150; 159; 160; 79;
  161; 162; 80; 39; 163; 164; 81; 165; 166; 82; 40; 19; 39; 79; 159; 160;
  80; 161; 162; 40; 81; 163; 164; 82; 165; 166; 175; 176; 87; 177; 178; 88;
  43; 179; 180; 89; 181; 182; 90; 44; 21; 43; 87; 175; 176; 88; 177; 178;
  44; 89; 179; 180; 90; 181; 182; 135; 136; 67; 137; 138; 68; 33; 67; 135;
  136; 68; 137; 138; 139; 140; 69; 141; 142; 70; 34; 16; 7; 16; 34; 69;
  139; 140; 70; 141; 142; 151; 152; 75; 153; 154; 76; 37; 75; 151; 152; 76;
  153; 154; 155; 156; 77; 157; 158; 78; 38; 18; 8; 3; 8; 18; 38; 77;
  155; 156; 78; 157; 158; 167; 168; 83; 169; 170; 84; 41; 83; 167; 168; 84;
  169; 170; 171; 172; 85; 173; 174; 86; 42; 20; 9; 20; 42; 85; 171; 172;
  86; 173; 174; 183; 184; 91; 185; 186; 92; 45; 91; 183; 184; 92; 185; 186;
  187; 188; 93; 189; 190; 94; 46; 93; 187; 188; 94; 189; 190; 207; 208; 103;
  209; 210; 104; 51; 103; 207; 208; 104; 209; 210; 211; 212; 105; 211; 212; 213;
  214; 106; 52; 25; 52; 106; 213; 214; 22; 10; 4; 1; 4; 10; 22; 12;
  5; 12; 2].
Theorem reach7 : paced 7 26 (work7 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions reach7.
Definition omit_lift7 := firstn 481 work7 ++ skipn 482 work7.
Theorem clean7 : tidy 7 27 (omit_lift7 ++ [0] ++ rev omit_lift7).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; [apply alone_check; vm_compute; reflexivity|reflexivity].
Qed.
Print Assumptions clean7.
Theorem extra7 : paced 7 27 (omit_lift7 ++ [0]).
Proof.
  split; [apply start_count; vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
Print Assumptions extra7.
