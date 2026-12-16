(* If even a visit cannot attain its counting floor at this stock,
   a clean finish has two separate deficits of at least two moves. *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_tree_floors Early Recover Fill CleanFill Assign Least Printed.
Import ListNotations.

Lemma parity n k s xs : legal n k s empty xs ->
 exists u, length xs + held n (run empty xs) = 2*u.
Proof.
 intro L. assert (I:incl xs (seq 0 n)).
 { intros v V. apply in_seq. pose proof (legal_lt n k s empty xs v L V);lia. }
 rewrite <- (@counted xs (seq 0 n) (seq_NoDup n 0) I). unfold held.
 generalize (seq 0 n). intro d. induction d as [|v t [u U]].
 - exists 0;auto.
 - rewrite length_filter_cons. cbn [total]. rewrite run_parity.
   pose proof (Nat.div2_odd (occ xs v)).
   destruct (Nat.odd (occ xs v));cbn [empty xorb one Nat.b2n] in *.
   + exists (S (u+Nat.div2 (occ xs v)));lia.
   + exists (u+Nat.div2 (occ xs v));lia.
Qed.

Section Tree.
Variable h:nat.
Let n:=tree_size (S h).
Let k:=heap_kids n.
Variable s:nat.
Hypothesis small : S s <= n.
Hypothesis no_visit : ~visits h (S s).

Lemma expensive xs : legal n k (S s) empty xs ->
 run empty xs 0=true -> 2*n+2<=length xs+S s.
Proof.
 intros L A.
 assert (U:used n xs=n).
 { unfold used. rewrite filter_full,seq_length;auto.
   intros v V. apply in_seq in V. apply touched_active.
   eapply closure;[exact L| | |apply (all_below (S h));lia].
   - discriminate.
   - apply (run_changed xs empty 0);rewrite A;discriminate. }
 assert (I:incl xs (seq 0 n)).
 { intros v V. apply in_seq. pose proof (legal_lt n k (S s) empty xs v L V);lia. }
 destruct (balanced xs (seq 0 n)) as [P Q].
 rewrite (@counted xs (seq 0 n) (seq_NoDup n 0) I) in P,Q.
 fold (used n xs) in P,Q. fold (held n (run empty xs)) in P,Q.
 destruct (parity _ _ _ _ L) as [u E].
 assert (C:held n (run empty xs)<=S s).
 { apply (capacity n k _ _ _ L). unfold held;rewrite filter_empty;lia. }
 destruct (le_dec (2*n+2) (length xs+S s));auto.
 exfalso. apply no_visit.
 apply (proj2 (@reach_exact n (S s) k 0 (all_below (S h)) small)).
 exists xs. split;auto. split;auto. intro v.
 destruct (in_dec Nat.eq_dec v xs) as [V|V].
 - apply Q;[lia|now apply I].
 - rewrite occ_In in V;lia.
Qed.

Theorem twice_short xs : legal n k (S s) empty xs -> alone n 0 (run empty xs) ->
 4*n + 4 <= length xs + 2*(S s) + 1.
Proof.
 intros L A.
 assert (smaller:0<n) by lia.
 assert (proper:forall v,~In v (k v)).
 { intro v. unfold k,heap_kids. destruct (_ <? _);simpl;intuition lia. }
 assert (separate:forall v,~In 0 (k v)) by apply heap_root_not_kid.
   assert (I:In 0 xs).
   { apply (run_changed xs empty 0). rewrite (proj2 (A 0 smaller) eq_refl);discriminate. }
   destruct (last_split 0 xs I) as (p&q&->&N).
   pose proof L as Full. apply legal_app in L as [L [[_ [K G]] T]].
   rewrite run_app,run_cons in A.
   set (b:=run empty p) in *.
   assert (B:b 0=false).
   { pose proof (proj2 (A 0 smaller) eq_refl) as U.
     rewrite (run_untouched q _ _ N) in U.
     unfold toggle in U. rewrite Nat.eqb_refl in U. destruct (b 0);auto;discriminate. }
   assert (M:missing 0 (toggle 0 b) b).
   { unfold missing,toggle;rewrite Nat.eqb_refl,B. repeat split.
     intros x E;now rewrite (proj2 (Nat.eqb_neq x 0) E). }
   destruct (@root_fixed n s 0 k smaller separate q _ _ M N) as [X [W [Y Z]]].
   apply X in T.
   assert (E:agrees (run b q) empty).
   { intro u. destruct (Nat.eq_dec u 0) as [->|J];[exact Y|].
     rewrite (Z u J). unfold empty at 1.
     destruct (run (toggle 0 b) q u) eqn:U;auto.
     assert (V:u<n).
     { eapply held_from_empty;[exact Full|]. now rewrite run_app,run_cons. }
     exfalso;apply J. apply (A u V);exact U. }
   assert (H:held n b<=s) by (specialize (G B);lia).
   destruct (@turn n s 0 k proper smaller q b empty T H E) as [Q F].
   assert (K':ready 0 k (run empty (rev q))) by (intros c R;rewrite F;auto).
   assert (H':held n (run empty (rev q))<=s).
   { apply (@capacity n k s empty (rev q) Q). unfold held;rewrite filter_empty;lia. }
 assert (J:forall w, legal n k (S s) empty w -> ready 0 k (run empty w) ->
        held n (run empty w)<=s -> run empty w 0=false ->
        2*n+2 <= length w + 1 + S s).
 { intros w V D M0 Z0.
   replace (length w+1) with (length (w++[0])) by (rewrite app_length;reflexivity).
   apply expensive.
   - rewrite legal_app. split;[auto|]. split;[|constructor]. split;[exact smaller|]. split;[exact D|lia].
   - rewrite run_app. change (negb (run empty w 0)=true). now rewrite Z0. }
 pose proof (J p L K H B) as C.
 pose proof (J (rev q) (@more n s 0 k smaller _ _ Q) K' H' (eq_trans (F 0) B)) as D.
 rewrite app_length. simpl length. rewrite rev_length in D. lia.
Qed.
End Tree.

Definition outward : list nat := [
  63; 64; 31; 65; 66; 32; 15; 67; 68; 33; 69; 70; 34; 16;
  7; 15; 31; 63; 64; 32; 65; 66; 16; 33; 67; 68; 34; 69;
  70; 71; 72; 35; 73; 74; 36; 17; 75; 76; 37; 77; 78; 38;
  18; 8; 3; 8; 17; 35; 71; 72; 36; 73; 74; 18; 37; 75;
  76; 38; 77; 78; 79; 80; 39; 81; 82; 40; 19; 83; 84; 41;
  85; 86; 42; 20; 9; 19; 39; 79; 80; 40; 81; 82; 20; 41;
  83; 84; 42; 85; 86; 91; 92; 45; 93; 94; 46; 22; 45; 91;
  92; 46; 93; 94; 111; 112; 55; 113; 114; 56; 27; 55; 111; 112;
  56; 113; 114; 115; 116; 57; 117; 118; 58; 28; 13; 28; 57; 115;
  116; 58; 117; 118; 119; 120; 59; 121; 122; 60; 29; 59; 119; 120;
  60; 121; 122; 123; 124; 61; 125; 126; 62; 30; 14; 6; 14; 30;
  61; 123; 124; 62; 125; 126; 95; 96; 47; 97; 98; 48; 23; 47;
  95; 96; 48; 97; 98; 99; 100; 49; 101; 102; 50; 24; 11; 24;
  49; 99; 100; 50; 101; 102; 103; 104; 51; 105; 106; 52; 25; 51;
  103; 104; 52; 105; 106; 107; 108; 53; 109; 110; 54; 26; 53; 107;
  108; 54; 109; 110; 87; 88; 43; 87; 88; 89; 90; 44; 21; 44;
  89; 90; 10; 4; 1; 4; 10; 12; 5; 12; 2].
Definition inside := firstn 207 outward ++ [109] ++ firstn 2 (skipn 207 outward)
                      ++ [109] ++ skipn 209 outward.
Definition trip := outward ++ [0] ++ rev inside.

Definition done s w := legal 127 (heap_kids 127) s empty w /\
                        alone 127 0 (run empty w).
Theorem upper : done 18 trip /\ length trip = 473.
Proof.
 split; [split|reflexivity].
 - apply legalb_sound; vm_compute; reflexivity.
 - unfold alone; apply alone_check; vm_compute; reflexivity.
Qed.

Lemma six : threshold 5 18 19.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 paper)))))). Qed.

Theorem seventeen w : done 17 w -> 477 <= length w.
Proof.
 intros [L A].
 assert (N:~visits 5 17).
 { intros P. pose proof (proj1 (proj2 six 17 ltac:(lia) ltac:(vm_compute;lia)) P). lia. }
 pose proof (twice_short 5 16 ltac:(vm_compute;lia) N w L A) as R.
 change (512<=length w + 34 + 1) in R. lia.
Qed.

Theorem eighteen w : done 18 w -> 473 <= length w.
Proof.
 intros [L A].
 pose proof (tree_clean_floor 6 18 w L A) as B. change (471<=length w) in B.
 assert (U:length w <> 471).
 { intros E. assert (G:cleans 5 18).
   { exists w. split;[exact L|split;[exact A|]]. rewrite E;reflexivity. }
   pose proof (proj2 (proj2 six 18 ltac:(lia) ltac:(vm_compute;lia)) G);lia. }
 destruct (parity _ _ _ _ L) as [u Q].
 assert (V:held 127 (run empty w)=1).
 { unfold held. rewrite filter_ext_in with (g:=fun i=>i =? 0).
   - reflexivity.
   - intros i I. apply in_seq in I. apply Bool.eq_true_iff_eq.
     rewrite Nat.eqb_eq. apply A;lia. }
 lia.
Qed.
Print Assumptions twice_short.
Print Assumptions upper.
Print Assumptions seventeen.
Print Assumptions eighteen.
