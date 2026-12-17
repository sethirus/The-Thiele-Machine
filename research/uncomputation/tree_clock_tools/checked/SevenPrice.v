(* The earlier clocks are separate kernel checks. Use their exact
   lower predicates on the numbered heap. *)
From Coq Require Import List Arith Lia.
Require Import ch22_tree_floors Fast TreeView Fold Crossing Watch Exchange Meeting CleanSeven.
Import ListNotations Routes.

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

Lemma shallow j : j<5 -> exists n p,came j 7 n p /\ load p=1 /\ top p=true.
Proof.
 intro F.
 assert (W:exists ms,legal (tree_size j) (heap_kids (tree_size j)) 7 empty ms /\
       held (tree_size j) (run empty ms)=1 /\ run empty ms 0=true).
 { destruct j as [|[|[|[|[|j]]]]];[exists [0]|exists [1;2;0;1;2]|
   exists [3;4;1;5;6;2;0;2;5;6;1;3;4]|
   exists (omit_lift3 ++ [0] ++ rev omit_lift3)|exists clean4_7|lia];
   (split;[apply start_count;vm_compute;reflexivity|split;vm_compute;reflexivity]). }
 destruct W as (ms&L&C&T).
 exists (length ms),(view j 0 (run empty ms)). split.
 - apply to_trip;[unfold held;rewrite filter_empty;lia|exact L].
 - rewrite total_view,roots;auto.
Qed.

Lemma visit_clock h s t d : bounds h s t d -> clock h s t false.
Proof. intros H ms L R _. exact (proj1 (H ms L R)). Qed.
Lemma clean_clock_lower h s t d : bounds h s t (Some d) -> clock h s d true.
Proof. intros H ms L R E. exact (proj2 (H ms L R) (E eq_refl)). Qed.

Theorem combined
 (none:forall p,small 5 7 p -> top p=true -> False)
 (price:share 5 8 368 8)
 (e8:bounds 5 8 190 (Some 429)) (e9:bounds 5 9 161 (Some 339))
 (e10:bounds 5 10 140 (Some 295)) (e11:bounds 5 11 125 (Some 261))
 (n9:bounds 6 9 531 None) (n10:bounds 6 10 402 (Some 1001))
 (n11:forall ms,legal 127 (heap_kids 127) 11 empty ms /\
      (forall u,u<127 -> (run empty ms u=true <-> u=0)) -> 783<=length ms) :
 shared 6 9 1004 /\
 (legal 255 (heap_kids 255) 11 empty finish7 /\
   (forall u,u<255 -> (run empty finish7 u=true <-> u=0)) /\
   length finish7=2789) /\
 (forall ms,legal 255 (heap_kids 255) 11 empty ms ->
    (forall u,u<255 -> (run empty ms u=true <-> u=0)) -> 2789<=length ms).
Proof.
 pose proof (six_joint none shallow (clean_clock_lower _ _ _ _ e8)
   (clean_clock_lower _ _ _ _ e9) (clean_clock_lower _ _ _ _ e10)
   (visit_clock _ _ _ _ e8) (visit_clock _ _ _ _ e10) price) as J.
 split;[exact J|]. split;[exact seven_clean|]. intros ms L C.
 exact (seven_lower none (visit_clock _ _ _ _ e11) (visit_clock _ _ _ _ e10)
   (visit_clock _ _ _ _ n9) (clean_clock_lower _ _ _ _ n10)
   (fun u V _ W=>n11 u (conj V (W eq_refl))) J ms L
   (proj2 (C 0 (Nat.lt_0_succ _)) eq_refl) (fun _=>C)).
Qed.
Print Assumptions combined.
