From Coq Require Import List Arith Bool Lia.
Require Import ch22_tree_floors.
Import ListNotations.

(* This file uses the paper's address minus one. *)
Definition A := [true;true;true;false;false;true;true].
Definition B := [true;true;false;false;true;true;true].
Definition walkA := [3;4;1;3;4;5;6;2;0].
Definition walkB := [3;4;1;3;5;6;2;0;2].
Definition recover := walkA ++ [2;4].
Definition snapshot (b:board) := map b (seq 0 7).

(* Truncated distances from empty. Values on unreachable positions can
   be arbitrary provided no permitted move raises the label by over one. *)
Fixpoint number l :=
  match l with
  | [] => 0
  | b::t => one b + 2 * number t
  end.
Definition tags5 := [
  0;11;5;11;5;11;10;11;1;11;4;11;6;11;9;10;
  1;11;4;11;6;11;9;10;2;11;3;11;7;10;8;9;
  1;11;6;11;4;11;9;10;2;11;5;11;5;11;8;9;
  2;11;5;11;5;11;8;9;3;11;4;11;6;11;7;11;
  1;11;6;11;4;11;9;10;2;11;5;11;5;11;8;9;
  2;11;5;11;5;11;8;9;3;11;4;11;6;11;7;11;
  2;11;7;10;3;11;8;9;3;11;6;11;4;11;7;11;
  3;11;6;11;4;11;7;11;4;11;5;11;5;11;11;11].
Definition tags6 := [
  0;11;5;11;5;11;10;11;1;11;4;11;6;11;9;10;
  1;11;4;11;6;11;9;10;2;11;3;11;7;10;8;9;
  1;11;6;11;4;11;9;10;2;11;5;10;5;10;8;9;
  2;11;5;10;5;10;8;9;3;11;4;11;6;9;7;8;
  1;11;6;11;4;11;9;10;2;11;5;10;5;10;8;9;
  2;11;5;10;5;10;8;9;3;11;4;11;6;9;7;8;
  2;11;7;10;3;11;8;9;3;11;6;9;4;11;7;8;
  3;11;6;9;4;11;7;8;4;11;5;10;5;10;6;11].

Definition score tags (b:board) := nth (number (snapshot b)) tags 11.
Definition bit (p:bool->bool) := p false && p true.
Lemma both p : bit p=true -> forall x, p x=true.
Proof. unfold bit. rewrite andb_true_iff. intros [F T] [];assumption. Qed.

Definition test slots labels b :=
  forallb (fun v => negb (can_toggleb 7 (heap_kids 7) slots b v) ||
    (score labels (toggle v b) <=? S (score labels b))) (seq 0 7).
Definition all_tests slots labels :=
  bit (fun a => bit (fun b => bit (fun c => bit (fun d =>
    bit (fun e => bit (fun f => bit (fun g =>
      test slots labels (fun i => nth i [a;b;c;d;e;f;g] false)))))))).

Lemma test_lookup slots labels b :
  all_tests slots labels=true -> test slots labels b=true.
Proof.
  unfold all_tests. intro P.
  pose proof (both _ P (b 0)) as P1.
  pose proof (both _ P1 (b 1)) as P2.
  pose proof (both _ P2 (b 2)) as P3.
  pose proof (both _ P3 (b 3)) as P4.
  pose proof (both _ P4 (b 4)) as P5.
  pose proof (both _ P5 (b 5)) as P6.
  exact (both _ P6 (b 6)).
Qed.

Lemma times slots labels : all_tests slots labels=true ->
  score labels empty=0 -> forall ms,
  legal 7 (heap_kids 7) slots empty ms ->
  score labels (run empty ms) <= length ms.
Proof.
  intros H Z ms. replace (length ms) with (score labels empty + length ms) by lia.
  generalize empty as b. induction ms as [|v ms IH];intros b L.
  - change (score labels b <= score labels b+0). lia.
  - destruct L as [[V [R S]] L].
    specialize (IH _ L).
    pose proof (test_lookup _ _ b H) as F. unfold test in F.
    apply forallb_forall with (x:=v) in F; [|apply in_seq;lia].
    assert (C:can_toggleb 7 (heap_kids 7) slots b v=true).
    { unfold can_toggleb. rewrite !andb_true_iff. split.
      - split; [now apply Nat.ltb_lt|now apply forallb_forall].
      - destruct (b v); [reflexivity|]. cbn [orb]. apply Nat.ltb_lt,S;reflexivity. }
    rewrite C in F. cbn [negb orb] in F. apply Nat.leb_le in F.
    rewrite run_cons. cbn [length]. lia.
Qed.


Definition best slots target ms d :=
  legal 7 (heap_kids 7) slots empty ms /\ snapshot (run empty ms)=target /\
  length ms=d /\ forall ys, legal 7 (heap_kids 7) slots empty ys ->
  snapshot (run empty ys)=target -> length ms<=length ys.
Lemma five : all_tests 5 tags5=true. Proof. vm_compute;reflexivity. Qed.
Lemma six : all_tests 6 tags6=true. Proof. vm_compute;reflexivity. Qed.
Lemma minimum slots labels target ms d :
  all_tests slots labels=true -> score labels empty=0 ->
  nth (number target) labels 11=d ->
  legal 7 (heap_kids 7) slots empty ms -> snapshot (run empty ms)=target ->
  length ms=d -> best slots target ms d.
Proof.
  intros H Z D V A E. split;[exact V|]. split;[assumption|]. split;[assumption|].
  intros ys L F. pose proof (times _ _ H Z _ L) as G.
  unfold score in G. now rewrite F,D,<-E in G.
Qed.
Theorem pocket : best 6 A walkA 9 /\ best 6 B walkB 9 /\
                 best 5 A walkA 9 /\ best 5 B recover 11.
Proof.
  split; [|split;[|split]]; eapply minimum;
   [exact six| | | | | |exact six| | | | | |exact five| | | | | |exact five| | | | | ];
   first [reflexivity|apply legalb_sound;vm_compute;reflexivity].
Qed.
Print Assumptions pocket.

(* A play with two free changes of picture. The changes are deliberately
   outside [legal]. Each exchanges A and B in the branch below place 2,
   keeping all positions outside that branch fixed. *)
Definition first14 := [7;8;3;7;8;9;10;11;12;5;11;4;12;1].
Definition middle28 := [9;7;3;7;8;10;13;14;6;2;13;0;2;13;
                         6;7;13;11;14;12;5;8;11;3;7;9;12;10].
Definition last9 := [1;4;7;8;3;7;8;9;10].
Definition change_picture b := toggle 8 (toggle 4 b).
Definition at14 := run empty first14.
Definition at42 := run (change_picture at14) middle28.
Definition at51 := run (change_picture at42) last9.
Definition branch (b:board) := map b [1;3;4;7;8;9;10].
Definition outside (b:board) := map b [0;2;5;6;11;12;13;14].
Definition segment := legal 15 (heap_kids 15) 6.

Theorem shortcut :
  length first14=14 /\ length (first14++middle28)=42 /\
  length (first14++middle28++last9)=51 /\
  segment empty first14 /\
  branch at14=A /\ branch (change_picture at14)=B /\
  outside at14=outside (change_picture at14) /\ at14 5=true /\
  segment (change_picture at14) middle28 /\
  branch at42=B /\ branch (change_picture at42)=A /\
  outside at42=outside (change_picture at42) /\ at42 0=true /\
  segment (change_picture at42) last9 /\
  (forall v,v<15 -> (at51 v=true <-> v=0)).
Proof.
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[apply legalb_sound;vm_compute;reflexivity|].
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  split;[apply legalb_sound;vm_compute;reflexivity|].
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
  split;[apply legalb_sound;vm_compute;reflexivity|].
  apply alone_check;vm_compute;reflexivity.
Qed.
Print Assumptions shortcut.
