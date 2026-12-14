(* These numbers concern the full symbolic recurrence in Prune.v.
   An identification of all its answers with legal plays is a separate step. *)
From Coq Require Import Arith Lia List Bool.
Require Import Prune Corners Packed.
Import ListNotations.

Definition minimum h spare r :=
 possible spare r (all_rows h) /\
 forall s,possible spare s (all_rows h) -> r<=s.

Definition boundary (l:list row) spare r :=
 let ok s:=existsb (fun a=>existsb (try_pair spare s a) l) l in
 ok r && negb (ok (pred r)).

Lemma minimum_ok cap h spare r : r<=cap ->
 boundary (packed cap h) spare r=true -> minimum h spare r.
Proof.
 intros L. unfold boundary. rewrite andb_true_iff,negb_true_iff.
 change (succeeds cap h spare r=true /\ succeeds cap h spare (pred r)=false -> minimum h spare r).
 intros [A B]. split;[now apply (@decides cap h spare r L)|].
 intros s (x&y&X&Y&U&V&T&H). destruct (le_dec r s);[assumption|].
 assert (D:possible spare (pred r) (all_rows h)).
 { exists x,y. split;[auto|]. split;[auto|]. split;[auto|]. split;[auto|].
   split;[lia|]. intros t I;specialize (H t I);lia. }
 apply (@decides cap h spare (pred r) ltac:(lia)) in D. congruence.
Qed.

Definition both cap h r c :=
 let l:=packed cap h in boundary l 0 r && boundary l 1 c.
Lemma both_ok cap h r c : r<=cap -> c<=cap ->
 both cap h r c=true -> minimum h 0 r /\ minimum h 1 c.
Proof.
 unfold both;rewrite andb_true_iff. intros A B [X Y];split;eapply minimum_ok;eauto.
Qed.

Theorem height1 : minimum 0 0 3 /\ minimum 0 1 3.
Proof. apply (both_ok 3);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height1.
Theorem height2 : minimum 1 0 4 /\ minimum 1 1 5.
Proof. apply (both_ok 5);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height2.
Theorem height3 : minimum 2 0 6 /\ minimum 2 1 7.
Proof. apply (both_ok 7);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height3.
Theorem height4 : minimum 3 0 8 /\ minimum 3 1 9.
Proof. apply (both_ok 9);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height4.
Theorem height5 : minimum 4 0 13 /\ minimum 4 1 13.
Proof. apply (both_ok 13);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height5.
Theorem height6 : minimum 5 0 18 /\ minimum 5 1 19.
Proof. apply (both_ok 19);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height6.
Theorem height7 : minimum 6 0 26 /\ minimum 6 1 27.
Proof. apply (both_ok 27);[lia|lia|vm_compute;reflexivity]. Qed.
Print Assumptions height7.
