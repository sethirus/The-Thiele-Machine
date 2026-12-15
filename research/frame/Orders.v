(* SCOPE NOTE: standalone proof scope. These are the information floors.
   The published optima for eight wires and twelve cards are separate citations. *)
From Coq Require Import Arith ZArith Lia List Sorting.Permutation.
Require Import ch22_toll.

Fixpoint orders n : Z :=
  match n with 0 => 1%Z | S k => (Z.of_nat n * orders k)%Z end.

Lemma counts n : orders n = Z.of_nat (fact n).
Proof.
  induction n as [|n I]; [reflexivity|].
  change (Z.of_nat (S n) * orders n = Z.of_nat (S n * fact n))%Z.
  rewrite I, Nat2Z.inj_mul. reflexivity.
Qed.

Definition brackets n k :=
  (2 ^ Z.of_nat (k-1) < orders n <= 2 ^ Z.of_nat k)%Z.

Theorem floors : brackets 3 3 /\ brackets 8 16 /\ brackets 12 29.
Proof. vm_compute. intuition discriminate. Qed.

Lemma least n k d : brackets n k -> fact n <= 2^d -> k<=d.
Proof.
  intros [L U] H. destruct (le_lt_dec k d); [auto|].
  assert (P:2^d<=2^(k-1)) by (apply Nat.pow_le_mono_r;lia).
  rewrite counts in L. change (Z.of_nat 2 ^ Z.of_nat (k-1) < Z.of_nat (fact n))%Z in L.
  rewrite <- Nat2Z.inj_pow in L. lia.
Qed.

Theorem eight net sorted :
  (forall p, Permutation.Permutation p (List.seq 1 8) ->
    run_steps (List.map (fun c : nat * nat => compare_at (fst c) (snd c)) net) p = sorted) ->
  16<=length net.
Proof.
  intro H. apply (least 8); [apply (proj1 (proj2 floors))|].
  exact (a_sorting_network_has_the_halvings 8 net sorted H).
Qed.
