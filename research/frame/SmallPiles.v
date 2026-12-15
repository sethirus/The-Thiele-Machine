(* SCOPE NOTE: standalone proof scope. This is sharpness for a finite map
   with uniform inputs. It uses only the output multiplicities. A machine
   price or a physical entropy-to-heat conversion is a separate premise. *)
(* Sharpness of the second floor in spec:raise-bits.
   Keep every old YES in place. Land the newcomers on distinct YES
   states. In that order the output piles are k pairs then m-k singles. *)
From Coq Require Import List Arith Lia Reals Lra.
Require Import ch20_uniform_piles.
Import ListNotations.
Open Scope R_scope.

Definition land (m x : nat) := if x <? m then x else (x-m)%nat.

Theorem pile_preimage m k y : (k <= m)%nat -> (y < m)%nat ->
  forall x, ((x < m+k)%nat /\ land m x = y) <->
            (x = y \/ ((y < k)%nat /\ x = (m+y)%nat)).
Proof.
  intros K Y x. unfold land. destruct (x <? m) eqn:E.
  - apply Nat.ltb_lt in E. lia.
  - apply Nat.ltb_ge in E. lia.
Qed.

Definition piles k j := repeat 2%nat k ++ repeat 1%nat j.

Lemma loss k j t : 0 < t ->
  INR (2*k+j) * ln t - t * ln 2 * after_entropy t (piles k j)
     = 2 * INR k * ln 2.
Proof.
  intro T. unfold piles. induction k as [|k IH].
  - simpl repeat. simpl app. induction j as [|j IH].
    + cbn. ring.
    + replace (2*0+S j)%nat with (S (2*0+j)) by lia.
      rewrite S_INR. cbn [repeat after_entropy].
      pose proof (one_pile t 1 T) as H. change (INR 1) with 1 in H.
      change (INR 1) with 1. rewrite ln_1 in H. lra.
  - replace (2*S k+j)%nat with (2+(2*k+j))%nat by lia.
    rewrite plus_INR, (S_INR k). cbn [repeat app after_entropy].
    pose proof (one_pile t 2 T) as H.
    replace (INR 2) with 2 in * by (simpl; ring). lra.
Qed.

Theorem equal_second m k : (0 < m)%nat -> (k <= m)%nat ->
  ln (INR (m+k)) / ln 2 - after_entropy (INR (m+k)) (piles k (m-k)) =
  2 * INR k / INR (m+k).
Proof.
  intros M K. assert (T : 0 < INR (m+k)) by (apply lt_0_INR; lia).
  pose proof ln_two_pos as L. pose proof (loss k (m-k) _ T) as H.
  replace (2*k+(m-k))%nat with (m+k)%nat in H by lia.
  apply (Rmult_eq_reg_r (INR (m+k)*ln 2)); [|nra].
  transitivity (2 * INR k * ln 2); [rewrite <- H|]; field; lra.
Qed.
