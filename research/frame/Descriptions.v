From Coq Require Import Arith Lia List Bool.
Import ListNotations.

Fixpoint words (n:nat) : list (list bool) :=
  match n with
  | 0 => [[]]
  | S k => map (cons false) (words k) ++ map (cons true) (words k)
  end.
Fixpoint short (n:nat) : list (list bool) :=
  match n with 0 => [] | S k => words k ++ short k end.

Lemma all_words n w : In w (words n) <-> length w=n.
Proof.
  revert w. induction n as [|n ih]; intros [|b w]; simpl; try (intuition congruence).
  - rewrite in_app_iff, !in_map_iff.
    split;[intros [[v [E _]]|[v [E _]]]; discriminate|discriminate].
  - rewrite in_app_iff, !in_map_iff. split.
    + intros [[v [E H]]|[v [E H]]];inversion E;subst;apply ih in H;lia.
    + intro H. destruct b;[right|left]; exists w; split; try reflexivity; apply ih;lia.
Qed.
Lemma short_words n w : In w (short n) <-> length w<n.
Proof.
  induction n; simpl;[lia|]. rewrite in_app_iff,all_words,IHn;lia.
Qed.
Lemma size n : length (words n) = 2^n /\ length (short n) + 1 = 2^n.
Proof.
  induction n as [|n [a b]];simpl;[auto|].
  rewrite !app_length,!map_length. lia.
Qed.
(* Map even invalid descriptions to a dummy row. A subset of the image
   with no duplicate rows cannot be larger than the description list. *)
Theorem few (X:Type) (decode:list bool -> X) n k rows :
  NoDup rows ->
  (forall x, In x rows -> exists w, length w < n-k /\ decode w=x) ->
  length rows < 2^(n-k) /\ length rows * 2^k < 2^n.
Proof.
  intros unique covered.
  assert (bound:length rows <= length (map decode (short (n-k)))).
  { apply NoDup_incl_length;[assumption|].
    intros x e. destruct (covered x e) as [w [h <-]]. apply in_map,short_words;exact h. }
  rewrite map_length in bound. destruct (size (n-k)) as [_ c].
  split;[lia|]. destruct (le_dec k n).
  - replace (2^n) with (2^(n-k)*2^k) by (rewrite <- Nat.pow_add_r;f_equal;lia).
    apply Nat.mul_lt_mono_pos_r;[pose proof (Nat.pow_nonzero 2 k ltac:(lia));lia|lia].
  - replace (n-k) with 0 in c by lia. simpl in c.
    assert (e:n-k=0) by lia. rewrite e in bound. simpl in bound.
    assert (z:length rows=0) by lia. rewrite z. simpl. pose proof (Nat.pow_nonzero 2 n ltac:(lia));lia.
Qed.

Definition cost (bits block changes:nat) := 1+5+block+5+bits*changes.
Definition code bits (changes:list nat) :=
  map (fun i => xorb (nth (i mod (length bits)) bits false)
    (existsb (Nat.eqb i) changes)) (seq 0 32).
Theorem patterns :
  let row := code [false;true] [] in
  code [false;true] [5;11;17;23;29] = code [false;true;false;true;false;false] [] /\
  code row [] = row /\
  cost 5 2 0 = 13 /\ cost 5 2 2 = 23 /\ cost 5 2 4 = 33 /\
  cost 5 2 5 = 38 /\ cost 5 6 0 = 17 /\ cost 5 32 0 = 43 /\
  cost 7 2 3 = 34 /\ cost 5 2 3 = 28 /\ 28 < 1+32 < 34.
Proof. vm_compute; repeat split; lia. Qed.

From Kernel Require Import UniversalCertificationCost.
(* A short program is a description of its finish at a fixed start. *)
Theorem short_finishes (C : CertificationSystem) x
    (parse : list bool -> list (cs_instr C)) n k rows :
  NoDup rows ->
  (forall y, In y rows -> exists w, length w < n-k /\ cs_run C (parse w) x = y) ->
  length rows * 2^k < 2^n.
Proof.
  intros D H. exact (proj2 (few _ (fun w => cs_run C (parse w) x) n k rows D H)).
Qed.
