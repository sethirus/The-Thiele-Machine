(* Measure the first k highs above s-k. The test is exact on tickets
   already discounted past k, even when one side has fewer than k entries. *)
From Coq Require Import List Arith Lia.
Require Import Crossing.
Import ListNotations.

Definition discounted (k:nat) (p:peaks) :=
  forall i, k<=i -> i<length p -> nth i p 0<=length p.

Definition excess s k (p:peaks) i := nth i p 0 - (s-k).
Definition accepts k (u v:nat->nat) :=
  forall i j, i<k -> j<k -> u i + S j<=k \/ S i + v j<=k.

Theorem compress s k p q :
  k<=s -> length p + length q<=s ->
  discounted k p -> discounted k q ->
  (fit s p q <-> accepts k (excess s k p) (excess s k q)).
Proof.
  unfold fit,accepts,excess,discounted. intros K N P Q. split.
  - intros F i j I J. destruct (lt_dec i (length p)) as [A|A].
    + destruct (lt_dec j (length q)) as [B|B].
      * specialize (F i j A B);lia.
      * rewrite (nth_overflow q 0) by lia;lia.
    + rewrite (nth_overflow p 0) by lia;lia.
  - intros F i j I J. destruct (lt_dec i k) as [A|A].
    + destruct (lt_dec j k) as [B|B].
      * specialize (F i j A B);lia.
      * specialize (Q j ltac:(lia) J);lia.
    + specialize (P i ltac:(lia) I);lia.
Qed.
Print Assumptions compress.

(* A nonincreasing word has an exact largest fitting partner. At its
   j-th position count the left entries that are too large to sit there. *)
Definition decreasing (k:nat) (u:nat->nat) :=
  forall i j, i<=j -> j<k -> u j<=u i.
Definition small (k:nat) (u:nat->nat) := forall i, i<k -> u i<=k.
Fixpoint too_many (u:nat->nat) k j n :=
  match n with
  | 0 => 0
  | S i => if u i + S j <=? k then too_many u k j i else S i
  end.
Definition partner k u j := k-too_many u k j k.

Lemma prefix k u j n :
  decreasing k u -> n<=k ->
  too_many u k j n<=n /\
  (forall i, i<n -> (i<too_many u k j n <-> k < u i + S j)).
Proof.
  intros D. induction n as [|n IH]; [simpl;split;[lia|intros;lia]|].
  intro N. destruct (IH ltac:(lia)) as [A B]. simpl.
  destruct (u n + S j <=? k) eqn:E.
  - apply Nat.leb_le in E. split;[lia|]. intros i I.
    destruct (lt_dec i n) as [R|R]; [apply B;exact R|].
    replace i with n by lia;lia.
  - apply Nat.leb_gt in E. split;[lia|]. intros i I.
    specialize (D i n ltac:(lia) ltac:(lia));lia.
Qed.

Theorem maximum_partner k u v :
  decreasing k u -> small k v ->
  (accepts k u v <-> forall j, j<k -> v j<=partner k u j).
Proof.
  unfold partner,accepts,small. intros D B. split.
  - intros F j J. specialize (B j J).
    destruct (prefix k u j k D (le_n _)) as [L P].
    destruct (too_many u k j k) as [|i]; [lia|].
    specialize (P i ltac:(lia)); specialize (F i j ltac:(lia) J);lia.
  - intros F i j I J. specialize (F j J).
    destruct (prefix k u j k D (le_n _)) as [L P]. specialize (P i I);lia.
Qed.
Print Assumptions maximum_partner.

Theorem partner_decreasing k u :
  decreasing k u -> decreasing k (partner k u) /\ small k (partner k u).
Proof.
  unfold partner,small. intros D. split;[|intros;lia].
  intros i j I J.
  destruct (prefix k u i k D (le_n _)) as [A P].
  destruct (prefix k u j k D (le_n _)) as [B Q].
  destruct (lt_dec (too_many u k j k) k) as [L|L];[|lia].
  specialize (P _ L);specialize (Q _ L);lia.
Qed.
Print Assumptions partner_decreasing.

(* Transpose the forbidden squares twice and recover the first word. *)
Lemma border k u i j :
  decreasing k u -> i<k ->
  (k<u i + S j <-> partner k u j + S i<=k).
Proof.
 intros D I. destruct (prefix k u j k D (le_n _)) as [A P].
 specialize (P i I). unfold partner;lia.
Qed.

Theorem partner_twice k u :
 decreasing k u -> small k u ->
 forall i, i<k -> partner k (partner k u) i=u i.
Proof.
 intros D B i I.
 destruct (partner_decreasing k u D) as [E _].
 pose proof (proj2 (partner_decreasing k _ E) i I) as L. specialize (B i I).
 assert (T:forall j, j<k ->
   (u i + S j<=k <-> partner k (partner k u) i + S j<=k)).
 { intros j J. pose proof (border k u i j D I).
   pose proof (border k _ j i E J). lia. }
 destruct (Nat.lt_trichotomy (partner k (partner k u) i) (u i)) as [A|[A|A]];auto.
 - specialize (T (k-u i) ltac:(lia));lia.
 - specialize (T (k-partner k (partner k u) i) ltac:(lia));lia.
Qed.
Print Assumptions partner_twice.

Theorem compare_prices s k p q :
  k<=s -> length p+length q<=s -> discounted k p -> discounted k q ->
  decreasing k (excess s k p) -> room s q ->
  (fit s p q <-> forall j, j<k -> excess s k q j<=partner k (excess s k p) j).
Proof.
 intros K N P Q D R. rewrite (compress s k p q K N P Q).
 apply maximum_partner;auto. intros i I. unfold excess. specialize (R i);lia.
Qed.
Print Assumptions compare_prices.

(* Before discounting, how many entries must a prefix test keep? *)
Definition ordinary s n (p:peaks) :=
 length p=n /\ decreasing n (fun i=>nth i p 0) /\
 forall i, i<n -> n<=nth i p 0<=s.
Lemma at_flat (a n i:nat) : i<n -> nth i (repeat a n) 0 = a.
Proof. revert i;induction n;intros [|i] I;simpl;try lia;apply IHn;lia. Qed.
