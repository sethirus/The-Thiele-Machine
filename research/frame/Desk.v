(** Chapter 18. The three descriptions of the price, the collision
    itself, the two limits of a quote, and the seven formal leaves. *)
From Coq Require Import List Bool Arith Lia.
From Kernel Require Import PermanentCertification PermanentRecordPricing NecFThreeState.
Import ListNotations.

Section Prices.
Context {S I : Type} (step : S -> I -> S) (lamp : S -> bool) (price : S -> I -> nat).
Local Notation bill := (nec_f_total S I step price).
Local Notation count := (nec_f_raises S I step lamp).
Local Notation rise := (nec_f_raise S I step lamp).

Definition exact_runs := forall s w, count s w <= bill s w <= count s w.
Definition bounds :=
  (forall s i, lamp s = false -> lamp (step s i) = true -> price s i >= 1) /\
  (forall s w, bill s w <= count s w).
Definition exact_steps := forall s i, price s i = rise s i.

Theorem schedule : (exact_runs <-> exact_steps) /\ (bounds <-> exact_steps).
Proof.
  assert (sum : exact_steps -> exact_runs).
  { intros h s w. revert s. induction w as [|i w IH]; intro s; cbn; [lia|].
    rewrite h. specialize (IH (step s i)). lia. }
  split; split.
  - intros h s i. specialize (h s [i]). cbn in h. lia.
  - exact sum.
  - intros [lo hi]. exact (nec_f_record_ceiling_unique S I step lamp price lo hi).
  - intros h. split.
    + intros s i L R. rewrite h. unfold nec_f_raise. rewrite L, R. constructor.
    + intros s w. exact (proj2 (sum h s w)).
Qed.
End Prices.

Section Yes.
Context {S : Type} (eqS : forall x y : S, {x = y} + {x <> y})
  (all : list S) (finite : finite_states all) (f : S -> S) (lamp : S -> bool)
  (s : S) (stays : forall x, lamp x = true -> lamp (f x) = true)
  (off : lamp s = false) (on : lamp (f s) = true).
Definition side x := lamp x = true \/ x = s.
Definition hit xy := side (fst xy) /\ side (snd xy) /\
  fst xy <> snd xy /\ f (fst xy) = f (snd xy).

Local Lemma and_dec {P Q : Prop} : {P}+{~P} -> {Q}+{~Q} -> {P /\ Q}+{~(P /\ Q)}.
Proof. intros [] []; tauto. Qed.
Local Lemma or_dec {P Q : Prop} : {P}+{~P} -> {Q}+{~Q} -> {P \/ Q}+{~(P \/ Q)}.
Proof. intros [] []; tauto. Qed.
Lemma hit_dec xy : {hit xy} + {~ hit xy}.
Proof.
  unfold hit, side. apply and_dec; [apply or_dec; [decide equality | apply eqS]|].
  apply and_dec; [apply or_dec; [decide equality | apply eqS]|].
  apply and_dec; [destruct (eqS (fst xy) (snd xy)); tauto|apply eqS].
Qed.

Theorem collision : exists x y, side x /\ side y /\ x <> y /\ f x = f y /\ lamp (f x) = true.
Proof.
  destruct (permanent_flip_merges_on_yes_side S unit (fun a _ => f a) lamp
    all s tt finite stays off on) as [yes clash].
  destruct (Exists_dec hit (list_prod all all) hit_dec) as [H|H].
  - apply Exists_exists in H as [[x y] [_ [A [B [D E]]]]].
    exists x,y. exact (conj A (conj B (conj D (conj E (yes x A))))).
  - exfalso. apply clash. intros x y A B E. destruct (eqS x y) as [same|diff]; auto.
    exfalso. apply H. apply Exists_exists. exists (x,y). split.
    + apply in_prod; apply finite.
    + exact (conj A (conj B (conj diff E))).
Qed.
End Yes.

Section Quotes.
Context {R N Q T : Type} (quote : R -> N -> Q).
Theorem same r r' n (reader : Q -> T) : r = r' ->
  reader (quote r n) = reader (quote r' n).
Proof. now intros ->. Qed.
Theorem missed {S : Type} (flag : R -> S -> bool) r a b n
    (different : flag r a <> flag r b) :
    ~ exists read, forall s, read (quote r n) = flag r s.
Proof. intros [read ok]. apply different. now rewrite <- (ok a), <- (ok b). Qed.
End Quotes.

(* A policy that allows every signature admits a forgery even when
   the genuine signature also passes. *)
Definition verify {P M S : Type} (policy : S -> bool) (_ : P) (_ : M) := policy.
Definition accepts {P M S : Type} := @verify P M S (fun _ => true).
Theorem no_origin_from_acceptance :
  exists (real fake : bool), real <> fake /\ accepts tt tt real = true /\
    accepts tt tt fake = true.
Proof. exists true, false. repeat split; discriminate. Qed.
Theorem vacuous {P K M S : Type} (sign : K -> M -> S) (pk : P) sk m (sig : S) :
  accepts pk m (sign sk m) = true /\ accepts pk m sig = true.
Proof. split; reflexivity. Qed.

Inductive tree := invalid | leaf (i : nat) | join (l r : tree).
Definition largest n := 2 ^ Nat.log2 (n-1).
Fixpoint root fuel (items : list nat) : tree :=
  match fuel,items with
  | S _, [x] => leaf x
  | S k, _::_::_ =>
    let cut := largest (length items) in
    join (root k (firstn cut items)) (root k (skipn cut items))
  | _,_ => invalid
  end.
Definition path := fold_left (fun x p => if fst (p : bool * tree)
  then join (snd p) x else join x (snd p)).
Definition a := join (leaf 0) (leaf 1).
Definition b := join (leaf 2) (leaf 3).
Definition c := join (leaf 4) (leaf 5).
Definition L := join a b.
Definition R := join c (leaf 6).
Definition seven := root 7 (seq 0 7).
Theorem brackets :
  map largest [2;3;4;7] = [1;2;2;4] /\
  root 4 (seq 0 4) = L /\ seven = join L R /\
  path [(true,leaf 2);(true,a);(false,R)] (leaf 3) = seven /\
  path [(false,leaf 1);(false,b);(false,R)] (leaf 0) = seven /\
  path [(false,leaf 5);(false,leaf 6);(true,L)] (leaf 4) = seven /\
  path [(true,c);(true,L)] (leaf 6) = seven /\ join (leaf 3) (leaf 2) <> b.
Proof. repeat split; discriminate. Qed.
