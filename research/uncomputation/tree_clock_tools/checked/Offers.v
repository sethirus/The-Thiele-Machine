(* A drawer sufficient to cover every offer within a time limit.
   The drawer may err in the customer's favour. This is a necessary
   test for a short trip, never a witness that the trip is possible. *)
From Coq Require Import Arith Lia List.
Require Import Weave.
Import ListNotations.
Set Implicit Arguments.

Definition lighter (x y : list nat) :=
 forall i u, 0<i -> peak x i u -> exists v, peak y i v /\ u<=v.

Lemma self x : lighter x x.
Proof. unfold lighter; intros; eauto. Qed.

Lemma chain x y z : lighter x y -> lighter y z -> lighter x z.
Proof.
 intros A B i u I H.
 destruct (A _ _ I H) as [v [V L]].
 destruct (B _ _ I V) as [w [W M]].
 exists w;split;auto;lia.
Qed.

Lemma extend x y a : lighter x y -> lighter (x++[a]) (y++[a]).
Proof.
 intros H i u I P. apply last_peak in P as [L [->|U]].
 - exists a. split;[apply last_peak; auto|lia].
 - destruct (H _ _ I U) as [v [V B]]. exists v.
   split;[apply last_peak; auto|exact B].
Qed.

Lemma empty_better x : lighter [0] x.
Proof.
 intros i u I P. change (peak ([]++[0]) i u) in P.
 apply last_peak in P;lia.
Qed.

Section Cover.
Variable card : Type.
Variable start : card.
Variable edge : card -> card -> Prop.
Variable load : card -> nat.
Variable finish : card -> Prop.
Variable limit : nat.

Inductive trip : card -> nat -> list nat -> Prop :=
| initial : trip start 0 [0]
| step c d t x : trip c t x -> edge c d -> trip d (S t) (x++[load d]).

Variable drawer : card -> nat -> list nat -> Prop.
Variable offer : nat -> list nat -> Prop.
Hypothesis begin : drawer start 0 [0].
Hypothesis next : forall c d t x, drawer c t x -> t<limit -> edge c d ->
 exists u y, drawer d u y /\ u<=S t /\ lighter y (x++[load d]).
Hypothesis take : forall c t x, drawer c t x -> t<=limit -> finish c ->
 exists u y, offer u y /\ u<=t /\ lighter y x.

Theorem covers c t x : trip c t x -> t<=limit ->
 exists u y, drawer c u y /\ u<=t /\ lighter y x.
Proof.
 induction 1 as [|c d t x T IH E];intro B.
 - exists 0,[0]. repeat split;auto using self.
 - destruct (IH ltac:(lia)) as (v&z&D&L&H).
   destruct (next D ltac:(lia) E) as (u&y&Y&U&M).
   exists u,y. split;[exact Y|]. split;[lia|].
   eapply chain;[exact M|now apply extend].
Qed.

Theorem offers c t x : trip c t x -> t<=limit -> finish c ->
 exists u y, offer u y /\ u<=t /\ lighter y x.
Proof.
 intros T B F. destruct (covers T B) as (v&z&D&L&H).
 destruct (take D ltac:(lia) F) as (u&y&Y&U&M).
 exists u,y. split;[exact Y|]. split;[lia|].
 eapply chain;eassumption.
Qed.
End Cover.

Print Assumptions extend.
Print Assumptions empty_better.
Print Assumptions covers.
Print Assumptions offers.

(* The numerical test used on a pair of slips. The caller checks the
   overall peak separately. Only positive floors occupy entries. *)
Definition entry x i := match seen x i with Some p => p | None => 0 end.

Lemma entry_bound x i u : peak x i u -> u<=entry x i.
Proof.
 intro P. unfold entry. pose proof (largest x i) as L.
 destruct (seen x i) as [v|].
 - exact (proj2 L u P).
 - contradiction (L _ P).
Qed.

Theorem lines x y : lighter x y <-> forall i, 0<i -> entry x i <= entry y i.
Proof.
 split.
 - intros L i I. unfold entry at 1. pose proof (largest x i) as P.
   destruct (seen x i) as [u|];[|lia].
   destruct (L i u I (proj1 P)) as [v [V U]].
   eapply Nat.le_trans;[exact U|now apply entry_bound].
 - intros B i u I P. pose proof (entry_bound P) as L.
   specialize (B i I). unfold entry in B.
   pose proof (largest y i) as Q. destruct (seen y i) as [v|].
   + exists v. split;[exact (proj1 Q)|unfold entry in L;lia].
   + destruct P as (p&z&E&A&M). specialize (M u A).
     unfold entry in L;lia.
Qed.

Theorem finish_count x y a b :
 lighter (x++[a]) (y++[b]) -> a<=b.
Proof.
 intro L. destruct a as [|a];[lia|].
 assert (P:peak (x++[S a]) (S a) (S a)) by (apply last_peak;auto).
 destruct (L (S a) (S a) (Nat.lt_0_succ a) P) as [u [H U]]. apply last_peak in H. lia.
Qed.
Print Assumptions lines.
Print Assumptions finish_count.
