(* Compare two price requests only at the same final load.
   A lower bound with larger permitted highs covers the tighter request
   if it also proves at least as much time. *)
From Coq Require Import List Arith Bool Lia.
Require Import Drawer VisitPairs VisitBranch.
Require Replay11 Replay12 Load11 Load12.
Import ListNotations.
Module MenuCut.

Definition covers (r q : ticket) :=
 if length (snd r) =? length (snd q) then Drawer.leq r q else false.
Definition accounts (requests basis:list ticket) :=
 forallb (fun r => existsb (covers r) basis) requests.

Lemma implication r q xs : covers r q=true -> obey xs (snd r) ->
 fst r<=fst q /\ length (snd r)=length (snd q) /\ obey xs (snd q).
Proof.
 unfold covers. destruct (length (snd r) =? length (snd q)) eqn:E;[|discriminate].
 apply Nat.eqb_eq in E. unfold Drawer.leq.
 rewrite !andb_true_iff, !Nat.leb_le, forallb_forall.
 intros [[A _] H] B. repeat split;auto.
 intros j J. rewrite <- E in J. specialize (H j ltac:(apply in_seq;lia)).
 apply Nat.leb_le in H. exact (Nat.le_trans _ _ _ (B j J) H).
Qed.

Theorem expand h s cap requests basis :
 accounts requests basis=true ->
 lower h s cap basis -> lower h s cap requests.
Proof.
 unfold accounts. rewrite forallb_forall.
 intros A L i z t xs trip root room clock k p I N O.
 specialize (A (k,p) I). apply existsb_exists in A as ([u v]&J&D).
 destruct (implication (k,p) (u,v) xs D O) as (K&E&U).
 cbn in K,E,U. eapply Nat.le_trans;[exact K|].
 exact (L i z t xs trip root room clock u v J ltac:(congruence) U).
Qed.

Definition eqticket : forall x y:ticket, {x=y}+{x<>y}.
Proof. unfold ticket. decide equality; [apply list_eq_dec|];apply Nat.eq_dec. Defined.
Definition beats (r q:ticket) :=
 if covers r q then if eqticket r q then false else true else false.
Definition core (requests:list ticket) :=
 filter (fun r => negb (existsb (beats r) requests)) requests.

(* A smaller sublist cannot cover the requests by this comparison alone.
   The restriction to requests in the original list is essential. *)
Theorem necessary a b : incl b a -> accounts a b=true -> incl (core a) b.
Proof.
 unfold accounts. rewrite forallb_forall. intros I H r R.
 apply filter_In in R as [A M]. apply negb_true_iff in M.
 specialize (H r A). apply existsb_exists in H as (q&Q&C).
 destruct (eqticket r q) as [->|N];auto.
 assert (E:existsb (beats r) a=true).
 { apply existsb_exists. exists q. split;[apply I,Q|].
   unfold beats. rewrite C. destruct (eqticket r q);[contradiction|reflexivity]. }
 congruence.
Qed.

Theorem fewest a b : NoDup (core a) -> incl b a -> accounts a b=true ->
 length (core a) <= length b.
Proof. intros N I C. apply NoDup_incl_length;[exact N|apply necessary;assumption]. Qed.

Definition verified a b n :=
 (if list_eq_dec eqticket b (core a) then true else false) &&
 (length b =? n) && (length (nodup eqticket b) =? n) && accounts a b.
Lemma facts a b n : verified a b n=true ->
 b=core a /\ length b=n /\ NoDup b /\ accounts a b=true.
Proof.
 unfold verified. rewrite !andb_true_iff, !Nat.eqb_eq.
 destruct (list_eq_dec eqticket b (core a));[|intros [[[E _] _] _];discriminate].
 intros [[[_ L] U] A]. repeat split;auto.
 apply NoDup_incl_NoDup with (l:=nodup eqticket b).
 - apply NoDup_nodup.
 - lia.
 - intros x H. apply nodup_In in H. assumption.
Qed.

Definition short11 := Eval vm_compute in core Replay11.prices.
Definition short12 := Eval vm_compute in core Replay12.prices.
Definition direct11 := Eval vm_compute in core Load11.menu.
Definition direct12 := Eval vm_compute in core Load12.menu.

Theorem short11_check : verified Replay11.prices short11 56 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem short12_check : verified Replay12.prices short12 66 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem consequence a b n : verified a b n=true ->
 length b=n /\
 (forall c, incl c a -> accounts a c=true -> n<=length c) /\
 forall h s cap, lower h s cap b -> lower h s cap a.
Proof.
 intros H. destruct (facts _ _ _ H) as (E&L&D&C).
 split;[exact L|]. split.
 - intros c I P. rewrite <- L,E. apply fewest; [rewrite <- E| |];assumption.
 - intros h s cap. exact (expand h s cap a b C).
Qed.

Theorem short11_all : lower 5 11 251 short11 -> lower 5 11 251 Replay11.prices.
Proof. exact (proj2 (proj2 (consequence _ _ _ short11_check)) 5 11 251). Qed.
Theorem short12_all : lower 5 12 227 short12 -> lower 5 12 227 Replay12.prices.
Proof. exact (proj2 (proj2 (consequence _ _ _ short12_check)) 5 12 227). Qed.

Example unequal_load : covers (177,[10;10;10]) (177,[10;10;10;9]) = false.
Proof. reflexivity. Qed.
Example lower_quote : covers (177,[10;10;10]) (175,[11;11;11]) = false.
Proof. reflexivity. Qed.

Example direct11_check : verified Load11.menu direct11 268 = true.
Proof. vm_compute. reflexivity. Qed.
Example direct12_check : verified Load12.menu direct12 603 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem direct11_all : lower 5 11 251 direct11 -> lower 5 11 251 Load11.menu.
Proof. exact (proj2 (proj2 (consequence _ _ _ direct11_check)) 5 11 251). Qed.
Theorem direct12_all : lower 5 12 227 direct12 -> lower 5 12 227 Load12.menu.
Proof. exact (proj2 (proj2 (consequence _ _ _ direct12_check)) 5 12 227). Qed.
End MenuCut.

Print Assumptions MenuCut.consequence.
Print Assumptions MenuCut.short11_all.
Print Assumptions MenuCut.short12_all.
Print Assumptions MenuCut.direct11_all.
Print Assumptions MenuCut.direct12_all.
