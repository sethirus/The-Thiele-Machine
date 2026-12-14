(* Check a finite drawer using just the clock and the positive highs.
   A ticket need not be attainable. Only exclusion uses this theorem. *)
From Coq Require Import Arith Bool Lia List.
Require Import Weave Offers.
Import ListNotations.
Set Implicit Arguments.

Definition ticket := (nat * list nat)%type.
Definition leq (p q : ticket) :=
 (fst p <=? fst q) && (length (snd p) <=? length (snd q)) &&
 forallb (fun i=>nth i (snd p) 0 <=? nth i (snd q) 0) (seq 0 (length (snd p))).
Definition fits (p : ticket) t x :=
 fst p <= t /\ forall i, nth i (snd p) 0 <= entry x (S i).
Lemma cheaper p q t x : leq p q=true -> fits q t x -> fits p t x.
Proof.
 unfold leq. rewrite !andb_true_iff, !Nat.leb_le, forallb_forall.
 intros [[A B] C] [D E]. split;[lia|]. intro i.
 destruct (lt_dec i (length (snd p))) as [H|H].
 - specialize (C i ltac:(apply in_seq;lia)).
   apply Nat.leb_le in C. specialize (E i). lia.
 - rewrite nth_overflow by lia. lia.
Qed.

Definition advance (p : ticket) a : ticket :=
 (S (fst p),map (fun i=>max (nth i (snd p) 0) a) (seq 0 a)).
Lemma raised p t x a : fits p t x -> fits (advance p a) (S t) (x++[a]).
Proof.
 intros [D E]. unfold advance. split;cbn [fst snd];[lia|].
 intro i. destruct (lt_dec i a) as [H|H].
 - rewrite (@nth_indep nat _ i 0 (max (nth 0 (snd p) 0) a)) by
     (rewrite map_length,seq_length;lia).
   erewrite (@map_nth nat nat (fun j=>max (nth j (snd p) 0) a) (seq 0 a) 0 i). rewrite seq_nth by auto. specialize (E i).
   unfold entry,seen. rewrite fold_left_app. cbn [fold_left]. unfold update at 1.
   rewrite (proj2 (Nat.ltb_ge a (S i)) ltac:(lia)).
   unfold entry,seen in E. destruct (fold_left (update (S i)) x None);simpl in *;lia.
 - rewrite nth_overflow by (rewrite map_length,seq_length;lia). lia.
Qed.

Section Verify.
Variable start bound limit stock : nat.
Variable load : nat -> nat.
Variable arrows : nat -> list nat.
Variable finished : nat -> bool.
Variable drawer : nat -> list ticket.
Variable quotes : list ticket.

Definition contains l p := existsb (fun q=>leq q p) l.
Definition inside c p := (c <? bound) && contains (drawer c) p.
Definition check_one c (p : ticket) :=
 (load c <=? stock) && (length (snd p) =? load c) &&
 (if finished c then contains quotes p else true) &&
 (if fst p <? limit then
   forallb (fun d=>inside d (advance p (load d))) (arrows c)
  else true).
Definition check :=
 inside start (0,[]) &&
 forallb (fun c=>forallb (check_one c) (drawer c)) (seq 0 bound).
Definition link c d := In d (arrows c).

Lemma use_row p l t x : contains l p=true -> fits p t x ->
 exists q, In q l /\ fits q t x.
Proof.
 unfold contains. rewrite existsb_exists. intros [q [I L]] F.
 exists q. split;[auto|eapply cheaper;eauto].
Qed.

Lemma locate c p t x : inside c p=true -> fits p t x ->
 c<bound /\ exists q, In q (drawer c) /\ fits q t x.
Proof.
 unfold inside. rewrite andb_true_iff,Nat.ltb_lt.
 intros [C L] F. split;[auto|eapply use_row;eauto].
Qed.

Lemma checked c p : check=true -> c<bound -> In p (drawer c) -> check_one c p=true.
Proof.
 unfold check. rewrite andb_true_iff,forallb_forall.
 intros [_ H] C I. specialize (H c ltac:(apply in_seq;lia)).
 rewrite forallb_forall in H. auto.
Qed.

Theorem cover c t x : check=true -> trip start link load c t x -> t<=limit ->
 c<bound /\ exists p, In p (drawer c) /\ fits p t x.
Proof.
 intros A W. induction W as [|c d t x W IH L];intro B.
 - unfold check in A. apply andb_true_iff in A as [A _].
   eapply locate;[exact A|]. split;[simpl;lia|]. intro i. destruct i;simpl;lia.
 - destruct (IH ltac:(lia)) as [C [p [I F]]].
   pose proof (checked (c:=c) p A C I) as H.
   unfold check_one in H. apply andb_true_iff in H as [_ H].
   rewrite (proj2 (Nat.ltb_lt (fst p) limit) ltac:(pose proof (proj1 F);lia)) in H.
   rewrite forallb_forall in H. eapply locate;[exact (H d L)|now apply raised].
Qed.

Theorem quote c t x : check=true -> trip start link load c t x -> t<=limit ->
 finished c=true -> load c<=stock /\
 exists q, In q quotes /\ length (snd q)<=load c /\ fits q t x.
Proof.
 intros A W B E. destruct (cover A W B) as [C [p [I F]]].
 pose proof (checked (c:=c) p A C I) as H.
 unfold check_one in H. rewrite E,!andb_true_iff,Nat.leb_le,Nat.eqb_eq in H.
 destruct H as [[[K N] H] _]. split;auto.
 unfold contains in H. rewrite existsb_exists in H. destruct H as [q [J H]].
 exists q. split;auto. split.
 - unfold leq in H. rewrite !andb_true_iff,!Nat.leb_le in H. lia.
 - eapply cheaper;eauto.
Qed.
End Verify.
Print Assumptions raised.
Print Assumptions cover.
Print Assumptions quote.

(* Two leaves (bits 0,1) and their parent (bit 2). A first visit
   needs three moves. To leave just the parent takes five. *)
Module ForkTest.
Definition load c := nth c [0;1;1;2;1;2;2;3] 4.
Definition arrows c := nth c [[1;2];[0;3];[0;3];[1;2;7];
 [5;6];[4;7];[4;7];[3;5;6]] [].
Definition rows c : list ticket :=
 nth c [[(0,[])];[(1,[1])];[(1,[1])];[(2,[2;2])];
        [(5,[3])];[(4,[3;3])];[(4,[3;3])];[(3,[3;3;3])]] [].
Definition test := check 0 8 5 3 load arrows (Nat.eqb 4).
Example clean : test rows [(5,[3])]=true. Proof. reflexivity. Qed.
Example omitted : test (fun i=>if i=?6 then [] else rows i) [(5,[3])]=false.
Proof. reflexivity. Qed.
Example low : test rows [(5,[2])]=true. Proof. reflexivity. Qed.
Example high : test rows [(5,[4])]=false. Proof. reflexivity. Qed.
Example late : test rows [(6,[3])]=false. Proof. reflexivity. Qed.
Example wrong_load : test (fun i=>if i=?3 then [(2,[2])] else rows i) [(5,[3])]=false.
Proof. reflexivity. Qed.
(* An unrealistically cheap ticket is allowed. This is why accepting
   a drawer never certifies an upper bound. *)
Example optimistic : test rows [(0,[])]=true. Proof. reflexivity. Qed.
Example none : check 0 8 4 3 load arrows (Nat.eqb 4)
 (fun i=>if i=?4 then [] else rows i) []=true. Proof. reflexivity. Qed.
Theorem needs_five t x : trip 0 (link arrows) load 4 t x -> 5<=t.
Proof.
 intro W. destruct (le_dec 5 t);auto.
 destruct (@quote _ _ _ _ _ _ _ _ _ 4 t x none W ltac:(lia) eq_refl)
   as [_ [q [H _]]]. inversion H.
Qed.
End ForkTest.
Print Assumptions ForkTest.needs_five.
