(* Read a clipped supply table as a Crossing sheet. Only the list length
   and its first k entries are used. Trailing entries may be arbitrary. *)
From Coq Require Import List Arith Lia PArith.
Require Import Fold Crossing Ranks Pairs.
Import ListNotations.

Definition written k (p:peaks) i := if i <? k then nth i p 0 else 0.
Definition honest k p :=
  forall i, i<length p -> i<k -> length p <= written k p i.
Definition read_peak k d p i :=
  if written k p i <=? d then length p else written k p i.
Definition restore k d p := map (read_peak k d p) (seq 0 (length p)).
Lemma count k d p : length (restore k d p) = length p.
Proof. unfold restore. now rewrite map_length, seq_length. Qed.

Lemma read_here k d p i : i<length p ->
 nth i (restore k d p) 0 = read_peak k d p i.
Proof.
 intro I. unfold restore.
 rewrite (@nth_indep nat _ i 0 (read_peak k d p 0)) by
   (rewrite map_length,seq_length;lia).
 rewrite map_nth,seq_nth;auto.
Qed.

Lemma tail_price k d p : discounted k (restore k d p).
Proof.
 unfold discounted. rewrite count. intros i K I. rewrite read_here by auto.
 unfold read_peak,written. rewrite (proj2 (Nat.ltb_ge _ _) K). simpl. lia.
Qed.

Theorem same_reading k d p c :
 honest k p -> d<=c ->
 forall i, i<k -> nth i (restore k d p) 0 - c = written k p i - c.
Proof.
 intros H D i I. destruct (lt_dec i (length p)) as [L|L].
 - rewrite read_here by auto. unfold read_peak. specialize (H i L I).
   destruct (_ <=? d) eqn:E;auto. apply Nat.leb_le in E;lia.
 - rewrite nth_overflow by (rewrite count;lia).
   unfold written. rewrite nth_overflow by lia. destruct (i <? k);lia.
Qed.

Theorem same_room k d p s :
 honest k p -> d<=s -> length p<=s ->
 (room s (restore k d p) <-> forall i, i<k -> written k p i <= s).
Proof.
 intros H D N. pose proof (same_reading k d p s H D) as E. split.
 - intros R i I. specialize (E i I). specialize (R i);lia.
 - intros W i. destruct (lt_dec i k) as [I|I].
   + specialize (E i I). specialize (W i I);lia.
   + destruct (lt_dec i (length (restore k d p))) as [L|L].
     * pose proof (tail_price k d p i ltac:(lia) L). rewrite count in *;lia.
     * rewrite nth_overflow by lia;lia.
Qed.

Definition read_ticket k d x := T (cost x) (restore k d (loads x)).
Definition covers k d x y :=
  cost y <= S (cost x) /\
  forall i, i<length (loads y) -> i<k ->
    written k (loads y) i <= max d (max (length (loads y)) (written k (loads x) i)).

Theorem carry_rounded k d x y :
 covers k d x y -> after (read_ticket k d x) (read_ticket k d y).
Proof.
 intros [C H]. split;[exact C|]. cbn. rewrite count. intro i.
 destruct (lt_dec i (length (loads y))) as [L|L].
 2: rewrite nth_overflow by (rewrite count;lia);lia.
 rewrite read_here by auto. unfold read_peak.
 destruct (written k (loads y) i <=? d) eqn:E;[lia|].
 apply Nat.leb_gt in E.
 assert (I:i<k).
 { destruct (i <? k) eqn:V;[now apply Nat.ltb_lt|].
   unfold written in E. rewrite V in E. lia. }
 specialize (H i L I). destruct (lt_dec i (length (loads x))) as [P|P].
 - rewrite read_here by auto. unfold read_peak.
   destruct (_ <=? d) eqn:F;[apply Nat.leb_le in F|];lia.
 - unfold written at 2 in H. rewrite nth_overflow in H by lia.
   destruct (i <? k);lia.
Qed.

Fixpoint expand k d (l:sheet) : sheet :=
 match l with
 | End => End
 | Node r a b => Node (option_map (map (read_ticket k d)) r)
                      (expand k d a) (expand k d b)
 end.
Lemma read_row k d l i :
 get (expand k d l) i = option_map (map (read_ticket k d)) (get l i).
Proof.
 revert i. induction l;intros [i|i|];simpl;auto.
Qed.
Lemma read_offers k d l i x :
 offers (expand k d l) i x <-> exists y, offers l i y /\ read_ticket k d y=x.
Proof.
 unfold offers. rewrite read_row. destruct (get l i) as [r|];simpl.
 - split.
   + intros (p&E&H). inversion E;subst. apply in_map_iff in H.
     destruct H as (y&A&B). exists y. split;[exists r|];auto.
   + intros (y&(p&E&H)&A). inversion E;subst.
     exists (map (read_ticket k d) p). split;auto using in_map.
 - split;[intros (p&E&_)|intros (y&(p&E&_)&_)];discriminate.
Qed.

Definition route k d l i j :=
 forall x, offers l i x -> exists y, offers l j y /\ covers k d x y.
Definition checked k d (g:graph) l :=
 offers l xH (T 0 []) /\
 forall i r, get g i=Some r ->
   (used r=0 -> i=xH) /\
   (forall x, offers l i x -> length (loads x)=used r) /\
   forall j, In j (edges r) -> route k d l i j /\ route k d l j i.

Lemma read_route k d l i j : route k d l i j -> follows (expand k d l) i j.
Proof.
 intros H x X. apply read_offers in X. destruct X as (p&P&<-).
 destruct (H _ P) as (q&Q&F). exists (read_ticket k d q). split.
 - apply read_offers. now exists q.
 - now apply carry_rounded.
Qed.

Theorem rounded_bound h s k g l (keep:pair->Prop) bound :
 let d:=s-1-k in let a:=expand k d l in
 k<s -> valid h s g -> checked k d g l ->
 (forall x, available g a s k x -> exists y,
   available g a s k y /\ keep y /\ same s k x y /\ price y<=price x) ->
 (forall x y, keep x -> keep y -> paired s x y -> bound<=S(price x+price y)) ->
 bounds (S h) s 0 (Some bound).
Proof.
 intros d a K V [B H] A P.
 assert (R:ready g a).
 { split.
   - apply read_offers. exists (T 0 []). auto.
   - intros i r G. destruct (H i r G) as (E&L&F).
     split;auto. split.
     + intros x X. apply read_offers in X. destruct X as (y&Y&<-).
       simpl. rewrite count. now apply L.
     + intros j J. destruct (F j J);split;now apply read_route. }
 apply (last_root h s g a 0 bound V R).
 apply (compressed_meet g a s k keep bound K R);auto.
 intros i t T'. apply read_offers in T'. destruct T' as (p&_&<-).
 apply tail_price.
Qed.
Print Assumptions same_reading.
Print Assumptions same_room.
Print Assumptions carry_rounded.
Print Assumptions rounded_bound.

(* A card with n pennies faces at most s-1-n on the other side.
   Test only levels that other side can actually name. *)
Definition depth s k (p:peaks) := min k (s-1-length p).
Definition rectangle s k r (p q:peaks) :=
 forall i j, i<min k (length p) -> j<min k (length q) ->
   excess r (depth s k p) p i + S j <= depth s k p \/
   S i + excess r (depth s k q) q j <= depth s k q.

Theorem local_test s k r p q :
 k<=r -> S (length p+length q)<=s -> length p+length q<=r ->
 discounted k p -> discounted k q ->
 (fit r p q <-> rectangle s k r p q).
Proof.
 unfold rectangle,depth,fit,excess,discounted.
 intros K C N P Q. split.
 - intros F i j I J. specialize (F i j ltac:(lia) ltac:(lia));lia.
 - intros F i j I J.
   destruct (lt_dec i k).
   + destruct (lt_dec j k).
     * specialize (F i j ltac:(lia) ltac:(lia));lia.
     * specialize (Q j ltac:(lia) J);lia.
   + specialize (P i ltac:(lia) I);lia.
Qed.

Definition bargain s k a b :=
 S (size a + size b)<=s /\
 rectangle s k s (way a) (way b) /\ rectangle s k (s-1) (back a) (back b).

Theorem checked_bargain g l s k a b :
 k<s -> available g l s k a -> available g l s k b ->
 (paired s a b <-> bargain s k a b).
Proof.
 intros K (_&_&_&_&_&_&_&L&_&_&P&Q) (_&_&_&_&_&_&_&M&_&_&U&V).
 unfold paired,bargain,size in *. split;intros (C&A&B);split;auto.
 - split; [eapply (local_test s k s) | eapply (local_test s k (s-1))];eauto;lia.
 - split; [eapply (local_test s k s) | eapply (local_test s k (s-1))];eauto;lia.
Qed.
Print Assumptions local_test.
Print Assumptions checked_bargain.
