(* Link the sharp prefix-width theorem to actual unit-step load lists.
   No claim is made that every list is a legal play on a particular tree. *)
From Coq Require Import List Arith Lia.
Require Import Weave Hills Match Finish Crossing Ranks.
Import ListNotations.

Inductive path (s:nat) : list nat -> nat -> Prop :=
| empty : path s [0] 0
| step x a b : path s x a -> (a=S b \/ b=S a) -> b<=s ->
    path s (x++[b]) b.

Definition represents n x p :=
  length p=n /\ forall i t, i<n -> (high x (S i) t <-> t<=nth i p 0).
Definition actual s n p := exists x, path s x n /\ represents n x p.

Lemma within s x n : path s x n -> ceiling s x /\ forall k, k<=n -> high x k n.
Proof.
 induction 1 as [|x a b P [C R] E B].
 - split; [intros t [<-|[]];lia|]. intros k K. apply Hills.start;intros t [<-|[]];lia.
 - split.
   + intros u U. apply in_app_or in U as [U|[<-|[]]];auto.
   + intros k K. apply join_high. left. apply Hills.start;intros t [<-|[]];lia.
Qed.

Lemma properties s n p : actual s n p -> ordinary s n p.
Proof.
 intros (x&P&L&R). destruct (within _ _ _ P) as [B H].
 split;auto. split.
 - intros i j I J. apply R;[lia|].
   eapply loosen;[apply (R j (nth j p 0) J);lia|lia|lia].
 - intros i I. split;[apply R;[exact I|apply H;lia]|].
   destruct (proj2 (R i _ I) (le_n _)) as (u&U&K).
   specialize (B u (member U));lia.
Qed.

Lemma up s a : a<=s -> exists x, path s x a.
Proof.
 induction a;intro A; [exists [0];constructor|].
 destruct (IHa ltac:(lia)) as [x P]. exists (x++[S a]). eapply step;eauto.
Qed.

Lemma down s a n : n<=a -> a<=s ->
  exists x, path s x n /\ ceiling a x /\ high x n a.
Proof.
 intros A Supply. remember (a-n) as d eqn:E. revert n A E.
 induction d as [|d IH];intros n A E.
 - replace n with a by lia. destruct (up a a (le_n _)) as [x P].
   destruct (within _ _ _ P) as [C R]. exists x;repeat split;auto.
   clear -P Supply. induction P; [constructor|]. eapply step;[exact IHP|auto|lia].
 - destruct (IH (S n) ltac:(lia) ltac:(lia)) as (x&P&C&H).
   exists (x++[n]). split; [eapply step;[exact P|auto|lia]|]. split.
   + intros t T. apply in_app_or in T as [T|[<-|[]]];auto.
   + apply join_high. right;split;[eapply loosen;[exact H|lia|lia]|].
     intros t [<-|[]];lia.
Qed.

Lemma attainable s n a : n<=a<=s -> actual s n (repeat a n).
Proof.
 intros [L U]. destruct (down _ _ _ L U) as (x&P&C&H). exists x;split;auto.
 split;[apply repeat_length|]. intros i t I. rewrite at_flat by lia. split.
 - intros (v&V&E). specialize (C v (member V));lia.
 - intro T; eapply loosen;[exact H|lia|lia].
Qed.

Definition faithful s k n m := forall p q,
 actual s n p -> actual s m q ->
 (fit s p q <-> accepts k (excess s k p) (excess s k q)).
Lemma reverse_roles s k n m : faithful s k n m -> faithful s k m n.
Proof.
 intros E p q P Q. specialize (E q p Q P). split.
 - intros F i j I J. specialize (proj1 E (flip _ _ _ F) j i J I). lia.
 - intros G. apply flip, E. intros i j I J. specialize (G j i J I);lia.
Qed.

Lemma necessary s k n m :
  0<m -> n+m<=s -> faithful s k n m -> n<=k.
Proof.
 intros M N E. destruct (le_dec n k) as [A|A];[exact A|].
 specialize (E _ _ (attainable s n s ltac:(lia)) (attainable s m (s-k) ltac:(lia))).
 assert (H: accepts k (excess s k (repeat s n)) (excess s k (repeat (s-k) m))).
 { intros i j I J. right. unfold excess. destruct (lt_dec j m) as [L|L].
   - rewrite at_flat by lia;lia.
   - rewrite nth_overflow by (rewrite repeat_length;lia);lia. }
 apply E in H. specialize (H k 0 ltac:(rewrite repeat_length;lia) ltac:(rewrite repeat_length;lia)).
 rewrite !at_flat in H by lia. lia.
Qed.

Theorem path_width s k n m :
  0<n -> 0<m -> n+m<=s -> k<=s ->
  (faithful s k n m <-> n<=k /\ m<=k).
Proof.
 intros N M S K. split.
 - intro E;split;[eapply necessary;[exact M|exact S|exact E]|].
   apply (necessary s k m n);[exact N|lia|now apply reverse_roles].
 - intros [A B] p q P Q. apply properties in P as [P _]. apply properties in Q as [Q _].
   apply compress;unfold discounted;intros;lia.
Qed.
Print Assumptions path_width.

Definition slip x n :=
 map (fun k=>match seen x (S k) with Some h=>h|None=>0 end) (seq 0 n).

Lemma records s x n : path s x n -> represents n x (slip x n).
Proof.
 intro P. unfold slip. split;[now rewrite map_length,seq_length|].
 intros i t I. rewrite (@nth_indep nat _ i 0
 (match seen x (S 0) with Some h=>h|None=>0 end))
 by (rewrite map_length,seq_length;lia).
 rewrite (@map_nth nat nat (fun k => match seen x (S k) with Some h=>h|None=>0 end) (seq 0 n) 0 i),seq_nth by lia. simpl (0+i).
 pose proof (largest x (S i)) as A.
 destruct (seen x (S i)) as [h|].
 - destruct A as [B C]. split.
   + intros (v&V&D). specialize (C v V);lia.
   + intro T. exists h;auto.
 - destruct (proj2 (within _ _ _ P) (S i) ltac:(lia)) as (v&V&D).
   exfalso;exact (A _ V).
Qed.
Print Assumptions records.

Lemma ends s x n : path s x n ->
 (exists xs, x=0::xs) /\ forall i u, peak x i u -> i<=n.
Proof.
 induction 1 as [|x a b P [[xs E] H] _ _].
 - split;[now exists []|]. intros i u A.
   destruct (lower_peak A) as [N|[_ L]];[destruct (member N)|apply L;now left].
 - split;[subst x;now exists (xs++[b])|]. intros i u A;apply last_peak in A;tauto.
Qed.

Theorem read_off s x y n m p q :
 path s x n -> path s y m -> represents n x p -> represents m y q ->
 (weave s x y <-> fit s p q).
Proof.
 intros X Y [P R] [Q T].
 destruct (ends _ _ _ X) as [[xs E] A]. destruct (ends _ _ _ Y) as [[ys F] B].
 subst x y. destruct (within _ _ _ X) as [L _]. destruct (within _ _ _ Y) as [U _].
 rewrite two_lists. split.
 - intros (_&_&H) i j I J.
   destruct (proj2 (R i _ ltac:(lia)) (le_n _)) as (v&V&D).
   destruct (proj2 (T j _ ltac:(lia)) (le_n _)) as (w&W&G).
   specialize (H _ _ _ _ V W);lia.
 - intro H. split;[intros u M;apply L;now right|].
   split;[intros u M;apply U;now right|].
   intros i u j v M N.
   pose proof (L u (member M));pose proof (U v (member N)).
   specialize (A _ _ M); specialize (B _ _ N).
   destruct i as [|i];[lia|]. destruct j as [|j];[lia|].
   assert (C: u<=nth i p 0) by (apply R;[lia|exists u;auto]).
   assert (D: v<=nth j q 0) by (apply T;[lia|exists v;auto]).
   specialize (H i j ltac:(lia) ltac:(lia));lia.
Qed.
Print Assumptions read_off.

Theorem exact_test s k n m :
 0<n -> 0<m -> n+m<=s -> k<=s ->
 ((forall x y, path s x n -> path s y m ->
    (weave s x y <-> accepts k (excess s k (slip x n)) (excess s k (slip y m))))
  <-> n<=k /\ m<=k).
Proof.
 intros N M A B. rewrite <- (path_width s k n m N M A B). split.
 - intros H p q (x&X&P) (y&Y&Q).
   assert (same:forall n x p q, represents n x p -> represents n x q -> p=q).
   { intros n' z a b [U V] [W T]. apply nth_ext with (d:=0) (d':=0);[lia|].
     intros j J. specialize (V j);specialize (T j).
     apply Nat.le_antisymm;[apply T;[lia|apply V;lia]|apply V;[lia|apply T;lia]]. }
   rewrite (same _ _ _ _ P (records _ _ _ X)),(same _ _ _ _ Q (records _ _ _ Y)).
   rewrite <- (read_off _ _ _ _ _ _ _ X Y (records _ _ _ X) (records _ _ _ Y));auto.
 - intros H x y X Y. rewrite (read_off _ _ _ _ _ _ _ X Y (records _ _ _ X) (records _ _ _ Y)).
   apply H;[exists x|exists y];split;auto;eapply records;eauto.
Qed.
Print Assumptions exact_test.
