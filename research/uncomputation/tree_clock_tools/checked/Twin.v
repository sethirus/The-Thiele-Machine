(* Equal lengths, endpoints and first k highs. One pair fits in s.
   The other needs the full worst-case extra space in Shortage.sharp. *)
From Coq Require Import List Arith Lia.
Require Import Weave Hills Match Finish Crossing Ranks Climb Shortage.
Import ListNotations.

Lemma warmup s d :
 0<s -> exists x, path s x 0 /\ length x=1+2*d.
Proof.
 intro A;induction d.
 - exists [0];split;[constructor|reflexivity].
 - destruct IHd as (x&P&L).
   exists ((x++[1])++[0]);split.
   + apply (step _ _ 1);[apply (step _ _ 0)| |];auto;lia.
   + rewrite !app_length;cbn;lia.
Qed.

Lemma rise s x a b :
 path s x a -> a<=b -> b<=s ->
 exists y, path s y b /\ length y+a=length x+b /\
   (forall i u, high x i u -> high y i u) /\
   (forall i u, high y i u -> i<=a \/ u<=b).
Proof.
 intros P A. induction A as [|b N IH];intro B.
 - exists x;repeat split;auto. intros i u (v&H&C).
   left;exact (proj2 (ends _ _ _ P) _ _ H).
 - destruct (IH ltac:(lia)) as (y&Y&L&R&F).
   exists (y++[S b]);split;[eapply step;[exact Y|auto|lia]|].
   split;[rewrite app_length;simpl;lia|].
   assert (K:lifts (S b) (S b) []).
   { split;[auto|split;intros r [<-|[]];lia]. }
   split;intros i u H.
   + rewrite (finish_high y i u K);split;auto.
     destruct H as (v&V&T). pose proof (proj2 (ends _ _ _ P) _ _ V);lia.
   + rewrite (finish_high y i u K) in H. specialize (F i u). intuition lia.
Qed.

Lemma fall s x a b :
 path s x a -> b<=a ->
 exists y, path s y b /\ length y+b=length x+a /\
   (forall i u, i<=b -> high x i u -> high y i u) /\
   (forall i u, high y i u -> u<=a \/ high x i u).
Proof.
 intros P A. remember (a-b) as d eqn:E. revert b A E.
 induction d as [|d IH];intros b A E.
 - replace b with a by lia. exists x;auto.
 - destruct (IH (S b) ltac:(lia) ltac:(lia)) as (y&Y&L&R&F).
   exists (y++[b]);split.
   + pose proof (proj2 (within _ _ _ P) a (le_n _)) as (v&V&D).
     pose proof (proj1 (within _ _ _ P) v (member V)).
     eapply step;[exact Y|auto|lia].
   + split;[rewrite app_length;simpl;lia|].
     assert (K:lifts b b []).
     { split;[auto|split;intros r [<-|[]];lia]. }
     split;intros i u;rewrite (finish_high y i u K).
     * intros;split;auto;right;apply R;auto;lia.
     * specialize (F i u);intuition lia.
Qed.

Lemma excursion s h n d :
 0<s -> n<=h -> h<=s ->
 exists x, path s x n /\ length x+n=1+2*d+2*h /\
   forall i, i<n -> nth i (slip x n) 0=h.
Proof.
 intros A N S'. destruct (warmup s d A) as (x&P&L).
 destruct (rise s x 0 h P ltac:(lia) S') as (y&Y&R&_&B).
 destruct (fall s y h n Y N) as (z&Z&T&C&E).
 exists z;split;auto. split;[lia|]. intros i I.
 pose proof (proj2 (records _ _ _ Z) i) as F. specialize (F (nth i (slip z n) 0) I).
 apply Nat.le_antisymm.
 - destruct (E _ _ (proj2 F (le_n _))) as [U|U];[lia|specialize (B _ _ U);lia].
 - apply (proj2 (records _ _ _ Z) i h I). apply C;[lia|]. apply (proj2 (within _ _ _ Y));lia.
Qed.

Theorem indistinguishable s k n m :
 0<m -> m<=n -> k<n -> n+m<=s ->
 exists x z y, path s x n /\ path s z n /\ path s y m /\
   length x=length z /\
   (forall i, i<k -> nth i (slip x n) 0=nth i (slip z n) 0) /\
   weave s z y /\
   (forall a, weave a x y <-> s+min m (n-k)<=a).
Proof.
 intros M O K N.
 destruct (excursion s s n (n-k) ltac:(lia) ltac:(lia) ltac:(lia)) as (x&X&A&B).
 destruct (excursion s (s-k) m 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (y&Y&_&C).
 destruct (excursion s s k 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (v&V&D&E).
 destruct (rise s v k n V ltac:(lia) ltac:(lia)) as (z&Z&L&G&R).
 exists x,z,y. split;[exact X|]. split;[exact Z|]. split;[exact Y|].
 split;[lia|]. split.
 - intros i I. rewrite B by lia.
   assert (H:high v (S i) s).
   { apply (proj2 (records _ _ _ V) i s I). rewrite E;lia. }
   apply Nat.le_antisymm.
   + apply (proj2 (records _ _ _ Z) i s ltac:(lia));auto.
   + pose proof (proj2 (records _ _ _ Z) i (nth i (slip z n) 0) ltac:(lia)) as F.
     destruct (proj2 F (le_n _)) as (t&T&H').
     pose proof (proj1 (within _ _ _ Z) t (member T));lia.
 - split.
   + apply (proj2 (read_off _ _ _ _ _ _ _ Z Y (records _ _ _ Z) (records _ _ _ Y))).
     intros i j I J. unfold slip in I,J;rewrite map_length,seq_length in I,J.
     rewrite C by lia. destruct (le_dec (S i) k) as [F|F];[lia|].
     specialize (R _ _ (proj2 (proj2 (records _ _ _ Z) i _ I) (le_n _)));lia.
   + intro a. split.
     * intro W. destruct n as [|i];[lia|]. destruct m as [|j];[lia|].
       assert (U:high x (S i) s).
       { apply (proj2 (records _ _ _ X) i s ltac:(lia));rewrite B;lia. }
       assert (T:high y (S j) (s-k)).
       { apply (proj2 (records _ _ _ Y) j (s-k) ltac:(lia));rewrite C;lia. }
       destruct U as (u&P&H);destruct T as (w&Q&F).
       pose proof (forward W P Q);lia.
     * intro H.
       assert (F:accepts k (excess s k (slip x n)) (excess s k (slip y m))).
       { intros i j I J. right. unfold excess. destruct (lt_dec j m).
         - rewrite C by lia;lia.
         - rewrite nth_overflow by (unfold slip;rewrite map_length,seq_length;lia);lia. }
       pose proof (upper _ _ _ _ M O K N _ _ X Y F) as W.
       clear -W H. induction W;[constructor|apply Weave.left|apply Weave.right];auto;lia.
Qed.
Print Assumptions indistinguishable.
