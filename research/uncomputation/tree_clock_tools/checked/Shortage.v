(* Extra places required in the worst case among pairs that pass the
   shortened test. The lengths n and m are the two final loads. *)
From Coq Require Import List Arith Lia.
Require Import Weave Hills Match Finish Crossing Ranks Climb.
Import ListNotations.

Lemma more_room s a x n :
 path s x n -> s<=a -> path a x n.
Proof.
 induction 1;intro L;[constructor|eapply step;eauto;lia].
Qed.

Lemma prefix_fit s k n m p q :
 0<m -> m<=n -> k<n -> n+m<=s ->
 ordinary s n p -> ordinary s m q ->
 accepts k (excess s k p) (excess s k q) ->
 fit (s+min m (n-k)) p q.
Proof.
 intros M O K N [P [D B]] [Q [E C]] A i j I J.
 assert (L:nth i p 0 + S j<=s+m) by (specialize (B i ltac:(lia));lia).
 destruct (le_dec m (n-k)) as [H|H];[left;lia|].
 set (a:=min i (k-1)). set (b:=min j (k-1)).
 assert (U:a<k /\ b<k /\ a<=i /\ b<=j /\ i<=a+(n-k) /\ j<=b+(n-k)).
 { unfold a,b;lia. }
 destruct U as (R&T&F&G&V&W).
 specialize (D a i F ltac:(lia)). specialize (E b j G ltac:(lia)).
 specialize (A a b R T). unfold excess in A. lia.
Qed.

Theorem upper s k n m :
 0<m -> m<=n -> k<n -> n+m<=s ->
 forall x y, path s x n -> path s y m ->
 accepts k (excess s k (slip x n)) (excess s k (slip y m)) ->
 weave (s+min m (n-k)) x y.
Proof.
 intros M O K N x y X Y A.
 pose proof (records _ _ _ X) as P. pose proof (records _ _ _ Y) as Q.
 pose proof (more_room s (s+min m (n-k)) _ _ X ltac:(lia)) as U.
 pose proof (more_room s (s+min m (n-k)) _ _ Y ltac:(lia)) as V.
 apply (proj2 (read_off _ _ _ _ _ _ _ U V P Q)).
 eapply prefix_fit;[exact M|exact O|exact K|exact N| | |exact A].
 - apply properties;exists x;auto.
 - apply properties;exists y;auto.
Qed.
Print Assumptions upper.

Lemma identify s x n p :
 path s x n -> represents n x p -> slip x n=p.
Proof.
 intros X [L H]. destruct (records _ _ _ X) as [J G].
 apply nth_ext with (d:=0) (d':=0);[lia|].
 intros i I. apply Nat.le_antisymm;[apply H;[lia|apply G;lia]|apply G;[lia|apply H;lia]].
Qed.

Theorem sharp s k n m :
 0<m -> m<=n -> k<n -> n+m<=s ->
 exists x y, path s x n /\ path s y m /\
   accepts k (excess s k (slip x n)) (excess s k (slip y m)) /\
   (forall a, weave a x y <-> s+min m (n-k)<=a).
Proof.
 intros M O K N.
 destruct (attainable s n s ltac:(lia)) as (x&X&P).
 destruct (attainable s m (s-k) ltac:(lia)) as (y&Y&Q).
 exists x,y. split;auto. split;auto.
 assert (T:accepts k (excess s k (repeat s n)) (excess s k (repeat (s-k) m))).
 { intros i j I J. right. unfold excess. destruct (lt_dec j m) as [L|L].
   - rewrite at_flat by lia;lia.
   - rewrite nth_overflow by (rewrite repeat_length;lia);lia. }
 assert (A:accepts k (excess s k (slip x n)) (excess s k (slip y m))).
 { rewrite (identify _ _ _ _ X P),(identify _ _ _ _ Y Q);exact T. }
 split;[exact A|]. intro a. split.
 - intro W.
   destruct P as [_ H]. destruct Q as [_ G].
   destruct n as [|i];[lia|]. destruct m as [|j];[lia|].
   specialize (H i s ltac:(lia)). rewrite at_flat in H by lia.
   specialize (G j (s-k) ltac:(lia)). rewrite at_flat in G by lia.
   destruct (proj2 H (le_n _)) as (u&U&D). destruct (proj2 G (le_n _)) as (v&V&E).
   pose proof (forward W U V);lia.
 - intro B. pose proof (upper _ _ _ _ M O K N _ _ X Y A) as W.
   clear -W B. induction W;[constructor|apply Weave.left|apply Weave.right];auto;lia.
Qed.
Print Assumptions sharp.
