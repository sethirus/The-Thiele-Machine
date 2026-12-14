From Coq Require Import Arith Lia Bool List.
Require Import ch22_tree_floors TreeView Crossing Recover.

Fixpoint level h p :=
 match h,p with
 | 0,tip _ => True
 | S k, fork _ x y => level k x /\ level k y
 | _,_ => False
 end.
Definition blank h := view h 0 empty.
Lemma bare h i : view h i empty = blank h.
Proof.
  unfold blank. induction h as [|h IH] in i|-*;[reflexivity|].
  cbn [view]. now rewrite (IH (2*i+1)),(IH (2*i+2)),(IH (2*0+1)),(IH (2*0+2)).
Qed.
Lemma initial h : level h (blank h) /\ load (blank h)=0.
Proof.
  induction h as [|h [A B]];[now split|].
  change (level (S h) (fork false (view h 1 empty) (view h 2 empty)) /\
          load (fork false (view h 1 empty) (view h 2 empty))=0).
  rewrite !bare. cbn [level load one]. rewrite B. auto.
Qed.
Lemma same_level h p q : tick p q -> level h p -> level h q.
Proof.
  intro T. induction T in h|-*;destruct h;cbn [level];intuition.
Qed.
Lemma cleared h p : level h p -> load p=0 -> p=blank h.
Proof.
  induction h as [|h IH] in p|-*;destruct p as [[]|[] x y];
    cbn [level load one];try contradiction;try discriminate;try reflexivity.
  intros [X Y] E. change (fork false x y=fork false (view h 1 empty) (view h 2 empty)).
  rewrite !bare. f_equal;apply IH;auto;lia.
Qed.
Lemma paid p : top p=true -> 1<=load p.
Proof. destruct p as [[]|[]];cbn [top load one];intros;try discriminate;lia. Qed.
Definition came h s n p := trip s (blank h) n p.
Lemma shape h s n p : came h s n p -> level h p.
Proof.
  unfold came. generalize (proj1 (initial h)). generalize (blank h).
  intros x H T. induction T;[assumption|]. apply IHT. eapply same_level;eauto.
Qed.
Lemma extend s x n y z : trip s x n y -> tick y z -> load z<=s ->
  trip s x (S n) z.
Proof.
  intros T Q Z. induction T; [eapply go;[exact Q|exact Z|constructor]|].
  eapply go;eauto.
Qed.
Lemma widen s t x n y : trip s x n y -> s<=t -> trip t x n y.
Proof. intros T K. induction T; [constructor|eapply go;[exact H|lia|assumption]]. Qed.

(* One of the immediate children can still be obtained from empty in s places.
   That child cannot be a root, so the very next step cannot put down the parent. *)
Definition small h s p := exists n, came h s n p.
Definition waiting h s p := match p with
 | fork false x y => small h s x \/ small h s y
 | _ => False end.
Lemma idle h s p : level h p -> load p=0 -> small h s p.
Proof. intros X Y. rewrite (cleared h _ X Y). exists 0. constructor. Qed.
Lemma single h s p : level (S h) p -> load p<=1 -> top p=false -> waiting h s p.
Proof.
  destruct p as [b|[] x y];cbn [level top load one waiting];try contradiction;try discriminate.
  intros [X Y] D _. destruct (Nat.eq_dec (load x) 0).
  - left;apply idle;assumption.
  - right;apply idle;[exact Y|lia].
Qed.
Lemma keep_small h s x x' y :
  level h y -> tick x x' -> load x'+load y<=S s ->
  small h s x \/ small h s y -> small h s x' \/ small h s y.
Proof.
  intros Y T K [[n X]|Z];[|now right]. destruct (Nat.eq_dec (load y) 0).
  - right;apply idle;assumption.
  - left;exists (S n). eapply extend;[exact X|exact T|lia].
Qed.
Lemma keep_waiting h s (none:forall p, small h s p -> top p=true -> False) p q :
  level (S h) p -> waiting h s p -> tick p q -> load q<=S s -> waiting h s q.
Proof.
  destruct p as [b|[] x y];cbn [level waiting];try contradiction.
  intros [X Y] W T K. inversion T;subst;cbn [waiting load one] in *.
  - destruct W;exfalso;eapply none;eassumption.
  - eapply keep_small;eassumption.
  - apply or_comm. eapply keep_small;[exact X|eassumption|lia|tauto].
Qed.

Section AtTheFork.
Variables h s clean visit:nat.
Local Notation k := (S h).
Local Notation room := (S (S (S s))).
Local Notation tight := (S (S s)).
Local Notation wait := (waiting h s).
Variable none : forall p, small h s p -> top p=true -> False.
Variable price : forall n p, came k room n p -> top p=true -> load p=1 -> clean<=n.
Variable impossible : forall n p, came k tight n p -> top p=true -> load p=1 -> False.
Variable return_one : forall n p, came k tight n p -> top p=true -> load p<=S s -> visit<=n.

(* Count each branch separately. The second walk fits in one less place.
   Either the first has already paid for a clean finish, or some branch
   still needs a spell with all but one place. *)
Definition order x y t := exists i j, came k room i x /\ came k tight j y /\
    i+j<=t /\ (clean<=i \/ wait x \/ wait y).
Definition account x y t := order x y t \/ order y x t.
Lemma start_account t i x y :
  came k room i x -> i<=t -> level k y -> load y=0 -> order x y t.
Proof.
  intros X D Y E. exists i,0. split;[exact X|].
  split;[rewrite (cleared _ _ Y E);constructor|].
  split;[lia|]. right;right. apply single;auto;[lia|].
  destruct (top y) eqn:P;[pose proof (paid _ P);lia|reflexivity].
Qed.
Lemma charge x y t i j :
  came k room i x -> came k tight j y -> i+j<=t -> load x+load y<=room ->
  (load x<=S s -> load y<=S s -> clean<=i \/ wait x \/ wait y) ->
  order x y t.
Proof.
  intros X Y D W H. exists i,j. repeat split;auto.
  destruct (le_dec (load x) (S s)) as [A|A].
  - destruct (le_dec (load y) (S s)) as [B|B];[auto|].
    destruct (top x) eqn:P.
    + pose proof (paid _ P). left. exact (price i x X P ltac:(lia)).
    + right;left. exact (single _ _ _ (shape _ _ _ _ X) ltac:(lia) P).
  - destruct (top y) eqn:P.
    + pose proof (paid _ P). exfalso;exact (impossible j y Y P ltac:(lia)).
    + right;right. exact (single _ _ _ (shape _ _ _ _ Y) ltac:(lia) P).
Qed.
Lemma more x y t q :
  account x y t -> tick x q -> load q+load y<=room -> account q y (S t).
Proof.
  intros [(i&j&X&Y&D&U)|(i&j&Y&X&D&U)] T K.
  - left. apply (charge _ _ _ (S i) j).
    + eapply extend;[exact X|exact T|lia].
    + exact Y.
    + lia.
    + exact K.
    + intros A B. destruct U as [U|[U|U]];[left;lia|right;left|tauto].
      exact (keep_waiting h s none _ _ (shape _ _ _ _ X) U T A).
  - destruct (Nat.eq_dec (load y) 0) as [E|E].
    + left. apply (start_account _ (S j)).
      * eapply extend;[eapply widen;[exact X|lia]|exact T|lia].
      * lia.
      * exact (shape _ _ _ _ Y).
      * exact E.
    + right. apply (charge _ _ _ i (S j)).
      * exact Y.
      * eapply extend;[exact X|exact T|lia].
      * lia.
      * lia.
      * intros A B. destruct U as [U|[U|U]];[tauto|tauto|right;right].
        exact (keep_waiting h s none _ _ (shape _ _ _ _ X) U T B).
Qed.
Lemma finish x y t : order x y t -> top x=true -> top y=true ->
  S (load x+load y)<=room -> clean+visit<=t.
Proof.
  intros (i&j&X&Y&D&U) A B K.
  pose proof (paid _ A).
  pose proof (return_one _ _ Y B ltac:(lia)).
  destruct U as [U|[U|U]];[lia|destruct x as [b|[]];discriminate || contradiction
    |destruct y as [b|[]];discriminate || contradiction].
Qed.
Theorem split_bound n f : trip room (blank (S k)) n f ->
    top f=true -> S (clean+visit)<=n.
Proof.
  assert (walk:forall m t x y z, account x y t -> trip room (fork false x y) m z ->
      top z=true -> S (clean+visit)<=t+m).
  { induction m as [|m IH];intros t x y z A P H;
      inversion P as [|p q u w T K Y];subst;[discriminate|].
    inversion T;subst;cbn [load one negb] in K.
    - destruct A as [A|A].
      + pose proof (finish _ _ _ A ltac:(eassumption) ltac:(eassumption) ltac:(lia));lia.
      + pose proof (finish _ _ _ A ltac:(eassumption) ltac:(eassumption) ltac:(lia));lia.
    - pose proof (IH _ _ _ _ (more _ _ _ _ A ltac:(eassumption) K) Y H);lia.
    - assert (R:account y x t) by (unfold account in *;tauto).
      match goal with D:tick y ?w |- _ =>
        pose proof (more _ _ _ w R D ltac:(lia)) as B;
        assert (C:account x w (S t)) by (unfold account in *;tauto);
        pose proof (IH _ _ _ _ C Y H);lia end. }
  replace (blank (S k)) with (fork false (blank k) (blank k)).
  - apply (walk n 0). left. apply (start_account _ 0);[constructor|lia|apply initial|apply initial].
  - change (fork false (blank k) (blank k)=fork false (view k 1 empty) (view k 2 empty)).
    now rewrite !bare.
Qed.
End AtTheFork.
Print Assumptions split_bound.
