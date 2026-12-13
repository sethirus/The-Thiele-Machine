(** Forget the lower part of a strip. Allow the new first position to
    change freely. In the frozen part below it, even an unlimited number
    of free changes cannot dispose of the last occupied position. *)
From Coq Require Import Arith Bool Lia List Sorting.Sorted.
Require Import ch22_toll Track Layout Mixed Retained Anchor.
Import ListNotations.

Lemma reversible p u v : toggle p u v -> toggle p v u.
Proof.
 induction 1;[rewrite <- (negb_involutive x) at 2;constructor|constructor;auto].
Qed.

Lemma prefix p u v : toggle p u v -> forall k,
 firstn k u=firstn k v \/ toggle p (firstn k u) (firstn k v).
Proof.
 induction 1;intros [|k];cbn;auto.
 - right;constructor.
 - destruct (IHtoggle k) as [->|R];[auto|right;constructor;auto].
Qed.
Lemma suffix p u v : toggle p u v -> forall k,
 skipn k u=skipn k v \/ exists b,toggle b (skipn k u) (skipn k v).
Proof.
 induction 1 as [x u|p x u v T IH];intros [|k];cbn.
 - right;exists true;constructor.
 - auto.
 - right;exists p;constructor;auto.
 - apply IH.
Qed.
Lemma still_lit u v k : toggle false u v -> 1<=load (firstn k u) ->
 1<=load (firstn k v).
Proof.
 intros T H. destruct (prefix _ _ _ T k) as [<-|A];auto.
 destruct (load (firstn k v)) eqn:E;[|lia].
 exfalso;exact (proj2 (unlit _ E) _ (reversible _ _ _ A)).
Qed.

Lemma load_parts u k :
 load (firstn k u)+load (skipn k u)=load u.
Proof.
 revert k;induction u as [|[|] u IH];intros [|k];cbn;auto.
Qed.

Lemma ordered i u : StronglySorted lt (strip i u).
Proof.
 revert i;induction u as [|[|] u IH];intro i;cbn [strip];[constructor| |auto].
 constructor;[auto|]. apply Forall_forall;intros x X;apply strip_range in X;lia.
Qed.

Lemma step_strip b u v : toggle b u v -> load v<=5 ->
 step 5 (strip 1 u) (strip 1 v) 0.
Proof.
 intros T cap.
 destruct (changing _ _ _ T 1) as (L&j&J&feed&bit&other).
 assert (ready:j=1 \/ In (j-1) (strip 1 u)) by tauto.
 destruct (in_dec Nat.eq_dec j (strip 1 u)) as [down|up].
 - assert (strip 1 v=del j (strip 1 u)).
   { apply sorted_ext;[apply ordered|apply sorted_filter,ordered|].
     intro x;rewrite in_del. destruct (Nat.eq_dec x j) as [->|K];[tauto|rewrite other by auto;tauto]. }
   rewrite H;constructor;auto.
 - assert (strip 1 v=ins j (strip 1 u)).
   { apply sorted_ext;[apply ordered|apply sorted_ins,ordered|].
     intro x;rewrite in_ins. destruct (Nat.eq_dec x j) as [->|K];[tauto|rewrite other by auto;tauto]. }
   rewrite <- (strip_length 1 v) in cap;rewrite H,length_ins in cap by auto.
   rewrite H;constructor;auto;lia.
Qed.

Lemma crop h C u r D v : moves h C u r D v -> r=0 ->
 length u=length v /\ forall j,top (held D) (firstn j v)=true -> finish h C (firstn j u).
Proof.
 induction 1 as [C u|C u m B k z D v step size rest IH|
     C u t r D v tick size rest IH|C u t r D v tick size rest IH];intro E.
 - split;[auto|intros;constructor;auto].
 - assert (k=0 /\ z=0) as [-> ->] by lia. destruct (IH eq_refl) as [L G].
   split;[auto|intros j J]. eapply tree_move;[exact step|pose proof (load_parts u j);lia|auto].
 - destruct (IH E) as [L G].
   split;[pose proof (proj1 (changing _ _ _ tick 1));lia|intros j J].
   destruct (prefix _ _ _ tick j) as [->|A];[auto|].
   eapply stem_move;[exact A|pose proof (load_parts t j);lia|auto].
 - lia.
Qed.

Lemma prefix_seen v k :
 0<load (skipn k v) ->
 exists j,k<j<=length v /\ forall p,top p (firstn j v)=true.
Proof.
 revert k;induction v as [|x v IH];intros [|k] W;cbn in *;try lia.
 - destruct x.
   + exists 1;split;[lia|reflexivity].
   + destruct (IH 0 W) as (j&J&T);exists (S j);split;[lia|intro;apply T].
 - destruct (IH k W) as (j&J&T);exists (S j);split;[lia|intro;apply T].
Qed.

Lemma blank_prefix j n : j<=n -> firstn j (repeat false n)=repeat false j.
Proof.
 revert n;induction j;intros [|n] L;cbn;auto;[lia|]. rewrite IHj by lia;auto.
Qed.

Theorem nothing_high h n ms w C D v :
 5<=h -> gplay (tpreds h) (h+2) [] ms w C -> In 1 C -> w<=1+(h-6) ->
 moves h C (repeat false n) 0 D v -> load (skipn (35-h) v)=0.
Proof.
 intros tall G root W path. destruct (crop _ _ _ _ _ _ path eq_refl) as [L T].
 rewrite repeat_length in L.
 destruct (Nat.eq_dec (load (skipn (35-h) v)) 0) as [ok|bad];auto;exfalso.
 destruct (prefix_seen v (35-h) ltac:(lia)) as (j&J&A).
 specialize (T j (A _));rewrite blank_prefix in T by lia.
 assert (at_j:attempt h j (1+(h-6))) by (exists ms,w,C;auto).
 pose proof (last_position h j tall at_j);lia.
Qed.
