(* Release precisely the pending sites of a branch. This construction
   is local. A different board may be used on the other branch. *)
From Coq Require Import Arith Bool List Lia.
Require Import ch22_tree_floors Early Pending.
Import ListNotations.
Set Implicit Arguments.

Section Release.
Variable n:nat.
Notation kids := (heap_kids n).

Lemma later_child v u : In u (kids v) -> v<u.
Proof.
 unfold heap_kids. destruct (_ <? n); cbn [In]; intuition lia.
Qed.

Definition ready (b:board) (due:nat->bool) :=
 forall v, due v=true ->
 v<n /\ b v=true /\ (forall u,In u (kids v) -> b u=true).

(* Visiting the heap in numerical order removes parents first.
   All the selected sites and their children need to be present
   initially. Show both legality and that every toggle is a lift. *)
Theorem release room b due : ready b due ->
 let ms:=filter due (seq 0 n) in
 legal n kids room b ms /\ puts b ms=[] /\
 forall v, run b ms v=if due v then false else b v.
Proof.
 intro D.
 assert (B:forall len start (c:board), start+len=n ->
  (forall v,v>=start -> c v=b v) ->
  let xs:=filter due (seq start len) in
  legal n kids room c xs /\ puts c xs=[] /\
  forall v,run c xs v=if (start<=?v) && due v then false else c v).
 { induction len as [|l IH];intros a c N E xs.
   - subst xs. simpl. split;auto. split;auto.
     intro v. destruct (a<=?v) eqn:V; simpl;auto.
     destruct (due v) eqn:U;auto. apply Nat.leb_le in V. destruct (D v U);lia.
   - subst xs. cbn [seq filter]. destruct (due a) eqn:H.
     + destruct (D a H) as (F&A&K).
       assert (Z:c a=true) by (rewrite E;auto).
       assert (G:forall v,v>=S a -> toggle a c v=b v).
       { intros v Y. unfold toggle. rewrite (proj2 (Nat.eqb_neq v a) ltac:(lia));apply E;lia. }
       destruct (IH (S a) _ ltac:(lia) G) as (L&P&M).
       split.
       * split;auto. split;auto. split;[|congruence].
         intros v I. rewrite E;[now apply K|pose proof (later_child a v I);lia].
       * split;[simpl;now rewrite Z|].
         intro v. rewrite run_cons,M. unfold toggle.
         destruct (Nat.eqb_spec v a) as [->|Y].
         -- rewrite Nat.leb_refl,H,Z,(proj2 (Nat.leb_gt (S a) a) ltac:(lia));reflexivity.
         -- assert (Q:(S a<=?v)=(a<=?v)) by
             (destruct (Nat.leb_spec (S a) v), (Nat.leb_spec a v);auto;lia).
            now rewrite Q.
     + destruct (IH (S a) c ltac:(lia) ltac:(intros;apply E;lia)) as (L&P&M).
       split;auto. split;auto. intro v. rewrite M.
       destruct (Nat.eq_dec a v) as [<-|Y];[now rewrite H,!andb_false_r|].
       destruct (Nat.leb_spec (S a) v), (Nat.leb_spec a v);auto;lia. }
 exact (B n 0 b eq_refl ltac:(auto)).
Qed.

(* The selected sites are a union of whole subtrees that have
   already been placed. Transfer the moves to any board agreeing
   there. This includes a new penny above the selected subtrees. *)
Definition unpaid (select:board) (p q:list nat) v :=
 select v && run empty p v && negb (run empty (p++q) v).

Theorem repay room p q (select current:board) :
 legal n kids room empty (p++q) -> once (p++q) ->
 (forall v,select v=true -> In v p) ->
 (forall v u,select v=true -> In u (kids v) -> select u=true) ->
 (forall v,select v=true -> current v=run empty p v) ->
 let ms:=filter (unpaid select p q) (seq 0 n) in
 legal n kids room current ms /\ puts current ms=[] /\
 forall v, run current ms v=
   if select v then run empty (p++q) v else current v.
Proof.
 intros L O A S E ms.
 assert (U:ready current (unpaid select p q)).
 { intros v D. unfold unpaid in D.
   rewrite !andb_true_iff,negb_true_iff in D. destruct D as [[V B] F].
   destruct (in_dec Nat.eq_dec v q) as [I|I].
   - destruct (in_split v q I) as (m&s&->).
     destruct (before n kids room p m s v L O B) as (N&K&_).
     split;auto. split;[now rewrite E|].
     intros u G. rewrite E;[now apply K|exact (S v u V G)].
   - destruct (pending_status p q v O (A v V)) as [_ Z];specialize (Z I);congruence. }
 destruct (release room U) as (G&P&H). split;[exact G|].
 split;[exact P|]. intro v;subst ms;rewrite H;unfold unpaid.
 destruct (select v) eqn:V;[rewrite (E v V)|reflexivity].
 destruct (pending_status p q v O (A v V)) as [B F].
 destruct (in_dec Nat.eq_dec v q) as [I|I].
 - destruct (B I) as [X Y]. now rewrite X,Y.
 - rewrite (F I). now destruct (run empty (p++q) v).
Qed.
End Release.
Print Assumptions release.
Print Assumptions repay.
