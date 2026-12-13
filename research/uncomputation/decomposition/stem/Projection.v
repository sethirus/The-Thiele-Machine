(** The original binary tree, with a chain above its root. The entire
    chain keeps its labels. Only the tree itself is folded. *)
From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll StemBoard.
Import ListNotations BoardFolding.
Definition laid v :=
  if v <? 100 then tpreds 5 v
  else if v =? 100 then [1] else [v-1].
Definition fold v :=
  if v <? 64 then folded v else if v <? 100 then 0 else v.

Lemma correspond v : graph (fold v) = map fold (laid v).
Proof.
  destruct (lt_dec v 101).
  - assert (A:forallb (fun x=>if list_eq_dec Nat.eq_dec (graph (fold x)) (map fold (laid x)) then true else false) (seq 0 101)=true)
      by (vm_compute;reflexivity).
    apply forallb_forall with (x:=v) in A;[|apply in_seq;lia].
    destruct (list_eq_dec Nat.eq_dec (graph (fold v)) (map fold (laid v)));congruence.
  - unfold laid,graph,fold.
    repeat match goal with
           | |- context [?x <? ?y] => rewrite (proj2 (Nat.ltb_ge x y) ltac:(lia))
           | |- context [?x =? ?y] => rewrite (proj2 (Nat.eqb_neq x y) ltac:(lia))
           | |- context [map ?f [_]] => cbn [map]
           end. reflexivity.
Qed.

Theorem to_triangle ms w D : gplay laid 7 [] ms w D -> In 130 D ->
  exists ns z E, gplay graph 7 [] ns z E /\ z<=w /\ In 130 E.
Proof.
  intros P I.
  assert (N:forall v,laid v<>[] -> graph (fold v)<>[]).
  { intros v X. rewrite correspond. destruct (laid v);[contradiction|discriminate]. }
  assert (feed:forall v u,In u (graph (fold v)) ->
               graph u=[] \/ exists x,In x (laid v) /\ laid x<>[] /\ fold x=u).
  { intros v u U. rewrite correspond in U. apply in_map_iff in U as (x&<-&X).
    destruct (list_eq_dec Nat.eq_dec (laid x) []) as [E|F].
    - left;rewrite correspond,E;auto.
    - right;exists x;auto. }
  destruct (image_play laid graph fold N feed _ _ _ _ _ P [] (NoDup_nil _))
    as (ns&z&E&Q&_&B&R).
  { intro y. split;[intros []|intros (x&[]&_ )]. }
  exists ns,z,E. split;[exact Q|]. split;[exact B|]. apply R. exists 130;split;[exact I|reflexivity].
Qed.
