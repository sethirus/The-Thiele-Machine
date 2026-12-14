From Coq Require Import Arith Bool List PArith Lia.
Require Import Fold Crossing.
Import ListNotations.

(* Two entries alone can force a price. Zero means the entry is absent. *)
Definition prices (x:ticket) :=
  let a:=nth 0 (loads x) 0 in let b:=nth 1 (loads x) 0 in
  (8 <=? a) &&
  ((7 <? length (loads x)) ||
   ((165 <=? cost x) &&
   ((9 <=? a) || (191 <=? cost x)) &&
   ((8 <=? b) || (339 <=? cost x)) &&
   ((9 <=? a) || (8 <=? b) || (429 <=? cost x)))).
Definition costs (g:graph) (l:sheet) :=
  every (fun i r => if marked r then
    match get l i with None => false | Some xs => forallb prices xs end
    else true) g.
Lemma quote_ok g l i r x : costs g l=true -> get g i=Some r ->
  marked r=true -> offers l i x -> prices x=true.
Proof.
  intros H R B (xs&X&I). unfold costs in H.
  pose proof (every_get _ _ _ _ H R) as A. cbn beta in A. rewrite B,X in A.
  now apply forallb_forall with (x:=x) in A.
Qed.
Lemma different x y s i :
  fit s (loads x) (loads y) ->
  nth i (loads x) 0 <= s-S i \/ nth i (loads y) 0 <= s-S i.
Proof.
  intro F. destruct (lt_dec i (length (loads x))).
  - destruct (lt_dec i (length (loads y))).
    + specialize (F i i l l0). lia.
    + right. rewrite nth_overflow by lia. lia.
  - left. rewrite nth_overflow by lia. lia.
Qed.
Lemma lower x y :
  prices x=true -> prices y=true ->
  length (loads x)+length (loads y) <= 8 ->
  fit 9 (loads x) (loads y) -> 530<=cost x+cost y.
Proof.
  unfold prices. intros X Y L F.
  pose proof (different _ _ _ 0 F) as A.
  pose proof (different _ _ _ 1 F) as B.
  rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!orb_true_iff,
    !Nat.leb_le,!Nat.ltb_lt in X,Y.
  assert (U:0<length (loads x)).
  { destruct (loads x); [cbn [nth] in X|]; simpl; lia. }
  assert (V:0<length (loads y)).
  { destruct (loads y); [cbn [nth] in Y|]; simpl; lia. }
  lia.
Qed.
Theorem together_price g l : ready g l -> costs g l=true -> meet g l 9 531 0.
Proof.
  intros R C i j a b t I J A B U (x&y&X&Y&T'&_&_&F).
  pose proof (proj1 (proj2 (proj2 R i a I)) x X).
  pose proof (proj1 (proj2 (proj2 R j b J)) y Y).
  pose proof (lower _ _ (quote_ok _ _ _ _ _ C I A X) (quote_ok _ _ _ _ _ C J B Y) ltac:(lia) F).
  split;[lia|intros;lia].
Qed.
Print Assumptions together_price.
