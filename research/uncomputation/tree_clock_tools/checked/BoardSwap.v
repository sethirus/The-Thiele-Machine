(* Moving a child to the other side must carry its complete board.
   A price can be checked on one representative only when it too
   survives these exchanges. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_tree_floors TreeView.
Import ListNotations.

Inductive alike : picture -> picture -> Prop :=
| same b : alike (tip b) (tip b)
| straight b x y u v : alike x u -> alike y v ->
    alike (fork b x y) (fork b u v)
| crossed b x y u v : alike x v -> alike y u ->
    alike (fork b x y) (fork b u v).

Lemma root_same x y : alike x y -> top x=top y.
Proof. destruct 1;reflexivity. Qed.
Lemma loads x y : alike x y -> load x=load y.
Proof. induction 1;cbn [load];lia. Qed.
Lemma reverse x y : alike x y -> alike y x.
Proof. induction 1;eauto using alike. Qed.
Lemma symmetric x y : tick x y -> tick y x.
Proof.
  induction 1;try (destruct b;constructor;auto;fail);auto using tick.
Qed.
Theorem matching x y : alike x y -> forall z,tick x z ->
  exists w,tick y w /\ alike z w.
Proof.
  induction 1 as [b|b x y u v l ih r jh|b x y u v l ih r jh];intros z move;
    inversion move;subst.
  - eexists;split;constructor.
  - eexists;split;[apply parent;[rewrite <-(root_same _ _ l)|rewrite <-(root_same _ _ r)];auto|now constructor].
  - match goal with t:tick x _ |- _ => destruct (ih _ t) as (w&a&c) end.
    eexists;split;[apply left_step;exact a|now constructor].
  - match goal with t:tick y _ |- _ => destruct (jh _ t) as (w&a&c) end.
    eexists;split;[apply right_step;exact a|now constructor].
  - eexists;split;[apply parent;[rewrite <-(root_same _ _ r)|rewrite <-(root_same _ _ l)];auto|apply crossed;auto].
  - match goal with t:tick x _ |- _ => destruct (ih _ t) as (w&a&c) end.
    eexists;split;[apply right_step;exact a|apply crossed;auto].
  - match goal with t:tick y _ |- _ => destruct (jh _ t) as (w&a&c) end.
    eexists;split;[apply left_step;exact a|apply crossed;auto].
Qed.

(* A smaller child load goes first. On equal loads use the packed code.
   Coverage does not depend on which numeric tie breaker is chosen. *)
Section Listing.
Variable rank : picture->nat.
Definition ordered x y := load x < load y \/ (load x=load y /\ rank x<=rank y).
Inductive generated : picture->Prop :=
| gen_leaf b: generated (tip b)
| gen_pair b x y: generated x -> generated y -> ordered x y -> generated (fork b x y).
Theorem coverage x : exists y, generated y /\ alike x y.
Proof.
  induction x as [b|b x [u [l a]] y [v [r c]]].
  - exists (tip b);split;constructor.
  - assert (choice:ordered u v \/ ordered v u) by (unfold ordered;lia).
    destruct choice.
    + exists (fork b u v);split;constructor;auto.
    + exists (fork b v u);split;[constructor|apply crossed];auto.
Qed.
Theorem finish h board n :
  board 0=true -> held (tree_size h) board=n ->
  exists t, generated t /\ top t=true /\ load t=n /\ alike (view h 0 board) t.
Proof.
  intros root size. destruct (coverage (view h 0 board)) as [t [gen eq]].
  exists t. rewrite <-(root_same _ _ eq),<-(loads _ _ eq),roots,total_view. auto.
Qed.
End Listing.
Print Assumptions matching.
Print Assumptions finish.

(* To raise the floor on one class, check incoming moves at its chosen
   representative. It need not be the representative visited on a run. *)
Theorem all_incoming (cost extra:picture->nat) supply :
  (forall x y, alike x y -> cost x=cost y) ->
  (forall x, 0<extra x -> exists y,alike x y /\ extra x=extra y /\
     forall w, tick y w -> load w<=supply -> extra y<=S (cost w)) ->
  forall u v,tick u v -> load u<=supply -> extra v<=S (cost u).
Proof.
  intros stable verified u v move fits.
  destruct (Nat.eq_dec (extra v) 0);[lia|].
  destruct (verified v ltac:(lia)) as (y&eq&same_price&ok).
  destruct (matching _ _ eq u (symmetric _ _ move)) as (w&step&paired).
  rewrite same_price,(stable _ _ paired). apply ok;auto.
  now rewrite <-(loads _ _ paired).
Qed.
Theorem finish_floor rank (cost:picture->nat) n t :
  (forall x y, alike x y -> cost x=cost y) ->
  (forall x,generated rank x -> top x=true -> load x=n -> t<=cost x) ->
  forall h b,b 0=true -> held (tree_size h) b=n -> t<=cost (view h 0 b).
Proof.
  intros stable bound h b root count.
  destruct (finish rank h b n root count) as (x&gen&up&size&same_board).
  rewrite (stable _ _ same_board). auto.
Qed.
Print Assumptions all_incoming.
Print Assumptions finish_floor.
