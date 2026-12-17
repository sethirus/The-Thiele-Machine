(* A functional code need not be invariant under exchanging two children.
   Test that a swapped entry is defined and has the very same value. *)
From Coq Require Import List Bool PArith.
Require Import TreeView BoardSwap Fold GridCode IndexCards.
Import GridCodeProof.
Module SwapCode.
Definition balanced (g:grid) :=
 all_pairs (fun l r d=>match at_pair g r l with
 | Some v=> Pos.eqb d v | None=>false end) g.
Lemma defined g : balanced g=true ->
 forall l r d, at_pair g l r=Some d -> at_pair g r l=Some d.
Proof.
 intros C l r d A. unfold balanced in C.
 pose proof (pair_ok _ g _ _ _ C A) as E. cbv beta in E.
 destruct (at_pair g r l) as [v|] eqn:R;[|discriminate].
 apply Pos.eqb_eq in E. now subst.
Qed.
Lemma mirror g : balanced g=true -> forall l r, at_pair g l r=at_pair g r l.
Proof.
 intros C l r. destruct (at_pair g l r) eqn:E.
 - symmetry;now apply defined.
 - destruct (at_pair g r l) eqn:F;auto. rewrite (defined _ C _ _ _ F) in E;discriminate.
Qed.
Definition respects (f:encoder) := forall x y,alike x y -> f x=f y.
Lemma first : respects leaf.
Proof. intros x y A. destruct A;reflexivity. Qed.
Lemma join lo hi f :
 balanced lo=true -> balanced hi=true -> respects f -> respects (parent lo hi f).
Proof.
 intros L H U x y A. destruct A as [b|b x y u v P Q|b x y u v P Q];cbn [parent];auto.
 - now rewrite (U _ _ P),(U _ _ Q).
 - rewrite (U _ _ P),(U _ _ Q). destruct (f u),(f v);auto.
   apply mirror. destruct b;auto.
Qed.
Theorem code f : respects f ->
 forall x y,alike x y -> Encoder.number f x=Encoder.number f y.
Proof. intros C x y A. unfold Encoder.number. now rewrite (C _ _ A). Qed.
End SwapCode.
Print Assumptions SwapCode.first.
Print Assumptions SwapCode.join.
Print Assumptions SwapCode.code.
