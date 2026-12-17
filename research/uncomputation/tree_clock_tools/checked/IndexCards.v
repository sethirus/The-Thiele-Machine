(* Connect an ordered grid to prices at individual boards. *)
From Coq Require Import List Arith Lia PArith Bool.
Require Import ch22_tree_floors TreeView Fold GridCode BoardSwap VisitCards Raised.
Import GridCodeProof.
Module Encoder.
Inductive drawn h cap : picture->Prop :=
| origin i: drawn h cap (view h i empty)
| arrive x y: drawn h cap x -> tick x y -> load y<=cap -> drawn h cap y.

Lemma blank_index h i j : view h i empty=view h j empty.
Proof. induction h in i,j|-*;cbn [view empty];auto;f_equal;apply IHh. Qed.
Lemma same_blank h i y : alike (view h i empty) y -> y=view h 0 empty.
Proof.
 induction h as [|h IH] in i,y|-*;cbn [view empty];intro A;inversion A;subst;auto.
 all: f_equal;(etransitivity;[eapply IH;eassumption|apply blank_index]).
Qed.

Lemma exchange h cap x y : drawn h cap x -> alike x y -> drawn h cap y.
Proof.
 induction 1 in y|-*;intro E.
 - rewrite (same_blank _ _ _ E). constructor.
 - destruct (matching _ _ E x (symmetric _ _ H0)) as (w&T&Q).
   eapply arrive;[apply IHdrawn;exact Q|now apply symmetric|].
   rewrite <-(loads _ _ E);auto.
Qed.

Definition number (f:encoder) x :=
 match f x with Some i=>Pos.to_nat i | None=>0 end.
Theorem to_board h cap (n:positive) g f :
 indexed h cap g f ->
 every (fun i _=>Pos.ltb i n) g=true ->
 BoardPrice.projection h cap (Pos.to_nat n) g (number f) (drawn h cap).
Proof.
 intros [A H] B.
 assert (image:forall x,drawn h cap x -> exists i,f x=Some i).
 { intros x W;induction W.
   - exists xH;auto.
   - destruct IHW as (a&F).
     destruct (H _ _ F) as (z&G&T&D).
     destruct (D _ H0 H1) as (d&I&E);eauto. }
 constructor.
 - constructor.
 - intros x W. destruct (image _ W) as (a&E).
   destruct (H _ _ E) as (z&G&[U M]&_).
   unfold number,weight. rewrite E,(read_row _ _ _ G).
   split;[apply Pos2Nat.inj_lt;apply Pos.ltb_lt;exact (every_get _ _ _ _ B G)|auto].
 - intros x y W T L. split;[eapply arrive;eauto|].
   destruct (image _ W) as (a&E).
   destruct (H _ _ E) as (z&G&_&D). destruct (D _ T L) as (d&I&F).
   unfold number,next. rewrite E,F,(read_row _ _ _ G).
   now apply in_map.
 - exact (exchange h cap).
Qed.
End Encoder.
Print Assumptions Encoder.to_board.
