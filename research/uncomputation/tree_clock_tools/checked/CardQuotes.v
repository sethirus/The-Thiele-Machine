(* Validate each remaining quote at its own supply stage, without
   expanding every binary card address into a unary numeral. *)
From Coq Require Import List Bool PArith NArith Lia.
Require Import Fold LocalRaises Address CardDistances.
Import ListNotations Receipts LocalCosts CardDistances.CardDistances.
Module CardQuotes.
Fixpoint covered g p (qs:list quote) (rs:list request) :=
 match qs,rs with
 | [],[]=>true
 | (i,d)::tail,(k,_)::rest=>
    N.leb (N.of_nat d) (cost g p k i) && covered g p tail rest
 | _,_=>false
 end.
Theorem certify g p qs rs : covered g p qs rs=true ->
 Address.prices (bill g p) qs rs.
Proof.
 induction qs as [|[i d] tail IH] in rs|-*;destruct rs as [|[k e] more];
 cbn [covered];try discriminate;[constructor|].
 rewrite Bool.andb_true_iff. intros [E F].
 constructor; [|now apply IH].
 cbn [fst snd]. unfold bill. rewrite Pos2Nat.id.
 apply N.leb_le in E. lia.
Qed.
Definition queries : list request :=
 [(0,(TreeView.tip true,1)); (1,(TreeView.tip true,0))].
Example controls :
 covered leaves PriceControls.jumps [(1%positive,1);(1%positive,0)] queries = true /\
 covered leaves PriceControls.jumps [(1%positive,0);(1%positive,1)] queries = false /\
 covered leaves PriceControls.jumps [(1%positive,1)] queries = false.
Proof. repeat split; reflexivity. Qed.
End CardQuotes.
Print Assumptions CardQuotes.certify.
Print Assumptions CardQuotes.controls.
