(* A sufficient price on the wrong card must not validate a move. *)
From Coq Require Import List PArith.
Require Import TreeView LocalRaises Address GridCode.
Import ListNotations.
Definition due : list LocalCosts.request := [(0,(tip true,3));(0,(tip false,3))].
Definition bills : list Receipts.quote := [(2%positive,3);(1%positive,3)].
Example reject :
 Address.matches GridCodeProof.leaf bills due = true /\
 Receipts.pays (rev bills) due = true /\
 Address.matches GridCodeProof.leaf (rev bills) due = false /\
 Address.matches GridCodeProof.leaf (tl bills) due = false /\
 Address.matches GridCodeProof.leaf bills (tl due) = false /\
 Address.matches (fun _=>None) bills due = false.
Proof. repeat split;reflexivity. Qed.
Print Assumptions reject.
