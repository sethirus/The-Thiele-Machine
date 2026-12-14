(* Prices when we only order three places on one side and six on the
   other. The two orders do not have to name the same pair of cards. *)
From Coq Require Import Arith List Bool.
Require Import Fold Crossing Join Below10 Slips10.
Import ListNotations.
Definition order n :=
  filter (fun a=>used_here a =? n) (catalogue 10 151 g4 routes).
Definition ask x y :=
  (if 139<=?first x+first y then true else
     139<=?both 10 139 (outward x) (outward y)) &&
  (if 151<=?last x+last y then true else
     151<=?both 9 151 (home x) (home y)).
Theorem separate_orders :
  forall x y, In x (order 3) -> In y (order 6) -> ask x y=true.
Proof.
  assert (H:forallb (fun x=>forallb (ask x) (order 6)) (order 3)=true).
  { vm_compute. reflexivity. }
  intros x y X Y. apply forallb_forall with (x:=x) in H;[|assumption].
  now apply forallb_forall with (x:=y) in H.
Qed.
Print Assumptions separate_orders.
