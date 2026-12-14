(* Prices in the two printed tables. In the second table both minima
   come from the same row, although their winning slips can differ. *)
From Coq Require Import List Arith Bool.
Require Import Fold Crossing Join Sides10 Slips10.
Import ListNotations.

Definition capped a b c t :=
  let p := loads t in
  (nth 0 p 0 <=? a) && (nth 1 p 0 <=? b) && (nth 2 p 0 <=? c).
Definition best (price:rates->nat) (rows:list rates) :=
  fold_left (fun m r=>min m (price r)) rows 1001.
Definition visit_price rs n a b c :=
  best (fun r=>if used_here r<=?n then
    least 1001 (filter (capped a b c) (outward r)) else 1001) rs.
Definition both_price rs a u v :=
  best (fun r=>if used_here r<=?8 then
    least 1001 (filter (capped a 10 10) (outward r)) +
    least 1001 (filter (capped u v 9) (home r)) else 1001) rs.
Definition prices (rs:list rates) :=
  let v:=visit_price rs in let b:=both_price rs in
  [v 8 10 10 10; v 8 10 8 7; v 8 10 10 7; v 2 10 10 7;
   v 8 10 9 7; v 2 10 9 7; v 8 9 10 7;
   v 8 10 8 10; v 6 10 8 10; v 6 9 8 10; v 8 8 10 10; v 6 8 10 10;
   b 10 9 9; b 10 8 7; b 10 9 7; b 9 9 7; b 10 8 9; b 9 8 9].
Lemma printed : prices (catalogue 10 1001 g5 routes) =
  [144;259;209;212;219;226;221;178;180;182;190;192;316;724;634;678;362;366].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions printed.
