From Coq Require Import List Arith Bool PArith Lia.
Require Import Fold Crossing Join.
Import ListNotations.

Definition high (s:nat) (x:ticket) :=
  match loads x with [] => false | a::_ => s <=? a end.

Definition high_at_top s (g:graph) (l:sheet) :=
  every (fun i r=> if marked r then
            match get l i with None=>false | Some xs=>forallb (high s) xs end
           else true) g.

Lemma top_peak s g l i r x :
  high_at_top s g l=true -> get g i=Some r -> marked r=true ->
  offers l i x -> 0 < length (loads x) /\ s<=nth 0 (loads x) 0.
Proof.
  intros P R B (xs&X&I). unfold high_at_top in P.
  pose proof (every_get _ _ _ _ P R) as A. cbn beta in A. rewrite B,X in A.
  apply forallb_forall with (x:=x) in A; [|assumption].
  unfold high in A. destruct (loads x); simpl; [discriminate|].
  apply Nat.leb_le in A;lia.
Qed.

Theorem no_return h s g l visit :
  valid h (S s) g -> ready g l -> meet g l (S s) visit 0 ->
  high_at_top s g l=true -> bounds (S h) (S s) visit None.
Proof.
  intros V R M H ms L A.
  assert (K:meet g l (S s) visit (S (length ms))).
  { intros i j a b t I J B C D E.
    split; [exact (proj1 (M i j a b t I J B C D E))|].
    intros d (x&y&X&Y&_&_&_&F).
    destruct (top_peak _ _ _ _ _ _ H I B X) as [U P].
    destruct (top_peak _ _ _ _ _ _ H J C Y) as [W Q].
    specialize (F 0 0 U W). lia. }
  destruct (last_root _ _ _ _ _ _ V R K ms L A) as [T C].
  split; [exact T|]. intro Q. specialize (C Q). lia.
Qed.
Print Assumptions no_return.
