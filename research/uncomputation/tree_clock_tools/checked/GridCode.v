(* Reading a board back through an ordered grid gives a definite
   card. No determinism assumption on Fold.valid is required. *)
From Coq Require Import List Arith Lia PArith Bool.
Require Import ch22_tree_floors TreeView Fold.
Module GridCodeProof.

Definition encoder := picture->option positive.
Definition leaf (x:picture) :=
 match x with tip b=>Some (if b then xO xH else xH) | _=>None end.
Definition parent low high (f:encoder) (x:picture) :=
 match x with
 | tip _=>None
 | TreeView.fork b u v=>
   match f u,f v with
   | Some i,Some j=>at_pair (if b then high else low) i j
   | _,_=>None
   end
 end.

Definition indexed h s g (f:encoder) :=
 (forall i,f (view h i empty)=Some xH) /\
 forall x a,f x=Some a -> exists z,get g a=Some z /\ fits x z /\
    forall y,tick x y -> load y<=s -> exists d,In d (edges z) /\ f y=Some d.

Theorem sound h s g f : indexed h s g f -> valid h s g.
Proof. intro H. exists (fun x a=>f x=Some a). exact H. Qed.

Theorem start s : indexed 0 s leaves leaf.
Proof.
 split;[reflexivity|].
 intros [b|] a F; [destruct b|];inversion F;subst;
 eexists;split;[reflexivity| |reflexivity|];split;[split;reflexivity| |split;reflexivity|];
 intros y T _;inversion T;subst;eexists;split;[now left|reflexivity|now left|reflexivity].
Qed.

Lemma combine h cap g out low high f :
 indexed h cap g f -> join cap g out low high=true ->
 indexed (S h) cap out (parent low high f).
Proof.
 intros [zero cover].
 unfold join. destruct (at_pair low xH xH) as [[p|p|]|] eqn:E;try discriminate.
 rewrite andb_true_iff. intros [L H].
 set (grid_at:=fun b:bool=>if b then high else low).
 assert (ok:forall b,all_pairs
   (test_cell cap g out (grid_at b) (grid_at (negb b)) b) (grid_at b)=true)
    by (destruct b;assumption).
 split.
 - intro i. cbn [view parent empty]. rewrite !zero. exact E.
 - intros [b|b u v] a X;[discriminate|].
   cbn [parent] in X. destruct (f u) as [l|] eqn:U;[|discriminate].
   destruct (f v) as [r|] eqn:V;[|discriminate].
  pose proof (pair_ok _ _ _ _ _ (ok b) X) as F.
  destruct (cover _ _ U) as (x&Gx&[ux tx]&Sx).
  destruct (cover _ _ V) as (y&Gy&[uy ty]&Sy).
  unfold test_cell in F. rewrite Gx,Gy in F.
  destruct (get out a) as [z|] eqn:Gz; [|discriminate].
  rewrite !andb_true_iff in F. destruct F as [[[[N B] P] A] D].
  apply Nat.eqb_eq in N. apply Bool.eqb_prop in B.
  exists z. split; [reflexivity|]. split.
  { split; [cbn [load]; now rewrite ux,uy|exact B]. }
  intros t T W. inversion T; subst; cbn [load] in W.
  + rewrite <-tx,<-ty,H4,H5 in P. cbn [negb andb orb] in P.
    destruct (affordable _ _ _ _ P ltac:(unfold size;now rewrite <-ux,<-uy)) as (d&I&J).
    exists d. split;[assumption|]. cbn [parent];rewrite ?U,?V,?J;exact I.
  + destruct (Sx x' ltac:(assumption) ltac:(lia)) as (p&I&J).
    destruct (cover _ _ J) as (x1&G1&[ux1 _]&_).
    apply forallb_forall with (x:=p) in A;[|exact I]. rewrite G1 in A.
    destruct (affordable _ _ _ _ A ltac:(unfold size;now rewrite <-ux1,<-uy)) as (d&K&M).
    exists d. split; [assumption|]. cbn [parent];rewrite ?U,?V,?J;exact K.
  + destruct (Sy y' ltac:(assumption) ltac:(lia)) as (p&I&J).
    destruct (cover _ _ J) as (y1&G1&[uy1 _]&_).
    apply forallb_forall with (x:=p) in D;[|exact I]. rewrite G1 in D.
    destruct (affordable _ _ _ _ D ltac:(unfold size;now rewrite <-ux,<-uy1)) as (d&K&M).
    exists d. split; [assumption|]. cbn [parent];rewrite ?U,?V,?J;exact K.
Qed.
End GridCodeProof.
Print Assumptions GridCodeProof.combine.
