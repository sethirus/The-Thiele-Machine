From Coq Require Import List Arith Bool PArith Lia.
Require Import Fold Crossing.
Import ListNotations.

Definition lazy_and (a:bool) (b:unit -> bool) := if a then b tt else false.
Lemma and_ok a b : lazy_and a b = true <-> a=true /\ b tt=true.
Proof. destruct a; simpl; intuition discriminate. Qed.

Fixpoint seek {A} (f:A->bool) (xs:list A) :=
  match xs with []=>false | x::ys=>if f x then true else seek f ys end.
Lemma found {A} (f:A->bool) xs : seek f xs=true -> exists x, In x xs /\ f x=true.
Proof.
  induction xs as [|x xs IH]; simpl;[discriminate|].
  destruct (f x) eqn:E.
  - intro H;exists x;auto.
  - intro H;destruct (IH H) as (y&I&F). exists y;auto.
Qed.

Fixpoint covers (n:nat) (q p:peaks) : bool :=
  match q with
  | [] => true
  | a::xs => lazy_and ((a<=?n) || (a<=?hd 0 p)) (fun _=>covers n xs (tl p))
  end.
Lemma cover_ok n q p : covers n q p=true ->
  forall i, nth i q 0 <= max n (nth i p 0).
Proof.
  revert p; induction q as [|a q IH]; intros p C [|i]; simpl; try lia.
  - apply and_ok in C as [H _]. rewrite orb_true_iff,!Nat.leb_le in H.
    destruct p; simpl in *; lia.
  - apply and_ok in C as [_ H]. specialize (IH _ H i). destruct p; [destruct i|]; exact IH.
Qed.

Definition followsb (xs ys:list ticket) :=
  forallb (fun p=>seek (fun q=>
    lazy_and (covers (length (loads q)) (loads q) (loads p)) (fun _=>cost q <=? S (cost p))) ys) xs.
Lemma passes l i j xs ys :
  get l i=Some xs -> get l j=Some ys -> followsb xs ys=true -> follows l i j.
Proof.
  intros X Y H p (a&A&B). rewrite X in A;inversion A;subst a.
  unfold followsb in H. apply forallb_forall with (x:=p) in H; auto.
  apply found in H as (q&Q&T'). apply and_ok in T' as [F K].
  exists q. split;[exists ys;auto|]. split;[now apply Nat.leb_le|now apply cover_ok].
Qed.

Definition cell (l:sheet) i r :=
  match get l i with
  | Some xs =>
    (negb (used r =? 0) || Pos.eqb i xH) &&
    forallb (fun x=>length (loads x) =? used r) xs &&
    forallb (fun j=>match get l j with
       | None=>false
       | Some ys=> followsb xs ys && followsb ys xs end) (edges r)
  | _=>false end.
Definition inspect g (l:sheet) :=
  match get l xH with
  | Some (T 0 []::_) => every (cell l) g
  | _ => false end.

Lemma inspect_ok g l : inspect g l=true -> ready g l.
Proof.
  unfold inspect.
  destruct (get l xH) as [[|[[|t] [|a p]] ps]|] eqn:E; try discriminate.
  intro H. split; [exists (T 0 []::ps); split; [exact E|now left]|].
  intros i r G. pose proof (every_get _ _ _ _ H G) as F. unfold cell in F.
  destruct (get l i) as [xs|] eqn:X; [|discriminate].
  rewrite !andb_true_iff in F; destruct F as [[Z A] B].
  split;[intro K;rewrite K in Z;now apply Pos.eqb_eq|].
  split.
  - intros x (z&I&J). rewrite X in I;inversion I;subst z.
    apply Nat.eqb_eq. now apply forallb_forall with (x:=x) in A.
  - intros j M. apply forallb_forall with (x:=j) in B; auto.
    destruct (get l j) as [ys|] eqn:Y;[|discriminate].
    apply andb_true_iff in B as [B C]. split;eapply passes;eassumption.
Qed.
Print Assumptions inspect_ok.
