From Coq Require Import List Arith Bool PArith Lia.
Require Import Fold Crossing.
Import ListNotations.

(* Find a lower limit for placing the two children together. A minimum
   over an empty list may return the cutoff, since any lower bound then
   works. No claim that the lists contain real walks is needed. *)
Fixpoint against (s i a j:nat) (q:peaks) :=
  match q with
  | []=>true
  | b::ys => ((a+j<=?s) || (i+b<=?s)) && against s i a (S j) ys
  end.
Fixpoint pairb s i (p q:peaks) :=
  match p with
  | []=>true
  | a::xs => against s i a 1 q && pairb s (S i) xs q
  end.

Lemma against_ok s i a j q :
  (forall k, k<length q -> a+(j+k)<=s \/ i+nth k q 0<=s) ->
  against s i a j q=true.
Proof.
  revert j; induction q as [|b q IH]; intros j H; [reflexivity|].
  simpl. apply andb_true_iff. split.
  - specialize (H 0 ltac:(simpl;lia)). simpl in H. rewrite orb_true_iff,!Nat.leb_le. lia.
  - apply IH. intros k K. specialize (H (S k) ltac:(simpl;lia)). simpl in H. lia.
Qed.
Lemma pairing s p q : fit s p q -> pairb s 1 p q=true.
Proof.
  assert (aux : forall xs i,
    (forall j k,j<length xs -> k<length q ->
       nth j xs 0 + S k<=s \/ i+j + nth k q 0 <= s) ->
    pairb s i xs q=true).
  { induction xs as [|a xs IH]; intros i H; [reflexivity|].
    simpl. apply andb_true_iff. split.
    - apply against_ok. intros k K. specialize (H 0 k ltac:(simpl;lia) K). simpl in H;lia.
    - apply IH. intros j k J K. specialize (H (S j) k ltac:(simpl;lia) K). simpl in H. lia. }
  exact (aux p 1).
Qed.

Definition choose s (xs:list ticket) :=
  filter (fun x=>forallb (fun a=>a<=?s) (loads x)) xs.
Lemma chosen s xs x : In x xs -> room s (loads x) -> In x (choose s xs).
Proof.
  intros I R. apply filter_In. split; [assumption|].
  apply forallb_forall. intros a A. apply Nat.leb_le.
  apply In_nth with (d:=0) in A as (i&_&<-). apply R.
Qed.

Fixpoint least (cut:nat) (xs:list ticket) :=
  match xs with
  | []=>cut
  | x::rest => min (cost x) (least cut rest)
  end.
Lemma least_ok cut xs x : In x xs -> least cut xs<=cost x.
Proof.
  induction xs as [|a xs IH]; [contradiction|].
  intros [<-|I]; simpl;[lia|specialize (IH I);lia].
Qed.

Fixpoint one_side s cut x (ys:list ticket) :=
  match ys with
  | []=>cut
  | y::rest =>
    let here := cost x + cost y in
    let best := if (here <? cut) && pairb s 1 (loads x) (loads y) then here else cut in
    one_side s best x rest
  end.
Fixpoint both s cut (xs ys:list ticket) :=
  match xs with
  | []=>cut
  | x::rest=>both s (one_side s cut x ys) rest ys
  end.
Lemma left_ok s cut x ys :
  one_side s cut x ys <= cut /\
  forall y, In y ys -> fit s (loads x) (loads y) -> one_side s cut x ys <= cost x + cost y.
Proof.
  revert cut. induction ys as [|z ys IH];intro cut; [simpl;split;[lia|contradiction]|].
  cbn [one_side]. remember ((cost x + cost z <? cut) && pairb s 1 (loads x) (loads z)) as b.
  specialize (IH (if b then cost x + cost z else cut)) as [L H]. split.
  - destruct b;[symmetry in Heqb;apply andb_true_iff in Heqb as [E _];apply Nat.ltb_lt in E|];lia.
  - intros y [<-|I] F; [|now apply H].
    rewrite (pairing _ _ _ F), andb_true_r in Heqb.
    destruct b; [lia|symmetry in Heqb;apply Nat.ltb_ge in Heqb;lia].
Qed.
Lemma both_ok s cut xs ys :
  both s cut xs ys<=cut /\ forall x y, In x xs -> In y ys ->
  fit s (loads x) (loads y) -> both s cut xs ys <= cost x + cost y.
Proof.
  revert cut. induction xs as [|z xs IH];intro cut; [simpl;split;[lia|intros;contradiction]|].
  cbn [both]. specialize (IH (one_side s cut z ys)) as [L H].
  destruct (left_ok s cut z ys) as [P Q]. split; [lia|].
  intros x y [<-|I] J F; [specialize (Q y J F);lia|now apply H].
Qed.

(* Precompute the outward and reverse offers at a given position. Cheap
   separate floors rule out most pairs before inspecting the peaks. *)
Record rates := Rate { used_here:nat; outward:list ticket; home:list ticket;
                         first:nat; last:nat }.
Definition quote s cutoff n xs :=
  let out:=choose s xs in let back:=choose (s-1) xs in
  Rate n out back (least cutoff out) (least cutoff back).
Definition pay s visit clean x y :=
  let d := first x + first y in
  let e := last x + last y in
  if (visit<=?S d) && (clean<=?S d+e) then true
  else
    let a:=both s clean (outward x) (outward y) in
    if visit<=?S a then
      if clean<=?S a+e then true
      else clean <=? S a + both (s-1) clean (home x) (home y)
    else false.
Definition good s xs ys t :=
  exists x y, In x xs /\ In y ys /\ cost x+cost y<=t /\
     room s (loads x) /\ room s (loads y) /\ fit s (loads x) (loads y).
Lemma invoice s visit clean n m xs ys t :
  pay s visit clean (quote s clean n xs) (quote s clean m ys)=true ->
  good s xs ys t ->
  visit<=S t /\ forall d, good (s-1) xs ys d -> clean <= S t+d.
Proof.
  intros P (x&y&X&Y&T'&U&V&F).
  pose proof (chosen s xs x X U) as A. pose proof (chosen s ys y Y V) as B.
  pose proof (least_ok clean _ _ A) as L. pose proof (least_ok clean _ _ B) as K.
  pose proof (proj2 (both_ok s clean _ _) x y A B F) as Z.
  unfold pay, quote in P. cbn [first last home outward] in P.
  destruct ((visit <=? _) && _) eqn:H.
  - rewrite andb_true_iff,!Nat.leb_le in H. split;[lia|].
    intros d (u&v&I&J&E&R&S'&_).
    pose proof (least_ok clean _ _ (chosen _ _ _ I R)).
    pose proof (least_ok clean _ _ (chosen _ _ _ J S')). lia.
  - clear H. destruct (visit<=?_) eqn:H'; [|discriminate]. apply Nat.leb_le in H'.
    split; [lia|]. intros d (u&v&I&J&E&R&S'&W).
    pose proof (chosen _ _ _ I R) as C. pose proof (chosen _ _ _ J S') as D.
    pose proof (least_ok clean _ _ C). pose proof (least_ok clean _ _ D).
    pose proof (proj2 (both_ok (s-1) clean _ _) u v C D W).
    match type of P with (if ?b then _ else _) = true => destruct b eqn:H'' end; [apply Nat.leb_le in H''|apply Nat.leb_le in P];lia.
Qed.

Fixpoint listing {A:Type} (g:table A) (f:positive -> A -> list rates) :=
  match g with
  | End => []
  | Node k a b =>
     (match k with None=>[] | Some z=>f xH z end) ++
     listing a (fun i=>f (xO i)) ++ listing b (fun i=>f (xI i))
  end.
Lemma listed {A} (g:table A) f i r x : get g i=Some r ->
  In x (f i r) -> In x (listing g f).
Proof.
  revert i f. induction g as [|k a I b J]; intros i f H M; [discriminate|].
  cbn [listing]. destruct i; cbn [get] in H; apply in_or_app.
  - right. apply in_or_app. right. eapply J; eassumption.
  - right. apply in_or_app. left. eapply I; eassumption.
  - left. now rewrite H.
Qed.
Definition catalogue s cut g (l:sheet) := listing g
  (fun i r => if marked r then match get l i with
      | None=>[] | Some xs=>[quote s cut (used r) xs] end else []).
Definition joint s visit clean g l :=
  let rows:=catalogue s clean g l in
  let buckets:=map (fun n=>filter (fun x=>used_here x =? n) rows) (seq 0 s) in
  forallb (fun x=>forallb (pay s visit clean x)
    (concat (firstn (s-used_here x) buckets))) rows.

Lemma firstn_seq n i m : firstn n (seq i m) = seq i (min n m).
Proof. revert i m. induction n; intros i [|m]; simpl; auto. now rewrite IHn. Qed.
Lemma covered s rows x y : In y rows -> used_here x+used_here y<s ->
  In y (concat (firstn (s-used_here x)
    (map (fun n=>filter (fun a=>used_here a =? n) rows) (seq 0 s)))).
Proof.
  intros H L. rewrite firstn_map. apply in_concat.
  exists (filter (fun a=>used_here a =? used_here y) rows). split.
  - apply in_map_iff. exists (used_here y). split; [reflexivity|].
    rewrite firstn_seq. apply in_seq. lia.
  - apply filter_In;split;[exact H|apply Nat.eqb_refl].
Qed.

Lemma joint_ok s visit clean g l : joint s visit clean g l=true -> meet g l s visit clean.
Proof.
  intros H i j a b t I J A B U (x&y&(xs&X&X')&(ys&Y&Y')&C&F).
  assert (P:In (quote s clean (used a) xs) (catalogue s clean g l)).
  { unfold catalogue. eapply listed;[exact I|]. rewrite A,X. now left. }
  assert (Q:In (quote s clean (used b) ys) (catalogue s clean g l)).
  { unfold catalogue. eapply listed;[exact J|]. rewrite B,Y. now left. }
  unfold joint in H. rewrite forallb_forall in H. specialize (H _ P).
  rewrite forallb_forall in H. specialize (H _ (covered s _ (quote s clean (used a) xs) _ Q U)).
  assert (O:good s xs ys t) by (exists x,y;auto).
  destruct (invoice _ _ _ _ _ _ _ _ H O) as [V D]. split; [assumption|].
  intros d (u&v&(ps&G&K)&(qs&L&M)&R).
  rewrite X in G. rewrite Y in L. inversion G;inversion L;subst.
  apply D. exists u,v. auto.
Qed.
Print Assumptions joint_ok.
