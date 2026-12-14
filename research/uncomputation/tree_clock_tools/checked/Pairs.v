(* Keep both tickets on their original card before comparing prices.
   The outside branch sees the count and the two clipped words. *)
From Coq Require Import List Arith Lia PArith.
Require Import Fold Crossing Ranks.

Record pair := Pair { out_ticket:ticket; return_ticket:ticket }.
Definition price a := cost (out_ticket a)+cost (return_ticket a).
Definition way a := loads (out_ticket a).
Definition back a := loads (return_ticket a).
Definition size a := length (way a).
Definition available (g:graph) l s k a :=
  exists i r, get g i=Some r /\ marked r=true /\ used r=size a /\
    offers l i (out_ticket a) /\ offers l i (return_ticket a) /\
    length (back a)=size a /\ room s (way a) /\ room (s-1) (back a) /\
    discounted k (way a) /\ discounted k (back a).
Definition paired s a b :=
  S (size a+size b)<=s /\ fit s (way a) (way b) /\ fit (s-1) (back a) (back b).
Definition same s k a b :=
  size a=size b /\ (forall i, i<k -> excess s k (way a) i=excess s k (way b) i) /\
  (forall i, i<k -> excess (s-1) k (back a) i=excess (s-1) k (back b) i).

Lemma exchange_test s k a b c :
 k<=s -> length a+length c<=s -> length b+length c<=s ->
 discounted k a -> discounted k b -> discounted k c ->
 (forall i, i<k -> excess s k a i=excess s k b i) ->
 fit s a c -> fit s b c.
Proof.
 intros K A B P Q R E. rewrite (compress _ _ _ _ K A P R),(compress _ _ _ _ K B Q R).
 intros F i j I J. rewrite <- E by auto. apply F;auto.
Qed.

Lemma swap_pair s a b : paired s a b -> paired s b a.
Proof. intros (A&B&C);split;[lia|split;now apply flip]. Qed.

Theorem swap_price g l s k a a' b :
 k<s -> available g l s k a -> available g l s k a' -> available g l s k b ->
 same s k a a' -> paired s a b -> paired s a' b.
Proof.
 intros K (_&_&_&_&_&_&_&L&_&_&P&Q) (_&_&_&_&_&_&_&L'&_&_&P'&Q')
          (_&_&_&_&_&_&_&M&_&_&U&V) (E&H&I) (F&A&B).
 unfold size in *. split;[unfold size;lia|]. split.
 - eapply exchange_test;[| | |exact P|exact P'|exact U|exact H|exact A];lia.
 - eapply exchange_test;[| | |exact Q|exact Q'|exact V|exact I|exact B];lia.
Qed.

Theorem keep_cheapest g l s k (keep:pair->Prop) bound :
 k<s ->
 (forall a, available g l s k a -> exists b,
   available g l s k b /\ keep b /\ same s k a b /\ price b<=price a) ->
 (forall a b, keep a -> keep b -> paired s a b -> bound<=S(price a+price b)) ->
 forall a b, available g l s k a -> available g l s k b ->
 paired s a b -> bound<=S(price a+price b).
Proof.
 intros K C H a b A B P.
 destruct (C a A) as (x&X&U&E&D). destruct (C b B) as (y&Y&V&F&G).
 pose proof (swap_price _ _ _ _ _ _ _ K A X B E P) as T.
 pose proof (swap_price _ _ _ _ _ _ _ K B Y X F (swap_pair _ _ _ T)) as R.
 specialize (H _ _ U V (swap_pair _ _ _ R));lia.
Qed.
Print Assumptions swap_price.
Print Assumptions keep_cheapest.

Lemma matched_card g l s k i r x z :
 ready g l -> (forall i t, offers l i t -> discounted k (loads t)) ->
 get g i=Some r -> marked r=true ->
 offers l i x -> offers l i z -> room s (loads x) -> room (s-1) (loads z) ->
 available g l s k (Pair x z) /\ size (Pair x z)=used r.
Proof.
 intros [_ R] D G M X Z L U. destruct (R _ _ G) as [_ [A _]].
 split;[|apply A;exact X].
 exists i,r. unfold size,way,back;simpl. rewrite (A _ X).
 repeat split;auto. all: apply D with (i:=i);assumption.
Qed.

(* The compressed check supplies the clean component of last_root.
   The visit lower bound is zero and conveys no timing information. *)
Theorem compressed_meet g l s k (keep:pair->Prop) bound :
 k<s -> ready g l -> (forall i t, offers l i t -> discounted k (loads t)) ->
 (forall a, available g l s k a -> exists b,
   available g l s k b /\ keep b /\ same s k a b /\ price b<=price a) ->
 (forall a b, keep a -> keep b -> paired s a b -> bound<=S(price a+price b)) ->
 meet g l s 0 bound.
Proof.
 intros K R D C H i j a b t I J M N U (x&y&X&Y&T&L&P&F).
 split;[lia|]. intros d (z&w&Z&W&A&B&E&G).
 destruct (matched_card _ _ _ _ _ _ _ _ R D I M X Z L B) as [Q O].
 destruct (matched_card _ _ _ _ _ _ _ _ R D J N Y W P E) as [V S'].
 assert (Pa:paired s (Pair x z) (Pair y w)).
 { split;[lia|split;auto]. }
 pose proof (keep_cheapest _ _ _ _ _ _ K C H _ _ Q V Pa) as Bnd.
 unfold price in Bnd;simpl in Bnd;lia.
Qed.
Print Assumptions compressed_meet.
