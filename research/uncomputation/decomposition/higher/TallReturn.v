From Coq Require Import Arith List Bool Lia.
Require Import ch22_toll TreeHome TreePrices Projection Layout Track Mixed LongLayout
 Stranded TripCut StepProof Jump Unfold StripLock Double ReturnEnd High TallTrip LastPayment.
Import ListNotations.
Theorem cannot_clear : forall C ms w v, gplay laid 7 [] ms w C -> w<=3 -> 163<=v -> In v C ->
 forall ns D,gplay laid 8 C ns 0 D -> up D.
Proof.
 intros C ms w v P W V I ns D R.
 destruct (lower_image _ _ _ _ _ P [] (NoDup_nil _)) as (a&u&E&G&L&A).
 { intro y. split;[intros []|intros (x&[]&_ )]. }
 destruct (lower_image _ _ _ _ _ R E (gplay_nodup _ _ _ _ _ _ G (NoDup_nil _)) A)
   as (b&z&F&T&Z&B).
 assert (z=0) by lia;subst z.
 assert (J:In v E).
 { apply A;exists v;split;auto. unfold fold.
   rewrite (proj2 (Nat.ltb_ge v 64) ltac:(lia)), (proj2 (Nat.ltb_ge v 100) ltac:(lia));auto. }
 destruct (at64 _ _ _ _ G ltac:(lia) V J b F T) as (y&Y&H).
 apply B in Y as (x&X&U). exists x;split;auto.
 assert (low:forallb (fun q=>fold q<?100) (seq 0 100)=true) by (vm_compute;reflexivity).
 destruct (le_dec 100 x);auto. rewrite forallb_forall in low.
 specialize (low x ltac:(apply in_seq;lia));apply Nat.ltb_lt in low;lia.
Qed.


Theorem no_tall_trip n : 64<=n -> ~tall_round 5 n.
Proof.
 intros lengthN (a&w&C&k&D&v&G&R&M&budget&target&home).
 assert (empty:tidy 5 []) by (split;[constructor|intros x []]).
 destruct (tree_first _ _ _ _ G empty (Nat.le_0_l _) [] (NoDup_nil _) (sameb_refl []))
   as (X&P&I).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ G empty) as good.
 pose proof (LastPennyFloor.segment_end_space _ _ _ _ _ _ G (Nat.le_0_l _)) as size.
 destruct (put_on_board _ _ _ _ _ M good ltac:(rewrite empty_load;lia)
   X (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _))
   ltac:(rewrite strip_empty,app_nil_r;exact I)) as (b&z&Y&Q&Z&J).
 pose proof (FastConstruction.gjoin _ _ _ _ _ _ _ _ _ P Q) as both.
 pose proof (line_length _ _ _ _ _ _ M) as len;rewrite repeat_length in len.
 assert (last:In (100+length v-1) Y).
 { apply J,in_or_app;right. exact (strip_top _ 100 _ target ltac:(intro E;rewrite E in len;simpl in len;lia)). }
 destruct (final_space _ _ _ _ _ _ M good ltac:(rewrite empty_load;lia)) as (clean&room).
 destruct (return_board _ _ home clean ltac:(lia) Y (gplay_nodup _ _ _ _ _ _ both (NoDup_nil _)) J)
  as (xs&U&run&no).
 exact (no (cannot_clear _ _ _ (100+length v-1) both ltac:(lia) ltac:(lia) last xs U run)).
Qed.

Lemma return_floor h w z : 69<=h<=133 -> paid_trip h w z ->
 price h<=w /\ 1<=z /\ price h+2<=w+z.
Proof.
 intros H P. pose proof (both_floors h w z ltac:(lia) P) as F.
 assert (low:price h<=w).
 { destruct P as (C&up&down&R&A&B).
   exact (proj2 (prices_through_133 h ltac:(lia)) up w C A R). }
 destruct (Nat.eq_dec w (price h)) as [->|];[|lia].
 destruct (Nat.eq_dec z 1) as [->|];[|lia].
 exfalso;apply (no_tall_trip (h-5) ltac:(lia));exact (height_five h H P).
Qed.

Theorem tall_return h : 69<=h<=133 ->
 paid_trip h (price h) 2 /\
 forall w z, paid_trip h w z -> price h<=w /\ 1<=z /\ price h+2<=w+z.
Proof.
 intro H. split;[|intros;apply return_floor;auto].
 destruct (realize h _ _ (six_tour h ltac:(lia))) as (w&z&P&W&Z).
 pose proof (return_floor h w z H P).
 rewrite <- (high_price h ltac:(lia)) in W.
 replace (price h) with w by lia. replace 2 with z by lia;exact P.
Qed.
Print Assumptions tall_return.
