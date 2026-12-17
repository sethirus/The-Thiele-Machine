(* The visit in part (iii) of the least-room tree theorem.
   Use the same moves, clocks, referee and threshold convention as part (i). *)
From Coq Require Import Arith Lia PArith List Bool.
Require Import ch22_tree_walk.
Import ListNotations TreeWalk.
Module VisitPrefix.

Lemma climb_power q : climb (2^q) = 3^q.
Proof.
 induction q as [|q IH]; [reflexivity|].
 assert (P:0 < 2^q) by (pose proof (Nat.pow_nonzero 2 q ltac:(lia)); lia).
 rewrite climb_split by (rewrite Nat.pow_succ_r'; lia).
 assert (L:Nat.log2 (2^S q-1) = q).
 { apply Nat.log2_unique; [lia|]; rewrite Nat.pow_succ_r'; lia. }
 rewrite L. replace (2^S q - 2^q) with (2^q) by (rewrite Nat.pow_succ_r'; lia).
 rewrite IH,Nat.pow_succ_r'; lia.
Qed.

(* With q places, if n reaches the highest available power of two,
   walk that many nodes cleanly. Keep its last penny and continue.
   Otherwise make the same trip with one fewer place. *)
Fixpoint approach (q n:nat) (v:positive) : list positive :=
 match q with
 | 0 => []
 | S j =>
   if n <? 2^j then approach j n v else
   strip (rs v (n - 2^j)) (2^j) ++ approach j (n - 2^j) v
 end.

(* Peel off the highest remaining one. Each successive exponent is smaller. *)
Inductive ones : nat -> nat -> Prop :=
| no_ones : ones 0 0
| high_one j n b : n < 2^j -> ones n b -> ones (2^j+n) (S b).

Theorem approach_ok H : forall q n v room f c,
 n < 2^q -> Pos.size_nat v + n <= S H ->
 f (rs v n) = true ->
 (forall i, i < n -> f (xO (rs v i)) = true) ->
 (forall i, i < n -> f (rs v i) = false) ->
 c+q <= room ->
 exists g b, play H room f c (approach q n v) = Some (g,b) /\
   g v = true /\ c <= b /\ b <= c+q /\ (b=c+q <-> S n=2^q) /\
   2*length (approach q n v) < 3^q /\ ones n (b-c).
Proof.
 induction q as [|q IH]; intros n v room f c U Sz On Left Off Fit.
 - change (n<1) in U. replace n with 0 in * by lia.
   exists f,c. cbn [approach play rs] in *. repeat split; auto; try lia. replace (c-c) with 0 by lia. constructor.
 - rewrite Nat.pow_succ_r' in U. cbn [approach].
   destruct (n <? 2^q) eqn:E.
   + apply Nat.ltb_lt in E.
     destruct (IH n v room f c E Sz On Left Off ltac:(lia))
       as (g & b & Walk & Hit & Start & Bound & _ & Time & Count).
     exists g,b. rewrite !Nat.pow_succ_r'. repeat split; auto; lia.
   + apply Nat.ltb_ge in E.
     set (a:=2^q) in *.
     assert (P:0<a) by (unfold a; pose proof (Nat.pow_nonzero 2 q ltac:(lia)); lia).
     assert (Base:f (rs (rs v (n-a)) a) = true).
     { rewrite rs_add. replace (a+(n-a)) with n by lia. exact On. }
     assert (low:(forall i, i<a -> f (xO (rs (rs v (n-a)) i))=true)).
     { intros i L. rewrite rs_add. apply Left; lia. }
     assert (free:forall i, i<a -> f (rs (rs v (n-a)) i)=false).
     { intros i L. rewrite rs_add. apply Off; lia. }
     destruct (proj1 (strip_ok H a q a (rs v (n-a)) ltac:(lia) (le_n _)
       ltac:(rewrite size_rs;lia) room f c Base low free ltac:(lia)))
       as (r & W & Eq).
     assert (R:r (rs v (n-a))=true).
     { rewrite Eq, flip_at, Off by lia. reflexivity. }
     assert (L:forall i, i<n-a -> r (xO (rs v i))=true).
     { intros i B. rewrite Eq,flip_off by apply xO_rs. apply Left; lia. }
     assert (O:forall i, i<n-a -> r (rs v i)=false).
     { intros i B. rewrite Eq,flip_off; [apply Off;lia|].
       intro X. apply rs_inj in X; lia. }
     destruct (IH (n-a) v room r (S c) ltac:(lia) ltac:(lia) R L O ltac:(lia))
       as (g & b & Walk & Hit & Start & Bound & Full & Time & Count).
     exists g,b. unfold strip. rewrite (play_app_some _ _ _ _ _ _ _ _ W).
     rewrite app_length, strip_length by lia.
     unfold a in *. rewrite climb_power,!Nat.pow_succ_r'.
     repeat split; auto; try lia.
     replace (b-c) with (S (b-S c)) by lia.
     replace n with (2^q+(n-2^q)) by lia.
     apply high_one; auto; lia.
Qed.

Definition stock h := h + jumps (S h).
Definition visit h :=
 let k := foot (S h) in
 let n := h-k in
 let q := Nat.log2_up (S n) in
 down clean 1%positive n h ++ approach q n 1%positive.

Lemma clock_lower h : 3 ^ h <= clock h.
Proof.
 induction h; [reflexivity|].
 rewrite clock_S,Nat.pow_succ_r'. destruct (changes h);lia.
Qed.

Lemma down_clock e j v : length (down clean v e j) = dsum e j.
Proof.
 eapply down_length with (top:=S j); try lia.
 intros. unfold clean. apply clean_length. lia.
Qed.

Theorem visit_room_and_time h :
 exists g b, play h (stock h) empty 0 (visit h) = Some (g,b) /\
   g 1%positive = true /\ b <= stock h /\
   (b = stock h <-> S h = threshold (jumps (S h))) /\
   2 * length (visit h) < clock (S h) /\
   let n := h-foot (S h) in
   exists digits, ones n digits /\ b = n + 1 + digits /\
      2 * (length (visit h) - dsum n h) < 3^Nat.log2_up (S n).
Proof.
 destruct (foot_facts (S h) ltac:(lia)) as (J & Lo & Fits & Jk & _).
 unfold stock,visit.
 set (d:=jumps (S h)) in *.
 set (k:=foot (S h)) in *.
 set (n:=h-k).
 set (q:=Nat.log2_up (S n)).
 assert (A:n < 2^q).
 { change (S n <= 2^q). apply Nat.log2_up_le_pow2; [lia|apply le_n]. }
 assert (L:forall i, i<n -> 0+i+rho (h-1-i)<=h+d).
 { intros i I. unfold rho. pose proof (jumps_mono (h-1-i) (S h) ltac:(lia)).
   unfold d. lia. }
 assert (R:0+n+rho (h-n)<=h+d).
 { unfold rho. replace (h-n) with k by lia. lia. }
 destruct (proj1 (down_ok h clean (S h) (fun i u _ Sz => clean_walk_ok h i u Sz)
    n h 1%positive ltac:(lia) ltac:(lia) ltac:(lia) eq_refl
    (h+d) empty 0 (fun _ _ => eq_refl) L R)) as (f & Walk & Board).
 assert (On:f (rs 1%positive n) = true).
 { rewrite Board,dset_foot. reflexivity. }
 assert (Left:forall i,i<n -> f (xO (rs 1%positive i))=true).
 { intros i B. rewrite Board,dset_left by lia. reflexivity. }
 assert (Off:forall i,i<n -> f (rs 1%positive i)=false).
 { intros i B. rewrite Board,dset_edge by lia. reflexivity. }
 assert (Q:q<=h /\ q<=k+(d-1)).
 { unfold q. split; apply Nat.log2_up_le_pow2; try lia.
   assert (B:h<2^h) by (apply Nat.pow_gt_lin_r;lia). lia. }
 destruct (approach_ok h q n 1%positive (h+d) f (0+n+1) A
    ltac:(change (1+n<=S h);lia) On Left Off ltac:(lia))
    as (g & b & End & Hit & Start & Bound & Full & Time & Count).
 exists g,b. rewrite (play_app_some _ _ _ _ _ _ _ _ Walk).
 split; [exact End|]. split; [exact Hit|]. split; [lia|]. split.
 - assert (Top:threshold d = k+2^(k+(d-1))).
   { unfold k,foot. fold d. replace d with (S (d-1)) at 1 by lia. reflexivity. }
   rewrite Top. split.
   + intros E. replace (k+(d-1)) with q by lia. lia.
   + intros E. assert (M:S n=2^(k+(d-1))) by lia.
     unfold q in *. rewrite M,Nat.log2_up_pow2 in Full by lia. lia.
 - split.
   + pose proof (Nat.pow_le_mono_r 3 q h ltac:(lia) ltac:(lia)).
   pose proof (clock_lower h).
   rewrite app_length,down_clock,clock_is_page_sum by lia.
   fold k. replace (S h - k) with (S n) by lia. cbn [dsum].
   replace (S h-1) with h by lia. lia.
   + exists (b-(0+n+1)). fold n. rewrite app_length,down_clock. fold q.
     repeat split; auto;lia.
Qed.
End VisitPrefix.
Print Assumptions VisitPrefix.visit_room_and_time.

(* Replay the numbered moves independently of the clock proof. *)
Definition visit_report (h : nat) :=
 let w := VisitPrefix.visit h in
 match play h (VisitPrefix.stock h) empty 0 w with
 | Some (g, c) => (g 1%positive, length w, c)
 | None => (false,0,0)
 end.
Example visit_through_six :
 map visit_report (seq 0 7) =
 [(true,1,1);(true,5,1);(true,11,3);(true,34,4);
  (true,100,6);(true,599,1);(true,1199,3)].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions visit_through_six.

(* Charge root instructions on a separate certification meter. A
   successful visit sets a permanent bit, even if the root later lifts.
   This meter is neither elapsed moves nor the game's paid erasures. *)
Require Import UniversalCertificationCost.
Module VisitMeter.
Definition state := (option (board*nat) * bool)%type.
Definition step h s (a:state) (v:positive) : state :=
 let after := match fst a with
              | None => None
              | Some (f,b) => play h s f b [v]
              end in
 (after, snd a || match after with
                   | None => false
                   | Some _ => Pos.eqb v 1%positive
                   end).
Definition price (v:positive) := if Pos.eqb v 1%positive then 1 else 0.
Lemma toll h s (a:state) v : snd a=false -> snd (step h s a v)=true -> price v>=1.
Proof.
 unfold step,price. cbn [snd]. intros E. rewrite E. destruct (Pos.eqb v 1%positive);
 [lia|destruct (fst a) as [[f b]|];[destruct (play h s f b [v])|];discriminate].
Qed.
Definition meter h s := mk_cert_system state positive (step h s) price snd (toll h s).

Lemma follows h s w f b flag g c :
 play h s f b w=Some (g,c) -> (f 1%positive=true -> flag=true) ->
 exists seen,cs_run (meter h s) w (Some (f,b),flag)=(Some (g,c),seen) /\
   (g 1%positive=true -> seen=true) /\ (flag=true -> seen=true).
Proof.
 induction w as [|v w IH] in f,b,flag|-*;cbn [play];intros P R.
 - inversion P;subst. exists flag;auto.
 - destruct (ready h f v && (f v || (b <? s))) eqn:E;[|discriminate].
   change (exists seen:bool,cs_run (meter h s) w (step h s (Some (f,b),flag) v)=(Some (g,c),seen) /\ (g 1%positive=true -> seen=true) /\ (flag=true -> seen=true)).
   unfold step;cbn [fst snd play];rewrite E.
   assert (Y:flip f v 1%positive=true -> flag || Pos.eqb v 1%positive=true).
   { destruct (Pos.eq_dec 1%positive v) as [<-|N].
     - destruct flag;reflexivity.
     - rewrite flip_off by exact N. intros A;rewrite (R A);reflexivity. }
   destruct (IH _ _ _ P Y) as (seen&G&K&L).
   exists seen;repeat split;auto. intros U;apply L;rewrite U;reflexivity.
Qed.

Theorem visit_cost h :
 let m:=meter h (VisitPrefix.stock h) in
 cs_total_cost m (VisitPrefix.visit h)>=1.
Proof.
 intro m. destruct (VisitPrefix.visit_room_and_time h) as (g&b&P&R&_).
 destruct (follows _ _ _ _ _ false _ _ P ltac:(discriminate)) as (v&E&T&_).
 apply (universal_nfi_any_substrate m _ (Some (empty,0),false));[reflexivity|].
 unfold m;rewrite E;exact (T R).
Qed.
End VisitMeter.
Print Assumptions VisitMeter.visit_cost.
