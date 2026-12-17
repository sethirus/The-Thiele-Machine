(* Greedy cuts for a complete tree, at full speed only.
   s counts sites and r counts allowed leaves of the final group.
   An uncut leaf uses no mark. A single paid root uses one leaf. *)
From Coq Require Import List Arith Lia.
Require Import CutPrice.
Import ListNotations.
Module Greedy.
Definition leaves s := (s+1)/2.
Lemma halves s : 2*leaves s <= s+1 /\ s+1 < 2*leaves s+2.
Proof.
 unfold leaves. pose proof (Nat.div_mod (s+1) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (s+1) 2 ltac:(lia));lia.
Qed.
Lemma more s t : s<=t -> leaves s<=leaves t.
Proof. pose proof (halves s);pose proof (halves t);lia. Qed.

Definition split (q:nat->nat->nat) h s r :=
 if 2^h <=? r then 0 else q s 1 + q (s-1) (r-1).
Fixpoint offer h : nat -> nat -> nat :=
 match h with
 | 0 => fun _ _ => 0
 | S j => fun s r =>
   let p := 1 + split (offer j) (S j) s (leaves s) in
   if r <=? 1 then p else Nat.min p (split (offer j) (S j) s r)
 end.
Definition fee h s := offer h s 1.
Definition cost h s r :=
 match h with 0 => 0 | S j => split (offer j) (S j) s r end.
Lemma paid j s : fee (S j) s = 1 + cost (S j) s (leaves s).
Proof. reflexivity. Qed.
Lemma quote j s r : 1<r -> offer (S j) s r =
 Nat.min (fee (S j) s) (cost (S j) s r).
Proof. intro B. cbn [offer]. rewrite (proj2 (Nat.leb_gt r 1) B);reflexivity. Qed.

Definition falls (q:nat->nat->nat) :=
 forall s t r u,s<=t -> r<=u -> q t u <= q s r.
Lemma falls_step q h : falls q -> falls (split q h).
Proof.
 unfold falls,split. intros H s t r u A B.
 pose proof (H s t 1 1 A ltac:(lia)).
 pose proof (H (s-1) (t-1) (r-1) (u-1) ltac:(lia) ltac:(lia)).
 destruct (2^h <=? r) eqn:E, (2^h <=? u) eqn:F;try lia. apply Nat.leb_le in E;apply Nat.leb_gt in F;lia.
Qed.
Lemma declines h : falls (offer h).
Proof.
 induction h as [|h IH];[unfold falls;simpl;auto|].
 intros s t r u A B. pose proof (falls_step _ (S h) IH) as H.
 pose proof (H s t _ _ A (more s t A)).
 pose proof (H s t r u A B).
 cbn [offer]. destruct (r <=? 1) eqn:E, (u <=? 1) eqn:F;
 apply Nat.leb_le in E || apply Nat.leb_gt in E;
 apply Nat.leb_le in F || apply Nat.leb_gt in F;lia.
Qed.
Lemma cheaper h s t : s<=t -> fee h t <= fee h s.
Proof. intro B;apply declines;auto. Qed.
Lemma prices h : falls (cost h).
Proof. destruct h;[unfold falls;simpl;auto|apply falls_step,declines]. Qed.
Lemma fits h s r : 2^h<=r -> cost h s r=0.
Proof.
 destruct h;[reflexivity|]. intro H;cbn [cost]. unfold split.
 rewrite (proj2 (Nat.leb_le _ _) H);auto.
Qed.
Lemma out j s r : r<2^(S j) ->
 cost (S j) s r=fee j s+offer j (s-1) (r-1).
Proof.
 intro H;cbn [cost]. unfold split. rewrite (proj2 (Nat.leb_gt _ _) H);auto.
Qed.

Lemma row_upper j s : 4<=s ->
 fee (S j) s <= 1+fee j s+fee j (s-1).
Proof.
 intro A. rewrite paid. pose proof (halves s) as HS.
 destruct (le_gt_dec (2^S j) (leaves s)) as [H|H].
 - rewrite fits by auto; lia.
 - rewrite out by auto. unfold fee. pose proof
   (declines j (s-1) (s-1) 1 (leaves s-1) ltac:(lia) ltac:(lia));lia.
Qed.

Lemma row_lower j s : leaves s<2^S j ->
 fee j s + fee j (s-1) <= fee (S j) s.
Proof.
 intro A. rewrite paid,out by auto. destruct j as [|j];[cbn [fee offer];lia|].
 pose proof (halves s) as HS. pose proof (halves (s-1)).
 pose proof (prices (S j) (s-1) (s-1) (leaves s-1) (leaves (s-1))
   ltac:(lia) ltac:(lia)).
 destruct (le_gt_dec (leaves s-1) 1) as [L|L].
 - unfold fee. pose proof (declines (S j) (s-1) (s-1) _ _ ltac:(lia) L);lia.
 - rewrite quote by auto. rewrite (paid j (s-1)). lia.
Qed.

Lemma row_skip j s : 5<=s ->
 fee (S (S j)) s <= fee (S j) s + fee (S j) (s-2).
Proof.
 intro A. rewrite (paid (S j)). pose proof (halves s) as HS. pose proof (halves (s-2)) as HT.
 destruct (le_gt_dec (2^S (S j)) (leaves s)) as [H|H].
 - rewrite fits by auto;rewrite (paid j s);lia.
 - rewrite out by auto. rewrite quote by lia. rewrite (paid j (s-2)).
   pose proof (prices (S j) (s-2) (s-1) (leaves (s-2)) (leaves s-1)
    ltac:(lia) ltac:(lia));lia.
Qed.

Lemma shift j s : 4<=s ->
 fee (S j) s + fee (S (S j)) (S s) <= fee (S j) (S s) + fee (S (S j)) s.
Proof.
 intro A. destruct (le_gt_dec (2^S (S j)) (leaves s)) as [H|H].
 - assert (H1:2^(S j)<=leaves s) by (rewrite Nat.pow_succ_r in H by lia;lia).
   rewrite (paid j s),(paid j (S s)), (fits _ _ _ H1).
   rewrite (fits _ (S s) (leaves (S s))) by (eapply Nat.le_trans;[exact H1|apply more;lia]).
   pose proof (cheaper (S (S j)) s (S s) ltac:(lia));lia.
 - pose proof (row_skip j (S s) ltac:(lia)).
   replace (S s-2) with (s-1) in * by lia. pose proof (row_lower _ _ H);lia.
Qed.
Lemma swap i j s : 0<i -> i<=j -> 4<=s ->
 fee j (S s)+fee i s <= fee i (S s)+fee j s.
Proof.
 intros A B C. induction B as [|j L IH];[lia|].
 destruct j as [|j];[lia|]. pose proof (shift j s C);lia.
Qed.
Fixpoint mass (l:list nat) :=
 match l with [] => 0 | j::xs => 2^j+mass xs end.
Fixpoint bill s l :=
 match l with [] => 0 | j::xs => fee j s + bill (s-1) xs end.
Fixpoint ready h s l : Prop :=
 match l with [] => True | j::xs =>
   0<j /\ j<=h /\ j+2<=s /\ ready h (s-1) xs end.
Fixpoint down h l : Prop :=
 match l with [] => True | j::xs => j<=h /\ down j xs end.

Lemma promote h s t l : ready h s l -> s<=t ->
 ready h t l /\ bill t l<=bill s l.
Proof.
 induction l as [|j l IH] in s,t|-*;[cbn;auto|].
 cbn [ready bill]. intros (A&B&C&D) E.
 specialize (IH (s-1) (t-1) D ltac:(lia)). pose proof (cheaper j _ _ E).
 intuition lia.
Qed.
Lemma include_sorted h k s l : ready k s l -> down h l -> ready h s l.
Proof.
 induction l as [|j l IH] in h,s|-*;[cbn;auto|].
 cbn [ready down]. intros (A&B&C&D) [E F]. repeat split;auto.
 apply IH;[exact D|]. destruct l;[exact I|cbn [down] in *;intuition lia].
Qed.
Lemma insert h s i l : ready h s (i::l) -> down h l ->
 exists m, ready h s m /\ down h m /\ length m=S (length l)
  /\ mass m=mass (i::l) /\ bill s m<=bill s (i::l).
Proof.
 induction l as [|j l IH] in s,h|-*;intros P Q.
 - exists [i]. cbn [ready down] in *;intuition.
 - destruct (le_gt_dec j i) as [L|L].
   + exists (i::j::l). cbn [ready down] in *;intuition.
   + cbn [ready down] in P,Q. destruct P as (A&B&C&D&E&F&G). destruct Q as [J W].
     assert (V:ready j (s-1) (i::l)).
     { cbn [ready]. repeat split;try lia. eapply include_sorted;eauto. }
     destruct (IH j (s-1) V W) as (m&P&K&N&M&R).
     exists (j::m). cbn [ready down length bill mass] in *.
     pose proof (swap i j (s-1) A ltac:(lia) ltac:(lia)).
     replace (S (s-1)) with s in * by lia.
     assert (ready h (s-1) m).
     { eapply include_sorted;[exact P|]. destruct m;cbn [down] in *;intuition lia. }
     intuition lia.
Qed.

Lemma order h s l : ready h s l ->
 exists m, ready h s m /\ down h m /\ length m=length l
  /\ mass m=mass l /\ bill s m<=bill s l.
Proof.
 induction l as [|i l IH] in s|-*;[exists [];cbn;auto|].
 intros (A&B&C&D). destruct (IH (s-1) D) as (m&P&K&N&M&R).
 destruct (insert h s i m ltac:(cbn [ready];tauto) K) as (z&G&H&I&J&L).
 exists z;cbn [length mass bill] in *;intuition lia.
Qed.
Lemma combine_large j s : 0<j -> 2^S j<s ->
 fee (S j) s <= fee j s + fee j (s-1).
Proof.
 intros A B. destruct j as [|j];[lia|]. pose proof (halves s) as HS.
 pose proof (halves (s-1)) as HT.
 rewrite (paid (S j)).
 destruct (le_gt_dec (2^S (S j)) (leaves s)) as [H|H].
 - rewrite fits by auto;rewrite (paid j s);lia.
 - rewrite out by auto. rewrite quote by (pose proof (Nat.pow_nonzero 2 j ltac:(lia));
       repeat rewrite Nat.pow_succ_r in B by lia;lia).
   rewrite (fits (S j) (s-1) (leaves s-1)) by (rewrite Nat.pow_succ_r in B by lia;lia). rewrite (paid j (s-1));lia.
Qed.

Fixpoint tight s l : Prop :=
 match l with [] => True | i::xs =>
 (match xs with [] => True | j::ys => i=j ->
    s<=2^S i /\ match ys with [] => True | k::_ => k<>j end end)
 /\ tight (s-1) xs end.
Lemma check_tight s l : {tight s l}+{~tight s l}.
Proof.
 induction l as [|i l IH] in s|-*;[left;exact I|].
 cbn [tight]. destruct (IH (s-1)) as [T|T];[|right;tauto].
 destruct l as [|j l];[left;auto|]. destruct (Nat.eq_dec i j) as [->|D];[|left;tauto].
 destruct (le_gt_dec s (2^S j));[|right;intuition lia].
 destruct l as [|k l];[left;auto|]. destruct (Nat.eq_dec k j);[right|left];tauto.
Qed.

Lemma shorten h s l : ready h s l -> Forall (fun j=>j<h) l -> ~tight s l ->
 exists m,ready h s m /\ length m<length l /\ mass m=mass l /\ bill s m<=bill s l.
Proof.
 induction l as [|i l IH] in s|-*;[cbn;tauto|].
 intros (A&B&C&D) E F. inversion E;subst.
 destruct (check_tight (s-1) l) as [T|T].
 - destruct l as [|j l];[cbn [tight] in F;tauto|].
   cbn [ready] in D. destruct D as (G&J&K&P).
   assert (i=j) by (destruct (Nat.eq_dec i j);cbn [tight] in F,T;tauto). subst j.
   destruct (promote h (s-1-1) (s-1) l P ltac:(lia)) as [U V].
   exists (S i::l). cbn [ready length mass bill].
   rewrite Nat.pow_succ_r by lia.
   repeat split;try lia;try assumption.
   destruct (le_gt_dec s (2^S i)) as [L|L].
   + destruct l as [|j l];[cbn [tight] in *;tauto|].
     assert (j=i) by (destruct (Nat.eq_dec j i);cbn [tight] in F,T;tauto);subst j.
     destruct P as (_&_&M&N).
     pose proof (proj2 (promote h (s-1-1-1) (s-1-1) l N ltac:(lia))).
     destruct i as [|i];[lia|]. pose proof (row_skip i s ltac:(lia)).
     cbn [bill]. replace (s-1-1) with (s-2) in * by lia;lia.
   + pose proof (combine_large i s A L);lia.
 - destruct (IH (s-1) D ltac:(assumption) T) as (m&P&K&L&R).
   exists (i::m);cbn [length mass ready bill];intuition lia.
Qed.

Lemma smaller h l : down h l -> Forall (fun j=>j<=h) l.
Proof.
 induction l as [|j l IH] in h|-*;[constructor|].
 intros [B D];constructor;[auto|]. specialize (IH j D).
 eapply Forall_impl;[|exact IH]. cbn;intros;lia.
Qed.

Lemma lower_cap h l : down (S h) l -> ~In (S h) l -> down h l.
Proof. destruct l;cbn [down In];intuition lia. Qed.
Lemma strict_cap h l : down h l -> ~In h l -> Forall (fun j=>j<h) l.
Proof.
 intros D E. apply Forall_forall;intros j J.
 pose proof (proj1 (Forall_forall _ _) (smaller _ _ D) j J) as H;change (j<=h) in H;destruct (Nat.eq_dec j h);[subst;contradiction|lia].
Qed.

(* Counting binary intervals. A repeated cut of width w leaves under
   w ordinary leaves. The remaining mass is a multiple of 2w. *)
Lemma packed j l z s n :
 down j l -> tight s l -> 2*(length l+z)<=s+1 ->
 mass l+z=n*2^(S j) -> mass l <= 2^(S j).
Proof.
 induction j as [|j IH] in l,s,n|-*;intros D T B M.
 - destruct l as [|a [|b [|c l]]];cbn [down tight mass] in *;
    try (assert (a=0) by lia;subst a);try (assert (b=0) by lia;subst b);
    cbn [Nat.pow] in *;intuition lia.
 - destruct l as [|a l];[cbn [mass];lia|].
   destruct D as [A D].
   rewrite Nat.pow_succ_r in M|-* by lia.
   destruct (Nat.eq_dec a (S j)) as [->|N].
   + cbn [mass] in M|-*. destruct T as [T V].
     assert (X:0<n).
     { destruct n;[pose proof (Nat.pow_nonzero 2 (S j) ltac:(lia));lia|lia]. }
     destruct l as [|b l];[cbn [mass];lia|].
     destruct (Nat.eq_dec b (S j)) as [->|N].
     * destruct (T eq_refl) as [P Q]. destruct V as [_ V]. destruct D as [_ D].
       cbn [length] in B. cbn [mass] in M|-*.
       assert (R:down j l).
       { destruct l;cbn [down] in *;intuition lia. }
       assert (Y:mass l+z=(2*(n-1))*2^S j) by nia.
       specialize (IH l (s-1-1) _ R V ltac:(lia) Y).
       rewrite Nat.pow_succ_r in P by lia.
       assert (n=1) by nia;subst; nia.
     * assert (R:down j (b::l)) by (cbn [down] in *;intuition lia).
       assert (Y:mass (b::l)+z=(2*n-1)*2^S j) by nia.
       cbn [length] in B. specialize (IH _ (s-1) _ R V ltac:(cbn [length];lia) Y).
       lia.
   + assert (R:down j (a::l)) by (cbn [down];intuition lia).
     assert (Y:mass (a::l)+z=(2*n)*2^S j) by nia.
     specialize (IH _ s _ R T B Y);lia.
Qed.

Lemma not_in_head j l : down j l -> In j l -> exists t,l=j::t.
Proof.
 destruct l as [|k l];[cbn;tauto|].
 intros [K D] [->|L];[eauto|].
 pose proof (proj1 (Forall_forall _ _) (smaller _ _ D) j L) as H.
 change (j<=k) in H. replace k with j by lia;eauto.
Qed.

Lemma first j l z s : 0<j -> ready j s l -> 2*(length l+z)<=s+1 ->
 mass l+z=2^S j -> z<2^j ->
 exists t, ready j s (j::t) /\ length (j::t)<=length l /\
  mass (j::t)=mass l /\ bill s (j::t)<=bill s l.
Proof.
 remember (length l) as n eqn:E. revert l E;induction n as [n IH] using lt_wf_ind;intros l E.
 intros A P B M Z. destruct (order _ _ _ P) as (u&V&D&U&X&Y).
 destruct (in_dec Nat.eq_dec j u) as [H|H].
 - destruct (not_in_head _ _ D H) as [t ->]. exists t;intuition lia.
 - destruct (check_tight s u) as [T|T].
   + destruct j as [|j];[lia|]. pose proof (lower_cap _ _ D H) as R.
     pose proof (packed j u z s 2 R T ltac:(lia)
       ltac:(rewrite Nat.pow_succ_r in M by lia;lia)).
     rewrite Nat.pow_succ_r in M by lia;lia.
   + destruct (shorten _ _ _ V (strict_cap _ _ D H) T) as (v&P'&K&L&C).
     destruct (IH (length v) ltac:(lia) v eq_refl A P' ltac:(lia) ltac:(lia) Z)
       as (t&F&I&J&G). exists t;intuition lia.
Qed.

Definition floor_at h := forall s r l z, ready h s l -> length l+z<=r ->
 2*r<=s+1 -> mass l+z=2^h -> offer h s r <= bill s l.

Lemma proper j s r l z : floor_at j -> ready j s l -> length l+z<=r ->
 2*r<=s+1 -> mass l+z=2^S j -> cost (S j) s r<=bill s l.
Proof.
 intros IH P B C M. destruct (le_gt_dec (2^S j) r) as [H|H].
 { rewrite fits by auto;lia. }
 assert (A:0<j /\ 0<length l).
 { destruct l as [|i l];[cbn [mass] in M;lia|].
   destruct P as (I&J&K&D);cbn [length];lia. }
 rewrite out by auto.
 destruct (le_gt_dec (2^j) z) as [Z|Z].
 - destruct j as [|j];[lia|].
   pose proof (halves s). pose proof (Nat.pow_nonzero 2 j ltac:(lia)).
   rewrite (paid j s),fits by lia.
   rewrite quote by (rewrite Nat.pow_succ_r in Z by lia;lia).
   rewrite (fits (S j) (s-1) (r-1)) by lia.
   destruct l as [|[|i] l];[cbn in A;lia|cbn [ready] in P;lia|].
   cbn [bill];rewrite (paid i s);lia.
 - destruct (first j l z s (proj1 A) P ltac:(lia) M Z) as (t&V&K&X&Y).
   destruct V as (_&_&G&V).
   cbn [mass length bill] in K,X,Y. rewrite Nat.pow_succ_r in M by lia.
   pose proof (IH (s-1) (r-1) t z V ltac:(lia) ltac:(lia) ltac:(lia)).
   lia.
Qed.

Lemma all_floors h : floor_at h.
Proof.
 induction h as [|j IH];[intros s r l z _ _ _ _;cbn [offer];lia|].
 intros s r l z P B C M.
 destruct (order _ _ _ P) as (u&V&D&U&X&Y).
 destruct (in_dec Nat.eq_dec (S j) u) as [H|H].
 - destruct (not_in_head _ _ D H) as [t ->]. cbn [bill] in Y.
   pose proof (declines (S j) s s 1 r ltac:(lia) ltac:(cbn [length] in U;lia)).
   unfold fee in Y;lia.
 - pose proof (include_sorted _ _ _ _ V (lower_cap _ _ D H)) as R.
   pose proof (proper j s r u z IH R ltac:(lia) C ltac:(lia)).
   assert (1<r).
   { destruct u as [|i [|k u]].
     - cbn [mass length] in X,U. rewrite Nat.pow_succ_r in M by lia.
       pose proof (Nat.pow_nonzero 2 j ltac:(lia));lia.
     - destruct R as (_&I&_). cbn [mass length] in X,U.
       rewrite Nat.pow_succ_r in M by lia.
       pose proof (Nat.pow_nonzero 2 j ltac:(lia)).
       pose proof (Nat.pow_le_mono_r 2 i j ltac:(lia) I);lia.
     - cbn [length] in U;lia. }
   rewrite quote by auto;lia.
Qed.

Lemma at_end s m : 2*m<=s+1 -> 1<m -> 2*m<2^s.
Proof.
 assert (E:forall k,2<=k -> k+1<2^k).
 { induction k;intro H;[lia|].
   destruct (Nat.eq_dec k 1) as [->|N];[cbn;lia|].
   specialize (IHk ltac:(lia));rewrite Nat.pow_succ_r by lia;lia. }
 intros;pose proof (E s ltac:(lia));lia.
Qed.

Lemma room h s i m a : layout h s i m a -> 1<m -> 2*m<2^(s-i).
Proof.
 induction 1 as [h s i m B|h s i m j b c J M Y A Z D];intro L.
 - apply at_end;lia.
 - assert (G:1<2^j) by (apply Nat.pow_gt_1;lia).
   specialize (A G). rewrite Nat.sub_0_r in A.
   assert (F:j+2<=s-i).
   { rewrite <- Nat.pow_succ_r in A by lia.
     apply Nat.pow_lt_mono_r_iff in A;lia. }
   replace (s-i) with (S (s-S i)) by lia. rewrite Nat.pow_succ_r by lia.
   assert (K:2*2^j<=2^(s-S i)).
   { rewrite <- Nat.pow_succ_r by lia. apply Nat.pow_le_mono_r;lia. }
   destruct (le_gt_dec (m-2^j) 1);[lia|specialize (D ltac:(lia));lia].
Qed.

Lemma affordable j s b : 0<j -> layout j s 0 (2^j) b -> j+2<=s.
Proof.
 intros J B. pose proof (room _ _ _ _ _ B ltac:(apply Nat.pow_gt_1;lia)) as R.
 rewrite Nat.sub_0_r,<- Nat.pow_succ_r in R by lia.
 apply Nat.pow_lt_mono_r_iff in R;lia.
Qed.

Lemma extract h s i m a : layout h s i m a ->
 exists l z, ready (h-1) (s-i) l /\ mass l+z=m /\
  2*(length l+z+i)<=s+1 /\ bill (s-i) l<=a.
Proof.
 induction 1 as [h s i m B|h s i m j b c J M Y A Z D].
 - exists [],m;cbn [mass bill ready length];intuition lia.
 - destruct A as (u&w&V&X&U&L).
   rewrite Nat.sub_0_r in V,L.
   destruct j as [|j];[lia|]. replace (S j -1) with j in V by lia.
   pose proof (halves (s-i)) as HS.
   pose proof (proper j (s-i) (leaves (s-i)) u w (all_floors j) V ltac:(lia) ltac:(lia) X).
   pose proof (affordable _ _ _ (proj1 J) Y).
   destruct D as (l&z&P&K&F&G).
   exists (S j::l),z. cbn [mass length ready bill]. rewrite (paid j (s-i)).
   replace (s-i-1) with (s-S i) by lia;intuition lia.
Qed.

Theorem bound h s a : layout h s 0 (2^h) a -> cost h s (leaves s)<=a.
Proof.
 intro P. destruct h as [|j];[cbn [cost];lia|].
 destruct (extract _ _ _ _ _ P) as (l&z&R&M&K&G).
 rewrite Nat.sub_0_r in R,G. replace (S j-1) with j in R by lia.
 pose proof (halves s).
 pose proof (proper j s (leaves s) l z (all_floors j) R ltac:(lia) ltac:(lia) M);lia.
Qed.

(* Assemble the same disjoint intervals inside an arbitrary larger tree. *)
Definition builds j :=
 (forall s, j+2<=s -> layout j s 0 (2^j) (cost j s (leaves s))) /\
 (forall h s i r, j<h -> j+2<=s-i -> 1<=r -> 2*(i+r)<=s+1 ->
    layout h s i (2^j) (offer j (s-i) r)).

Lemma two j h s i r : builds j -> 0<j -> j<h -> j+3<=s-i ->
 2<=r -> 2*(i+r)<=s+1 ->
 layout h s i (2^S j) (fee j (s-i)+offer j (s-i-1) (r-1)).
Proof.
 intros [A B] J H G R L. rewrite Nat.pow_succ_r by lia.
 destruct j as [|j];[lia|]. rewrite (paid j (s-i)).
 replace (s-i-1) with (s-S i) by lia.
 eapply next with (j:=S j);[lia|lia|apply A;lia|].
 replace (2*2^S j-2^S j) with (2^S j) by lia.
 apply B;lia.
Qed.

Lemma whole j h s i r : builds j -> S j<=h -> j+3<=s-i ->
 2<=r -> 2*(i+r)<=s+1 -> layout h s i (2^S j) (cost (S j) (s-i) r).
Proof.
 intros B H G R L. destruct (le_gt_dec (2^S j) r) as [A|A].
 - rewrite fits by auto;constructor;lia.
 - rewrite out by auto. eapply two;try eassumption;try lia.
   destruct j;[cbn in A;lia|lia].
Qed.

Theorem build j : builds j.
Proof.
 induction j as [|j IH].
 - split;intros;cbn [offer cost Nat.pow];constructor;lia.
 - assert (A:forall s,S j+2<=s -> layout (S j) s 0 (2^S j) (cost (S j) s (leaves s))).
   { intros s V. pose proof (halves s).
     pose proof (whole j (S j) s 0 (leaves s) IH ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as U.
     rewrite Nat.sub_0_r in U;exact U. }
   split;[exact A|]. intros h s i r H F R L.
   assert (C:layout h s i (2^S j) (fee (S j) (s-i))).
   { rewrite paid. replace (1 + cost (S j) (s-i) (leaves (s-i))) with (1 + cost (S j) (s-i) (leaves (s-i)) + 0) by lia.
     eapply next with (j:=S j);[lia|lia|apply A;lia|]. constructor;lia. }
   destruct (le_gt_dec r 1) as [Q|Q].
   + replace r with 1 by lia;exact C.
   + rewrite quote by lia.
     destruct (le_gt_dec (fee (S j) (s-i)) (cost (S j) (s-i) r)) as [Y|Y].
     * rewrite Nat.min_l by lia;exact C.
     * rewrite Nat.min_r by lia;eapply whole;try eassumption;lia.
Qed.

(* The target is a positive budget, even if no marks are necessary. *)
Definition crossed j s := fee j s + offer j (s-1) (leaves s-1).

Theorem split_price j s : 0<j -> j+3<=s ->
 crossed j s = Nat.max 1 (cost (S j) s (leaves s)).
Proof.
 intros J B. unfold crossed. pose proof (halves s).
 destruct j as [|j];[lia|].
 destruct (le_gt_dec (2^S (S j)) (leaves s)) as [A|A].
 - rewrite Nat.pow_succ_r in A by lia.
   assert (P:1<2^S j) by (apply Nat.pow_gt_1;lia).
   rewrite (paid j s), quote by lia.
   rewrite (fits (S j) s (leaves s)), (fits (S j) (s-1) (leaves s-1)) by lia.
   rewrite fits by (rewrite Nat.pow_succ_r by lia;lia);lia.
 - rewrite out by auto. rewrite (paid j s);lia.
Qed.

(* Exhibit the two lists themselves, including the stock change. *)
Theorem left_first j s : 0<j -> j+3<=s ->
 exists b c, layout j s 0 (2^j) b /\ layout (S j) s 1 (2^j) c /\
  b=cost j s (leaves s) /\ 1+b+c=Nat.max 1 (cost (S j) s (leaves s)).
Proof.
 intros J B. rewrite <- split_price by auto. unfold crossed.
 exists (cost j s (leaves s)), (offer j (s-1) (leaves s-1)).
 destruct (build j) as [K L]. pose proof (halves s).
 repeat split.
 - apply K;lia.
 - apply L;lia.
 - destruct j;[lia|rewrite paid;lia].
Qed.

Theorem clean_split j s : 0<j -> j+3<=s ->
 layout (S j) s 0 (2^S j) (crossed j s) /\
 (forall a,layout (S j) s 0 (2^S j) a -> crossed j s <= Nat.max 1 a).
Proof.
 intros J B. split.
 - pose proof (halves s).
   pose proof (two j (S j) s 0 (leaves s) (build j) J
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as U.
   rewrite Nat.sub_0_r in U;exact U.
 - intros a A. pose proof (bound _ _ _ A). rewrite split_price by auto;lia.
Qed.
End Greedy.
Print Assumptions Greedy.bound.
Print Assumptions Greedy.build.
Print Assumptions Greedy.split_price.
Print Assumptions Greedy.left_first.
Print Assumptions Greedy.clean_split.
