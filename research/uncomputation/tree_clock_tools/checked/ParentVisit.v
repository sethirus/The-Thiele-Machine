(* From visiting one tree to cleaning its parent, and back.
   All clocks count actual unmarked toggles of numbered nodes. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch22_tree_floors TreeView Crossing Recover Watch Exchange.
Module ParentClock.

Definition keep (p:picture) :=
 match p with tip _ => tip true | fork _ x y => fork true x y end.

Lemma kept p : top p=true -> keep p=p.
Proof. destruct p as [[]|[]];cbn;congruence. Qed.

Lemma top_blank h : top (blank h)=false.
Proof. unfold blank. rewrite roots. reflexivity. Qed.
Lemma one h : load (keep (blank h))=1 /\ top (keep (blank h))=true.
Proof.
 destruct h;[split;reflexivity|]. rewrite start_fork.
 cbn [load keep top ch22_tree_floors.one]. rewrite (proj2 (initial h)). auto.
Qed.

Lemma chain s a n b m c : trip s a n b -> trip s b m c -> trip s a (n+m) c.
Proof. induction 1; intro Y; [exact Y|simpl; eapply go;eauto]. Qed.

(* Toggle the root for the last time and reverse the other moves,
   dropping every root toggle. At least one step disappears. *)
Lemma rewind s a n b : trip s a n b -> load a<=s ->
 exists m, trip (S s) (keep b) m (keep a) /\ m<=n /\ (top a<>top b -> m<n).
Proof.
 induction 1 as [p|p q n f T Bound Tail IH]; intro B.
 - exists 0. split;[constructor|intuition].
 - destruct (IH Bound) as (m&R&D&E).
   assert (Z:load (keep p)<=S s) by
     (destruct p as [[]|[]];cbn [keep load ch22_tree_floors.one] in *;lia).
   destruct T.
   + exists m. split;[exact R|split;intros;lia].
   + exists m. split;[exact R|split;intros;lia].
   + exists (S m). split.
     * eapply extend;[exact R|apply left_step; apply reverse_tick;eassumption|exact Z].
     * split;[lia|intro A;specialize (E A);lia].
   + exists (S m). split.
     * eapply extend;[exact R|apply right_step; apply reverse_tick;eassumption|exact Z].
     * split;[lia|intro A;specialize (E A);lia].
Qed.

Lemma to_single h s n p : came h s n p -> top p=true ->
 exists t,came h (S s) t (keep (blank h)) /\ t<2*n.
Proof.
 intros T H. destruct (rewind _ _ _ _ T ltac:(rewrite (proj2 (initial h));lia))
   as (m&R&D&E).
 specialize (E ltac:(rewrite top_blank,H;discriminate)).
 rewrite (kept p H) in R.
 exists (n+m). split;[eapply chain;[apply (widen s);[exact T|lia]|exact R]|lia].
Qed.

Lemma carry s a n b p y :
 trip s a n b -> load y+s<=p ->
 trip (S p) (fork true a y) n (fork true b y) /\
 trip (S p) (fork true y a) n (fork true y b).
Proof.
 induction 1;intro B;[split;constructor|].
 destruct (IHtrip B) as [L R]. split.
 - eapply go;[apply left_step;exact H|cbn [load ch22_tree_floors.one];lia|exact L].
 - eapply go;[apply right_step;exact H|cbn [load ch22_tree_floors.one];lia|exact R].
Qed.

Theorem upper h s n z : came h s n z -> top z=true ->
 exists t, came (S h) (S (S s)) t (keep (blank (S h))) /\ t<6*n.
Proof.
 intros T Hit.
 destruct (to_single _ _ _ _ T Hit) as (m&C&Cost).
 destruct (one h) as [V A]. pose proof (proj2 (initial h)) as B.
 assert (F:load z<=s).
 { assert (F:forall a t b,trip s a t b -> load a <= s -> load b<=s) by (intros a t b P;induction P;auto). exact (F _ _ _ T ltac:(lia)). }
 exists (S (m+n)+(n+m)). split;[|lia].
 unfold came. rewrite start_fork. cbn [keep].
 eapply chain.
 - eapply together;[apply (widen (S s));[exact C|lia]|exact B|exact T|lia|exact A|exact Hit|lia].
 - eapply chain.
   + exact (proj2 (carry _ _ _ _ (S s) (keep (blank h))
       (reverse_path _ _ _ _ T ltac:(lia)) ltac:(lia))).
   + exact (proj1 (carry _ _ _ _ (S s) (blank h)
       (reverse_path _ _ _ _ C ltac:(lia)) ltac:(lia))).
Qed.

Section Back.
Variables h s : nat.

Definition recent t p := exists i, came h s i p /\ i<=t.
Lemma step_recent t x x' y :
 level h y -> tick x x' -> load x'+load y<=S s ->
 recent t x \/ recent t y -> recent (S t) x' \/ recent (S t) y.
Proof.
 intros L X Q [(i&T&D)|(i&T&D)].
 - destruct (Nat.eq_dec (load y) 0) as [E|E].
   + right. exists 0. rewrite (cleared h _ L E). split;[constructor|lia].
   + left. exists (S i). split;[eapply extend;[exact T|exact X|lia]|lia].
 - right. exists i;auto.
Qed.

Lemma leave n x y z : trip (S (S s)) (fork true x y) n z ->
 top z=false -> level h x -> level h y ->
 forall t,recent t x \/ recent t y ->
 exists m p,came h s m p /\ top p=true /\ m<t+n.
Proof.
 induction n as [|n IH] in x,y,z|-*;intros P Z A B t R;inversion P;subst;[discriminate|].
 match goal with G:tick _ _ |- _ => inversion G;subst end; cbn [load ch22_tree_floors.one] in *.
 - destruct R as [(i&L&D)|(i&L&D)].
   + exists i,x;repeat split;auto;lia.
   + exists i,y;repeat split;auto;lia.
 - replace (t+S n) with (S t+n) by lia.
   eapply IH;[eassumption|exact Z|eapply same_level;[eassumption|exact A]|exact B|].
   eapply step_recent;[exact B|eassumption|lia|exact R].
 - replace (t+S n) with (S t+n) by lia.
   eapply IH;[eassumption|exact Z|exact A|eapply same_level;[eassumption|exact B]|].
   apply or_comm. eapply step_recent;[exact A|eassumption|lia|tauto].
Qed.

Theorem lower n p : came (S h) (S (S s)) n p -> top p=true -> load p=1 ->
 exists m z,came h s m z /\ top z=true /\ m<n.
Proof.
 intros T Hit C. pose proof (shape _ _ _ _ T) as Q.
 pose proof (reverse_path _ _ _ _ T ltac:(rewrite (proj2 (initial (S h)));lia)) as R.
 destruct p as [b|[] x y];[contradiction| |discriminate].
 cbn [level load ch22_tree_floors.one] in *. destruct Q as [A B].
 rewrite (cleared h _ A ltac:(lia)),(cleared h _ B ltac:(lia)) in R.
 destruct (initial h) as [I J].
 eapply (leave n _ _ _ R (top_blank _) I I 0).
 left; exists 0; split;[constructor|lia].
Qed.
End Back.

Definition visit h s t := exists xs, legal (tree_size h) (heap_kids (tree_size h)) s empty xs /\
 run empty xs 0=true /\ length xs=t.
Definition clean h s t := exists xs, legal (tree_size h) (heap_kids (tree_size h)) s empty xs /\
 run empty xs 0=true /\ held (tree_size h) (run empty xs)=1 /\ length xs=t.

Theorem numbered_upper h s t : visit h s t ->
 exists n,clean (S h) (S (S s)) n /\ n<6*t.
Proof.
 intros (ms&V&Hit&<-).
 pose proof (to_trip h s empty ms
  ltac:(rewrite <-total_view,bare,(proj2 (initial h));lia) V) as T.
 destruct (upper h s _ _ T ltac:(now rewrite roots)) as (n&Y&K).
 destruct (recover (S h) (S (S s)) empty n _ Y) as (xs&L&E&F).
 destruct (one (S h)) as [A B]. exists n;split;[exists xs|exact K].
 rewrite <-roots with (h:=S h),<-total_view,F. auto.
Qed.

Theorem numbered_lower h s n : clean (S h) (S (S s)) n ->
 exists t,visit h s t /\ t<n.
Proof.
 intros (ms&V&Hit&Size&<-).
 pose proof (to_trip (S h) (S (S s)) empty ms
  ltac:(rewrite <-total_view,bare,(proj2 (initial (S h)));lia) V) as T.
 destruct (lower h s _ _ T ltac:(now rewrite roots) ltac:(now rewrite total_view))
   as (t&p&Y&A&K).
 destruct (recover h s empty t _ Y) as (xs&L&E&F).
 exists t;split;[exists xs|exact K]. rewrite <-roots with (h:=h),F. auto.
Qed.
Lemma at_least_three h u n : clean (S h) u n -> 3<=u.
Proof.
 intros (ms&V&Hit&Size&<-).
 destruct (le_gt_dec u 2) as [U|U];[|lia].
 pose proof (to_trip (S h) u empty ms
  ltac:(rewrite <-total_view,bare,(proj2 (initial (S h)));lia) V) as T.
 destruct (lower h 0 _ _ (widen u _ _ _ _ T U)
   ltac:(now rewrite roots) ltac:(now rewrite total_view)) as (t&p&Y&A&K).
 assert (F:forall a t b,trip 0 a t b -> load a <= 0 -> load b<=0)
   by (intros a i b P;induction P;auto).
 pose proof (F _ _ _ Y ltac:(rewrite (proj2 (initial h));lia)).
 destruct p as [[]|[]]; cbn [top load ch22_tree_floors.one] in *;try discriminate;lia.
Qed.

Definition least (P:nat -> nat -> Prop) s :=
 (exists t,P s t) /\ forall u t,P u t -> s<=u.

Theorem least_conversion h s :
 least (visit h) s <-> least (clean (S h)) (S (S s)).
Proof.
 split;intros [(t&H) Min].
 - destruct (numbered_upper _ _ _ H) as (n&G&_). split;[eauto|].
   intros u m A. pose proof (at_least_three _ _ _ A).
   destruct u as [|[|u]];try lia.
   destruct (numbered_lower _ _ _ A) as (i&J&_). specialize (Min _ _ J);lia.
 - destruct (numbered_lower _ _ _ H) as (n&G&_). split;[eauto|].
   intros u m A. destruct (numbered_upper _ _ _ A) as (i&J&_).
   specialize (Min _ _ J);lia.
Qed.
End ParentClock.
Print Assumptions ParentClock.numbered_upper.
Print Assumptions ParentClock.numbered_lower.
Print Assumptions ParentClock.least_conversion.
