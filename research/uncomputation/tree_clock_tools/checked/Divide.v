(* The minimum is an input to the statement. No list of the jumps
   and no prior space theorem is an input to the proof. *)
From Coq Require Import Arith Lia Bool.
Require Import ch22_tree_floors TreeView Fold Crossing Recover Watch Exchange
 Meeting ParentVisit Savings Ladder Across.
Import Trade Stair.
Module Division.

(* If a tree is too large for the small-tree argument, its child
   supplies a long enough ladder to test the needed obstruction. *)
Theorem compare_all k d :
 (2<=d \/ k<=3 \/ (1<=d /\ k<=5)) -> miss (S k) (k+d+2) ->
 forall j,j<=k -> trade k j (k+d+2) (S (k+d+2)).
Proof.
 intros D O j J. destruct (le_dec (tree_size j) (k+d+2)) as [H|H].
 { intros n m A B. exists n,m. split;[eapply widen_clean;[exact A|lia]|].
   split;[eapply full;[exact H|exact B]|lia]. }
 destruct j as [|b];[unfold tree_size in H;cbn in H;lia|].
 assert (Z:miss b (b+d)).
 { intros p [n T] E.
   assert (B:k-b<=2^(b+d)).
   { unfold tree_size in H.
     assert (L:1<=b).
   { destruct b;[unfold tree_size in H;cbn in H;lia|lia]. }
   destruct D as [D|[D|D]].
   2: { assert (2^1<=2^(b+d)) by (apply Nat.pow_le_mono_r;lia). cbn in H0;lia. }
   2: { assert (2^2<=2^(b+d)) by (apply Nat.pow_le_mono_r;lia). cbn in H0;lia. }
   assert (2^(S b+1)<=2^(b+d)) by (apply Nat.pow_le_mono_r;lia). lia. }
   destruct (extend_reach b d (k-b) (ex_intro _ n (ex_intro _ p (conj T E))) B)
     as (m&q&U&A).
   replace (S b+(k-b)) with (S k) in U by lia.
   replace (S k+d+1) with (k+d+2) in U by lia.
   exact (O q (ex_intro _ m U) A). }
 exact (descend b d Z (S b) _ k ltac:(lia) J (Nat.le_succ_diag_r _)).
Qed.
Print Assumptions compare_all.

Lemma smaller h s : can (S h) (S s) -> can h s.
Proof.
 intros (n&p&T&A).
 assert (P:forall x m,level (S h) x -> waiting h s x ->
   trip (S s) x m p -> can h s).
 { intros x m. induction m as [|m IH] in x|-*; intros X W U;
     inversion U as [|a b c e I L B];subst.
   - destruct p as [v|[]];try contradiction;discriminate.
   - destruct x as [v|[] x y];try contradiction.
     destruct X as [X Y]. inversion I;subst;cbn [waiting load one] in *.
     + destruct W as [[i F]|[i F]];[exists i,x|exists i,y];auto.
     + eapply IH;[| |exact B];[split;[eapply same_level;eassumption|exact Y]|].
       cbn [waiting];eapply keep_small;[exact Y|eassumption|lia|exact W].
     + eapply IH;[| |exact B];[split;[exact X|eapply same_level;eassumption]|].
       cbn [waiting];apply or_comm;eapply keep_small;[exact X|eassumption|lia|tauto]. }
 destruct (initial (S h)) as [L Z].
 exact (P _ _ L (single _ _ _ L ltac:(lia) (ParentClock.top_blank _)) T).
Qed.

Lemma descendants h s :
 can h s -> (forall j,j<=h -> exists n,clean j (S s) n).
Proof.
 induction h as [|h IH] in s|-*; intros H j J.
 - assert (E:j=0) by lia. subst j. exists 1,(tip true).
   split;[change (trip (S s) (tip false) 1 (tip true));eapply go;[apply leaf|cbn [load one negb];lia|constructor]|auto].
 - destruct s as [|s].
   { destruct H as (n&p&T&A).
     assert (K:forall x i y,trip 0 x i y -> load x=0 -> load y=0).
     { intros x i y V. induction V;auto with arith. }
     pose proof (K _ _ _ T (proj2 (initial _))). pose proof (paid _ A);lia. }
   pose proof (smaller _ _ H) as V.
   destruct (Nat.eq_dec j (S h)) as [->|N];[exact (parent _ _ V)|].
   destruct (IH _ V j ltac:(lia)) as (n&F). exists n. eapply widen_clean;[exact F|lia].
Qed.

Definition split h s :=
 let N:=tree_size (S h) in
 forall t,(exists ms,legal N (heap_kids N) (S (S s)) empty ms /\
                  run empty ms 0=true /\ length ms<=t)
 <->
 exists c r,attains h (S (S s)) 1 c /\ attains h (S s) s r /\ S (c+r)<=t.

Lemma possible h s l t :
 (exists c,attains h s l c /\ c<=t) \/
 (forall c,attains h s l c -> t<c).
Proof.
 destruct (bounded h s l (S t)) as [(c&C)|C].
 - destruct (le_dec c t) as [H|H];[left;exists c;auto|right].
   intros i [(p&P&L&A) _]. pose proof (proj2 C _ _ P L A);lia.
 - right. intros i [(p&P&L&A) _]. exact (C i p P L A).
Qed.

(* Case analysis on answers up to the finite deadline. This lets us
   reason about impossibility without an oracle for unbounded search. *)
Lemma cases h s t :
 (exists c r,attains h (S (S s)) 1 c /\ attains h (S s) s r /\ S (c+r)<=t) \/
 (forall c r,attains h (S (S s)) 1 c -> attains h (S s) s r -> t<S(c+r)).
Proof.
 destruct (possible h (S (S s)) 1 t) as [(c&C&_)|X];
   [|right;intros c r A B;specialize (X c A);lia].
 destruct (possible h (S s) s t) as [(r&R&_)|X];
   [|right;intros i j A B;specialize (X j B);lia].
 destruct (le_dec (S (c+r)) t);[left;exists c,r;auto|right].
 intros i j [(x&X&L&A) _] [(y&Y&K&B) _].
 pose proof (proj2 C _ _ X L A);pose proof (proj2 R _ _ Y K B);lia.
Qed.

Theorem large h s :
 miss (S (S h)) (S (S s)) ->
 (forall j,j<=S h -> trade (S h) j (S (S s)) (S (S (S s)))) ->
 split (S h) (S s).
Proof.
 intros O G.
 assert (V:can h s -> split (S h) (S s)).
 { intro Z. unfold split. apply (at_jump (S h) (S s));[exact O|exact (parent _ _ Z)| |exact G].
   intros j J. exact (descendants _ _ Z j ltac:(lia)). }
 assert (Q:miss h s -> split (S h) (S s)) by (intro E;exact (factor h s E)).
 unfold split;cbv zeta;intro t. split.
 - intro H. destruct (cases (S h) (S s) t) as [A|A];[auto|].
   exfalso.
   assert (T:split (S h) (S s) -> False).
   { intro X. destruct (proj1 (X t) H) as (i&j&I&J&K). specialize (A _ _ I J);lia. }
   apply T,Q. intros p [n U] E. apply T,V. exists n,p;auto.
 - intros (c&r&[(x&X&D&A) _]&[(y&Y&F&B) _]&K).
   assert (P:trip (S (S (S s))) (blank (S (S h))) (S (c+r)) (fork true x y)).
   { rewrite start_fork. eapply together;[exact X|apply initial|exact Y|lia|exact A|exact B|lia]. }
   destruct (recover _ _ empty _ _ P) as (ms&T&Z&W).
   exists ms;split;[exact T|]. split;[rewrite <-roots with (h:=S (S h)),W;auto|lia].
Qed.

(* All stocks at which a visit one place down is impossible. *)
Theorem every h a :
 2<=h -> h+2<=a -> (5<=h -> h+3<=a) -> miss h (a-1) -> split (h-1) (a-2).
Proof.
 intros H D HD O.
 destruct (le_dec 7 h) as [F|F]; [destruct (Nat.eq_dec a (h+3)) as [->|N]|].
 { unfold split. replace (S (h+3-2)) with (h+3-1) by lia.
   replace (S (h+3-1)) with (h+3) by lia. replace (S (h-1)) with h by lia.
   exact (across h F). }
 all: destruct h as [|[|h]];try lia.
 all: destruct a as [|[|[|s]]];try lia.
 all: replace (S (S h)-1) with (S h) by lia.
 all: replace (S (S (S s))-2) with (S s) by lia.
 all: replace (S (S (S s))-1) with (S (S s)) in O by lia.
 all: apply large;[exact O|].
 all: replace (S (S s)) with (S h+(s-S h)+2) in * by lia.
 all: apply compare_all;[lia|exact O].
Qed.
Print Assumptions every.

Lemma two_short : miss 1 2.
Proof.
 intros p [n P] A.
 assert (Z:forall x y m,trip 2 (fork false x y) m p -> False).
 { intros x y m. induction m as [|m IH] in x,y|-*;intro T;
   inversion T as [|i j t u M L R];subst;[discriminate|].
   inversion M;subst.
   - cbn [load one negb] in L.
     assert (1<=load x) by (apply paid;auto).
     assert (1<=load y) by (apply paid;auto). lia.
   - eapply IH;eassumption.
   - eapply IH;eassumption. }
 exact (Z _ _ _ P).
Qed.

Theorem minimum_visit h a : 2<=h ->
 ParentClock.least (ParentClock.visit h) a -> split (h-1) (a-2).
Proof.
 intros H [(t&ms&L&A&W) M].
 pose proof (to_trip h a empty ms
    ltac:(rewrite <-total_view,bare,(proj2 (initial h));lia) L) as T.
 assert (lower:forall s,miss h s -> s<a).
 { intros s E. destruct (le_dec a s);[|lia]. exfalso.
   apply (E (view h 0 (run empty ms)));[exists (length ms);apply (widen a);auto|now rewrite roots]. }
 assert (D:h+2<=a) by (pose proof (lower _ (staircase 1 1 two_short h ltac:(lia)));lia).
 apply every;[exact H|exact D|intro I;pose proof (lower _ (exclude h I));lia|].
 intros p [n P] B.
 destruct (recover h (a-1) empty _ _ P) as (moves&V&K&E).
 assert (C:ParentClock.visit h (a-1) n).
 { exists moves;split;[exact V|]. split;[rewrite <-roots with (h:=h),E;auto|exact K]. }
 specialize (M _ _ C);lia.
Qed.
Print Assumptions minimum_visit.

(* The extra price on every proper subtree at the first disputed jump.
   This comparison needs only the height-five exclusion. *)
Theorem before_jump j : j<=132 -> trade 132 j 136 137.
Proof.
 apply (all_smaller 5 2 132 136 137 (exclude 5 ltac:(lia)));
   unfold tree_size;cbn;lia.
Qed.
Print Assumptions before_jump.
End Division.
