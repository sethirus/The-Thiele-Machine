From Coq Require Import Arith Lia List Bool.
Require Import ch22_tree_floors Early Recover Fill.
Import ListNotations.
Set Implicit Arguments.

Section Two.
Variables n s root:nat.
Variable kids:nat -> list nat.
Hypothesis proper:forall v,~In v (kids v).
Hypothesis smaller:root<n.
Hypothesis separate:forall v,~In root (kids v).
Hypothesis below:forall v, v<n -> v<>root ->
 exists c, In c (kids root) /\ needs kids c v.
Notation ok := (legal n kids).
Notation load := (held n).

Lemma more xs b : ok s b xs -> ok (S s) b xs.
Proof.
 revert b. induction xs as [|v xs IH];intros b L;auto.
 destruct L as [[V [K H]] L]. split;[repeat split;auto;intro A;specialize (H A);lia|auto].
Qed.

Lemma turn xs b c : ok s b xs -> load b<=s -> agrees (run b xs) c ->
 ok s c (rev xs) /\ agrees (run c (rev xs)) b.
Proof.
 revert b c. induction xs as [|v xs IH];intros b c L H E.
 - split;auto. intro u. symmetry;apply E.
 - destruct L as [P L].
   pose proof (held_step n kids s b v P) as D.
   destruct (IH _ _ L ltac:(lia) E) as [A B].
   destruct P as [V [K U]].
   assert (J:agrees (toggle v (run c (rev xs))) b).
   { intros u. unfold toggle. rewrite B. unfold toggle.
     destruct (u=?v);auto. now rewrite negb_involutive. }
   cbn [rev]. rewrite legal_app,run_app. split;[split;auto|exact J].
   split;[|exact I]. split;auto. split.
   + intros w W. rewrite B. unfold toggle. destruct (Nat.eqb_spec w v) as [->|N].
     * exfalso;exact (proper v W).
     * now apply K.
   + intro Z. pose proof (put_more n _ v V Z).
     assert (F:load (toggle v (run c (rev xs)))<=load b).
     { apply held_le. intros u T;now rewrite J in T. } lia.
Qed.

Lemma root_fixed xs b c : missing root b c -> ~In root xs ->
 (ok (S s) b xs <-> ok s c xs) /\
 missing root (run b xs) (run c xs).
Proof.
 revert b c. induction xs as [|v xs IH];intros b c M N;[split;auto;tauto|].
 assert (A:v<>root) by (intro F;apply N;now left).
 pose proof (@gain n root b c smaller M) as H.
 destruct M as (B&C&E).
 assert (J:missing root (toggle v b) (toggle v c)).
 { unfold missing,toggle. rewrite (proj2 (Nat.eqb_neq root v) (not_eq_sym A)).
   repeat split;auto. intros u I;now rewrite E. }
 destruct (IH _ _ J ltac:(intro I;apply N;now right)) as [G F].
 split;[|exact F]. cbn [legal]. rewrite G. unfold can_toggle.
 assert (K: (forall u,In u (kids v) -> b u=true) <->
            (forall u,In u (kids v) -> c u=true)).
 { split;intros Hk u I;assert (D:u<>root) by (intro T;subst;now apply (separate v)).
   - rewrite E;auto.
   - rewrite <-E;auto. }
 rewrite K,H,(E v A). intuition lia.
Qed.

Definition ready (b:board) := forall c,In c (kids root) -> b c=true.

Lemma before_root m xs : ok m empty xs -> ready (run empty xs) ->
 (n<=S (used n xs)) /\ (~In root xs -> n=S (used n xs)).
Proof.
 intros L R.
 assert (B:forall v, v<n -> v<>root -> active empty xs v=true).
 { intros v V N. destruct (below V N) as (c&K&T).
   apply touched_active. eapply closure;[exact L| | |exact T].
   - discriminate.
   - apply (run_changed xs empty c). rewrite (R c K);discriminate. }
 assert (G:forall dom,NoDup dom -> incl dom (seq 0 n) ->
    length dom=length (filter (active empty xs) dom)+
         (if in_dec Nat.eq_dec root dom then
           if active empty xs root then 0 else 1 else 0)).
 { induction dom as [|u dom IH];intros D I;[reflexivity|].
   inversion D as [|? ? N W];subst.
   specialize (IH W (fun v H=> I v (in_cons _ _ _ H))).
   specialize (I u (in_eq _ _));apply in_seq in I.
   rewrite length_filter_cons. simpl length.
   destruct (Nat.eq_dec u root) as [->|Y].
   - destruct (in_dec Nat.eq_dec root (root::dom)) as [_|Z];[|exfalso;apply Z;now left].
     destruct (in_dec Nat.eq_dec root dom);[contradiction|].
     destruct (active empty xs root);cbn [one];lia.
   - rewrite (@B u ltac:(lia) Y);cbn [one].
     destruct (in_dec Nat.eq_dec root (u::dom)) as [F|F];
     destruct (in_dec Nat.eq_dec root dom) as [K|K];try lia;
     simpl in F;intuition. }
 specialize (G _ (seq_NoDup n 0) (incl_refl _)).
 rewrite seq_length in G. destruct (in_dec Nat.eq_dec root (seq 0 n)) as [F|F].
 2:{ exfalso;apply F,in_seq;lia. }
 unfold used. split;[destruct (active empty xs root);lia|].
 intro N. unfold active at 2 in G.
 rewrite (run_untouched xs empty root N) in G. rewrite occ_In in N.
 replace (occ xs root) with 0 in G by lia. simpl in G;lia.
Qed.

Lemma short m xs : ok m empty xs -> ready (run empty xs) ->
 load (run empty xs)<=s -> 2*n<=length xs+s+2.
Proof.
 intros L R C. destruct (@before_root m xs L R) as [G _].
 pose proof (counting n empty xs) as A. unfold used in G.
 unfold held at 1 in A. rewrite filter_empty in A;lia.
Qed.

Definition alone b := forall u, u<n -> (b u=true <-> u=root).

Theorem clean_exact : S s<=n ->
 ((exists xs,ok (S s) empty xs /\ alone (run empty xs) /\
             length xs+2*(S s)+1=4*n) <->
  (exists xs,ok s empty xs /\ ~In root xs /\ ready (run empty xs) /\ once xs)).
Proof.
 intros Supply. split.
 - intros (xs&L&A&D).
   assert (I:In root xs).
   { apply (run_changed xs empty root). rewrite (proj2 (A root smaller) eq_refl);discriminate. }
   destruct (last_split root xs I) as (p&q&->&N).
   pose proof L as Full. apply legal_app in L as [L [[_ [K G]] T]].
   rewrite run_app,run_cons in A.
   set (b:=run empty p) in *.
   assert (B:b root=false).
   { pose proof (proj2 (A root smaller) eq_refl) as U.
     rewrite (run_untouched q _ _ N) in U.
     unfold toggle in U. rewrite Nat.eqb_refl in U. destruct (b root);auto;discriminate. }
   assert (M:missing root (toggle root b) b).
   { unfold missing,toggle;rewrite Nat.eqb_refl,B. repeat split.
     intros k E;now rewrite (proj2 (Nat.eqb_neq k root) E). }
   destruct (@root_fixed q _ _ M N) as [X [W [Y Z]]].
   apply X in T.
   assert (E:agrees (run b q) empty).
   { intro u. destruct (Nat.eq_dec u root) as [->|J];[exact Y|].
     rewrite (Z u J). unfold empty at 1.
     destruct (run (toggle root b) q u) eqn:U;auto.
     assert (V:u<n).
     { eapply held_from_empty;[exact Full|]. now rewrite run_app,run_cons. }
     exfalso;apply J. apply (A u V);exact U. }
   assert (H:load b<=s) by (specialize (G B);lia).
   destruct (@turn q b empty T H E) as [Q F].
   assert (K':ready (run empty (rev q))) by (intros c R;rewrite F;auto).
   assert (H':load (run empty (rev q))<=s).
   { apply (@capacity n kids s empty (rev q) Q). unfold held;rewrite filter_empty;lia. }
   assert (N':~In root (rev q)) by (now rewrite <-in_rev).
   pose proof (@short (S s) p L K H) as U.
   pose proof (@short s (rev q) Q K' H') as V.
   pose proof (proj2 (@before_root s (rev q) Q K') N') as R.
   exists (rev q). split;[exact Q|]. split;[exact N'|]. split;[exact K'|].
   assert (P:2*used n (rev q)=length (rev q)+s).
   { rewrite app_length in D;simpl length in D. rewrite rev_length in V|-*. lia. }
   exact (proj1 (proj1 (@equality n s kids (rev q) Q) P)).
 - intros (xs&L&N&R&O).
   pose proof (proj2 (@before_root s xs L R) N) as U.
   destruct (@fill n s kids xs L O ltac:(lia)) as (ys&Q&_&_&H&D&J&Z).
   assert (F:~In root ys) by (intro I;apply N;now apply J).
   set (b:=run empty ys) in *.
   assert (B:b root=false) by (unfold b;now rewrite run_untouched).
   assert (M:missing root (toggle root b) b).
   { unfold missing,toggle. rewrite Nat.eqb_refl,B. repeat split.
     intros k E;now rewrite (proj2 (Nat.eqb_neq k root) E). }
   destruct (@turn ys empty b Q ltac:(unfold held;rewrite filter_empty;lia)
                    ltac:(intro;reflexivity)) as [T E].
   assert (F':~In root (rev ys)) by (now rewrite <-in_rev).
   destruct (@root_fixed (rev ys) _ _ M F') as [X [W [_ K]]].
   exists (ys++root::rev ys).
   split.
   + apply legal_app;split;[now apply more|]. split;[|now apply X].
     split;[exact smaller|]. split;[intros c C;apply Z,R;auto|]. unfold b in *;lia.
   + split.
     * rewrite run_app,run_cons. intros u V. destruct (Nat.eq_dec u root) as [->|I];[tauto|].
       change (run (toggle root b) (rev ys) u=true <-> u=root).
       rewrite <-(K u I),E;intuition discriminate.
     * rewrite app_length. simpl length;rewrite rev_length;lia.
Qed.
End Two.
Print Assumptions clean_exact.

(* With one penny reserved for the root, the second test ends at the
   two child roots. At height zero the empty list already passes it. *)
Corollary heap_tests h s :
 let n:=tree_size h in let k:=heap_kids n in S s<=n ->
 ((exists xs, legal n k (S s) empty xs /\ run empty xs 0=true /\
              length xs+S s=2*n) <->
  (exists xs, legal n k (S s) empty xs /\ run empty xs 0=true /\ once xs)) /\
 ((exists xs, legal n k (S s) empty xs /\ alone n 0 (run empty xs) /\
              length xs+2*(S s)+1=4*n) <->
  (exists xs, legal n k s empty xs /\ ~In 0 xs /\ ready 0 k (run empty xs) /\ once xs)).
Proof.
 intros n k B.
 assert (D:forall v,v<n -> needs k 0 v).
 { unfold k,n. rewrite tree_size_odd. apply heap_all_needed. }
 split;[apply reach_exact;assumption|].
 apply clean_exact;auto.
 - intro v. unfold k,heap_kids. destruct (2*v+2 <? n);simpl;lia.
 - lia.
 - apply heap_root_not_kid.
 - intros v L N. destruct (needs_inv _ _ _ (D v L)) as [E|H];[congruence|exact H].
Qed.
Print Assumptions heap_tests.
