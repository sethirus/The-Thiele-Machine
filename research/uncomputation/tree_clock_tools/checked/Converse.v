(* Run the normalized prefix up to the two ready child roots.
   The spare place is charged on the prefix only. *)
From Coq Require Import List Arith Bool Lia Sorting.Permutation.
Require Import Hills Finish ch22_tree_floors Early Fill CleanFill Plan Pending TreeView Assign Extract.
Import ListNotations.

Lemma next p w l : exists g b, l=g++b /\
 puts (toggle w (run empty p)) g=[] /\ gap_end (p++w::g) b.
Proof.
 assert (cut:forall a xs,exists g b, xs=g++b /\ puts a g=[] /\
   match b with []=>True | v::_=>run a g v=false end).
 { intros a xs. induction xs as [|v xs IH] in a|-*.
   - exists [],[];auto.
   - destruct (a v) eqn:H.
     + destruct (IH (toggle v a)) as (g&b&->&E&T).
       exists (v::g),b. split;[reflexivity|].
       split;[cbn [puts];now rewrite H|exact T].
     + exists [],(v::xs). auto. }
 destruct (cut (toggle w (run empty p)) l) as (g&b&V&P&Q).
 exists g,b. split;[exact V|]. split;[exact P|].
 destruct b;[exact I|]. unfold gap_end. now rewrite run_app,run_cons.
Qed.
Lemma parent_in h s ms :
 let n:=tree_size h in let k:=heap_kids n in
 legal n k s empty ms -> ~In 0 ms -> ready 0 k (run empty ms) ->
 forall w,In w ms -> run empty ms w=true \/
    exists u, In w (k u) /\ u<>w /\ In u ms.
Proof.
 intros n k L U R w W. assert (N:w<>0) by congruence.
 pose proof (legal_lt n k s empty ms w L W) as A.
 set (u:=(w-1)/2).
 pose proof (Nat.div_mod (w-1) 2 ltac:(lia)) as D.
 pose proof (Nat.mod_upper_bound (w-1) 2 ltac:(lia)) as B.
 assert (F:n=2*(2^h-1)+1) by apply tree_size_odd.
 assert (J:In w (k u)).
 { unfold k,heap_kids,u. rewrite (proj2 (Nat.ltb_lt (2*((w-1)/2)+2) n) ltac:(lia)).
   cbn [In];lia. }
 destruct (Nat.eq_dec u 0) as [E|E];[left;apply R;now rewrite E in J|right].
 exists u. split;[exact J|]. split;[unfold u;lia|].
 destruct (child h u ltac:(unfold u,n in *;lia) E) as (v&V&T).
 eapply closure;[exact L|discriminate| |exact T].
 apply (run_changed ms empty v). rewrite (R v V);discriminate.
Qed.
Lemma total b h : sum_on b h 0=held (tree_size h) b.
Proof. unfold sum_on,tally. rewrite <-total_view,count_view. reflexivity. Qed.


Theorem record h s ms :
 let n:=tree_size h in let k:=heap_kids n in
 legal n k s empty ms -> ~In 0 ms -> ready 0 k (run empty ms) ->
 once ms -> normal k ms ->
 exists z,progress (run empty ms) (run empty ms) h 0 z /\
 forall v,In v z -> v<=s.
Proof.
 intros n k L U R O N.
 assert (B:forall m p q, length q<m -> ms=p++q -> gap_end p q ->
    forall z,progress (run empty p) (run empty ms) h 0 z ->
    (forall v,In v z -> v<=s) ->
    exists y,progress (run empty ms) (run empty ms) h 0 y /\
    forall v,In v y -> v<=s).
 { induction m as [|m IH];intros p q len E G z Z C;[lia|].
   destruct q as [|w q];[rewrite app_nil_r in E;subst ms;exists z;auto|].
   destruct (next p w q) as (g&b&->&A&T).
   change (ms=p++(w::g)++b) in E. rewrite app_assoc in E. subst ms.
   assert (W:In w ((p++w::g)++b)) by
     (apply in_or_app;left;apply in_or_app;right;now left).
   pose proof (parent_in _ _ _ L U R _ W) as H.
   assert (I:In w (places h 0)).
   { apply (Permutation_in w (Permutation_sym (all_places h))).
     apply in_seq. split;[lia|exact (legal_lt _ _ _ _ _ _ L W)]. }
   destruct (grow n s p g b w L O N G A T H h 0 (full h) I _ Z) as (t&Y&Q).
   apply (IH (p++w::g) b ltac:(cbn [length] in len;rewrite app_length in len;lia)
           eq_refl T (z++t) Y).
   intros v V. apply in_app_iff in V as [V|V];[auto|].
   specialize (Q v V). rewrite total in Q.
   apply legal_app in L as [L _]. apply legal_app in L as [L [D _]].
   pose proof (capacity n k s _ _ L ltac:(unfold held;rewrite filter_empty;lia)).
   pose proof (held_step n k s _ _ D). unfold n in *. lia. }
 apply (B (S (length ms)) [] ms ltac:(lia) eq_refl ltac:(destruct ms;[exact I|reflexivity]) [0] (idle h 0 _)).
 - intros v [<-|[]];lia.
Qed.


Lemma said b l u : b u=false -> (In u l <-> In u (puts b l)).
Proof.
 induction l as [|v l IH] in b|-*;intros B;[reflexivity|].
 cbn [puts]. destruct (Nat.eq_dec u v) as [->|D].
 - rewrite B;split;intros;now left.
 - specialize (IH (toggle v b) ltac:(unfold toggle;now rewrite (proj2 (Nat.eqb_neq _ _) D))).
   destruct (b v);cbn [In];intuition congruence.
Qed.
Theorem read_ready h s spare ms :
 let n:=tree_size (S h) in let k:=heap_kids n in
 spare<=s -> legal n k (s-spare) empty ms -> ~In 0 ms ->
 ready 0 k (run empty ms) -> once ms -> held n (run empty ms)<s ->
 Plan.room h spare s.
Proof.
 intros n k B L U R O A.
 destruct (@normalize n k (s-spare) ms L O) as (ys&V&T&N&_&G&P).
 assert (Z:~In 0 ys).
 { rewrite (said empty _ _ eq_refl),<-P,<-(said empty _ _ eq_refl);auto. }
 assert (D:ready 0 k (run empty ys)) by (intros v I;rewrite <-G;auto).
 assert (F:held n (run empty ys)<s).
 { apply Nat.le_lt_trans with (held n (run empty ms));[|exact A].
   apply held_le;intros u J;now rewrite G. }
 destruct (record (S h) (s-spare) ys V Z D T N) as (z&Y&C).
 assert (J:run empty ys 0=false) by (rewrite run_untouched;auto).
 assert (kids:k 0=[1;2]).
 { unfold k,n,heap_kids. rewrite nodes.
   pose proof (tree_size_odd h). now rewrite (proj2 (Nat.ltb_lt (2*0+2) (1+tree_size h+tree_size h)) ltac:(lia)). }
 inversion Y as [| |? ? x y ? _ X Q W];subst;try congruence.
 pose proof (found _ _ _ _ _ X (D 1 ltac:(rewrite kids;now left))) as M.
 pose proof (found _ _ _ _ _ Q (D 2 ltac:(rewrite kids;right;now left))) as H.
 unfold n in F. rewrite <- (total (run empty ys) (S h)),forks,J in F.
 eexists; eexists; exists x,y,z. split;[exact M|]. split;[exact H|].
 split;[reflexivity|]. split;[reflexivity|]. split.
 - unfold Finish.top. change (S (sum_on (run empty ys) h 1+sum_on (run empty ys) h 2)<=s).
   cbn [one] in F. exact F.
 - split;[assumption|]. intros u I;specialize (C u I);lia.
Qed.
Print Assumptions read_ready.

Lemma first_zero xs : In 0 xs -> exists a b, xs=a++0::b /\ ~In 0 a.
Proof.
 induction xs as [|x xs IH];intros I;[contradiction|].
 destruct (Nat.eq_dec x 0) as [->|N].
 - exists [],xs;auto.
 - destruct I as [E|I];[contradiction|].
   destruct (IH I) as (a&b&->&U).
   exists (x::a),b. split;[reflexivity|cbn;tauto].
Qed.

Theorem exact_visit h s : s<=tree_size (S h) ->
 (visits h s <-> Plan.room h 0 s).
Proof.
 intro B;split;[|apply visit;assumption].
 intro V. apply (proj1 (@reach_exact _ _ _ 0 (all_below (S h)) B)) in V.
 destruct V as (xs&L&R&O).
 assert (I:In 0 xs) by (apply (run_changed xs empty 0);rewrite R;discriminate).
 destruct (first_zero _ I) as (a&b&->&N).
 apply legal_app in L as [L [[_ [D U]] _]].
 apply (read_ready h s 0 a);[lia|now rewrite Nat.sub_0_r|assumption|exact D| |].
 - intro v. specialize (O v). rewrite split_count in O;lia.
 - apply U. now rewrite run_untouched.
Qed.
Theorem exact_clean h s : 1<=s -> s<=tree_size (S h) ->
 (cleans h s <-> Plan.room h 1 s).
Proof.
 intros A B. split;[|apply clean;assumption].
 destruct s as [|s];[lia|].
 intro V. apply (proj1 (proj2 (@heap_tests (S h) s B))) in V.
 destruct V as (xs&L&N&R&O).
 apply (read_ready h (S s) 1 xs);[lia|replace (S s-1) with s by lia;assumption|assumption|assumption|assumption|].
 pose proof (capacity _ _ _ _ _ L ltac:(unfold held;rewrite filter_empty;lia));lia.
Qed.
Print Assumptions exact_visit.
Print Assumptions exact_clean.
Require Import Packed Totals.
Theorem decides_both cap h s : 1<=s -> s<=tree_size (S h) -> s<=cap ->
 (succeeds cap h 0 s=true <-> visits h s) /\
 (succeeds cap h 1 s=true <-> cleans h s).
Proof.
 intros A B C. rewrite (exact_visit h s B),(exact_clean h s A B).
 split;apply run_test;assumption.
Qed.
Print Assumptions decides_both.
