(* Trade an entire clean walk on a smaller tree for extra places
   on a larger one. The wide room stays fixed during descent. *)
From Coq Require Import Arith Lia Bool.
Require Import ch22_tree_floors TreeView Fold Crossing Recover Watch Exchange Meeting.
Import Routes.
Module Trade.

Definition clean h s t := exists p,came h s t p /\ load p=1 /\ top p=true.

Lemma widen_clean h s u n : clean h s n -> s<=u -> clean h u n.
Proof.
 intros (x&T&L&A) H. exists x. split;[exact (widen _ _ _ _ _ T H)|auto].
Qed.

(* Both visits must end on the same board. The first clean child
   can take the entire larger room. The other copy gets one less. *)
Lemma assemble h r u slots x a b i j :
 S (S r)<=u -> slots<u -> clean h u a -> clean h slots b ->
 came h slots i x -> came h r j x -> top x=true ->
 clean (S h) u (S (a+i)+(j+b)).
Proof.
 intros B B0 (p&P&L&A) (q&Q&M&D) X Y Z.
 assert (E:p=q) by exact (one_spot h _ _ (shape _ _ _ _ P) (shape _ _ _ _ Q) L M A D).
 subst q.
 assert (K:load x<=r).
 { assert (end_bound:forall y n z,trip r y n z -> load y<=r -> load z<=r).
   { intros y n z T. induction T;auto. }
   exact (end_bound _ _ _ Y ltac:(rewrite (proj2 (initial h));lia)). }
 pose proof (together u _ _ _ _ _ _ _ P (proj2 (initial h)) X ltac:(lia) A Z ltac:(lia)) as F.
 pose proof (reverse_path _ _ _ _ Y ltac:(rewrite (proj2 (initial h));lia)) as R.
 pose proof (reverse_path _ _ _ _ Q ltac:(rewrite (proj2 (initial h));lia)) as U.
 assert (lift:forall s z v n w,trip s z n v -> S (load w+s)<=u ->
   trip u (fork true w z) n (fork true w v)).
 { intros s z v n w T G. induction T;[constructor|].
   eapply go;[apply right_step;eassumption|cbn [load one];lia|auto]. }
 assert (back:forall s z v n,trip s z n v -> S s<=u ->
   trip u (fork true z (blank h)) n (fork true v (blank h))).
 { intros s z v n T G. induction T;[constructor|].
   eapply go;[apply left_step;eassumption|cbn [load one];rewrite (proj2 (initial h));lia|auto]. }
 exists (fork true (blank h) (blank h)). split.
 - unfold came;rewrite start_fork. exact (chain _ _ _ _ _ _ F
      (chain _ _ _ _ _ _ (lift _ _ _ _ p R ltac:(lia)) (back _ _ _ _ U ltac:(lia)))).
 - cbn [load one top]. rewrite (proj2 (initial h));auto.
Qed.

(* A lower bound on the whole clean walk also prices a meeting
   of two paths. This implication needs no interchange hypothesis. *)
Theorem meeting_cost h r a b cost :
 clean h (S (S r)) a -> clean h (S r) b ->
 (forall n,clean (S h) (S (S r)) n -> cost<=n) ->
 forall i j x,came h (S r) i x -> came h r j x -> top x=true ->
 cost<=a+b+1+(i+j).
Proof.
 intros A B H i j x X Y Z.
 pose proof (H _ (assemble h r (S (S r)) (S r) _ _ _ _ _ ltac:(lia) ltac:(lia) A B X Y Z));lia.
Qed.
Print Assumptions meeting_cost.

Definition trade h j s u := forall n m,clean h s n -> clean j u m ->
 exists a b, clean h u a /\ clean j s b /\ a+b<=n+m.

Section Step.
Variables h j r u:nat.
Hypothesis roomy : S (S r)<u.
Hypothesis down : trade h j (S r) u.
Hypothesis impossible:forall n,clean h r n -> False.
Hypothesis hard:forall x,level h x -> load x<=1 -> top x=false -> blocked (r-1) x.

Lemma rearrange x y f t m :
 top x=true -> top y=true -> pair h (S r) False x y f ->
 explain h r True x y t -> clean j u m ->
 exists a b, clean (S h) u a /\ clean j (S (S r)) b /\ a+b<=S(f+t)+m.
Proof.
 intros A B F (i&l&X&Y&K&W) M.
 destruct (W I) as [(v&w&e&V&L&G&P&E)|[D|[D|(v&w&e&V&L&G&P&E)]]].
 - destruct (down v m (ex_intro _ w (conj V (conj L G))) M) as (a&b&C&D&H).
   pose proof (widen_clean _ _ (S (S r)) _ D ltac:(lia)) as J.
   pose proof (reverse_path _ _ _ _ P ltac:(lia)) as Q.
   assert (build:forall p q,came h (S (S r)) p x -> came h (S (S r)) q y ->
      p+q<=f -> exists a b,clean (S h) u a /\ clean j (S (S r)) b /\ a+b<=S(f+t)+m).
   { intros p q T U R.
     assert (N:clean h (S (S r)) (p+e)).
     { exists w. split;[exact (chain _ _ _ _ _ _ T
         (widen (S r) (S (S r)) _ _ _ Q ltac:(lia)))|auto]. }
     exists (S (a+q)+(l+(p+e))),b. split;[exact (assemble h r u (S (S r)) _ _ _ _ _ ltac:(lia) roomy C N U Y B)|].
     split;[auto|lia]. }
   destruct F as [(p&q&T&U&R&_)|(p&q&T&U&R&_)].
   + exact (build _ _ T (widen (S r) (S (S r)) _ _ _ U ltac:(lia)) R).
   + exact (build _ _ (widen (S r) (S (S r)) _ _ _ U ltac:(lia)) T ltac:(lia)).
 - exfalso. apply (D 0 x);[constructor|assumption].
 - exfalso. apply (D 0 y);[constructor|assumption].
 - exfalso. apply (impossible v). exists w;auto.
Qed.

Lemma rise : trade (S h) j (S (S r)) u.
Proof.
 intros n m (z&T&L&A) M.
 destruct (cut_board _ _ hard _ _ T A L) as (x&y&f&t&X&Y&K&F&[R|R]&N).
 - destruct (rearrange _ _ _ _ _ X Y F R M) as (a&b&P&Q&D).
   exists a,b;repeat split;auto;lia.
 - destruct (rearrange _ _ _ _ _ Y X (swap _ _ _ _ _ _ F) R M) as (a&b&P&Q&D).
   exists a,b;repeat split;auto;lia.
Qed.
End Step.
Print Assumptions rise.

Definition miss h s := forall p,small h s p -> top p=true -> False.
Lemma propagate h s : miss h s -> miss (S h) (S s).
Proof.
 intros H p [n T]. exact (wait_case _ _ H _ (proj1 (initial (S h)))
   ltac:(rewrite (proj2 (initial (S h)));lia) ltac:(reflexivity) _ _ T).
Qed.

Lemma staircase b d (obstruction:miss b (b+d)) :
 forall h,b<=h -> miss h (h+d).
Proof.
 intros h. induction h as [|h IH];intro H.
 - assert (E:b=0) by lia. now subst b.
 - destruct (Nat.eq_dec b (S h)) as [->|N];[assumption|].
   exact (propagate _ _ (IH ltac:(lia))).
Qed.

(* d is the excess in the starting obstruction, not in the clean job. *)
Theorem descend b d (obstruction:miss b (b+d)) j u k :
 S b<=j -> j<=k -> k+d+2<=u -> trade k j (k+d+2) u.
Proof.
 intros J. induction k as [|k IH];intros K U;[lia|].
 destruct (Nat.eq_dec (S k+d+2) u) as [E0|N0].
 { subst u;intros n m A B;exists n,m;split;[assumption|];split;[assumption|lia]. }
 destruct (Nat.eq_dec j (S k)) as [->|D].
 { intros n m A B. exists m,n. split;[assumption|]. split;[assumption|lia]. }
 destruct k as [|k];[lia|].
 pose proof (staircase _ _ obstruction k ltac:(lia)) as E.
 specialize (IH ltac:(lia) ltac:(lia)).
 replace (S k+d+2) with (S (S (S (k+d)))) in IH by lia.
 replace (S (S k)+d+2) with (S (S (S (S (k+d))))) by lia.
 apply rise;[lia|exact IH| |].
 - intros n (p&T&L&A). exact (no_clean _ _ E _ _ T L A).
 - replace (S (S (k+d))-1) with (S (k+d)) by lia.
   exact (wait_case _ _ E).
Qed.

Lemma capacity h p : level h p -> S (load p)<=2^(S h).
Proof.
 induction h as [|h IH] in p|-*;destruct p as [b|b x y];try contradiction.
 - destruct b;simpl;lia.
 - intros [A B]. pose proof (IH x A);pose proof (IH y B).
   rewrite Nat.pow_succ_r'. destruct b;cbn [load one];lia.
Qed.

Lemma full h s u n : tree_size h<=s -> clean h u n -> clean h s n.
Proof.
 intros H (p&T&L&A). exists p;split;[|auto].
 unfold tree_size in H. rewrite Nat.add_1_r in H.
 unfold came in *. clear L A. revert T. generalize (proj1 (initial h)).
 generalize (blank h) as x. intros x X T.
 induction T in X|-*;[constructor|]. eapply go;[eassumption| |apply IHT].
   all: match goal with Q:tick _ _ |- _ =>
     pose proof (same_level _ _ _ Q X) as Y;first [exact Y|pose proof (capacity _ _ Y);lia] end.
Qed.

Theorem all_smaller b d k s u :
 miss b (b+d) -> tree_size b<=s -> s=k+d+2 -> s<=u ->
 forall j,j<=k -> trade k j s u.
Proof.
 intros O Z E U j J. destruct (le_dec j b) as [H|H].
 - intros n m A B. exists n,m. split;[eapply widen_clean;eassumption|]. split;[|lia].
   apply (full j s u m);[|assumption].
   unfold tree_size in *. assert (2^(j+1)<=2^(b+1)) by (apply Nat.pow_le_mono_r;lia). lia.
 - subst s. exact (descend b d O j u k ltac:(lia) J U).
Qed.
Print Assumptions all_smaller.

Lemma minimum h s n : clean h s n -> exists a,clean_clock h s a /\ a<=n.
Proof.
 intros (p&P&L&T). destruct (bounded h s 1 (S n)) as [(a&X)|X].
 - exists a;split;[exact X|exact (proj2 X _ _ P ltac:(lia) T)].
 - pose proof (X _ _ P ltac:(lia) T);lia.
Qed.

Lemma realize h s n : clean_clock h s n -> clean h s n.
Proof.
 intros [(x&X&K&A) _]. exists x. pose proof (paid _ A);auto with arith.
Qed.

Theorem compare k j s u n m a b :
 trade k j s u -> clean_clock k s n -> clean_clock k u m ->
 clean_clock j s a -> clean_clock j u b -> a+m<=b+n.
Proof.
 intros H N [_ M] [_ A] B.
 destruct (H n b (realize _ _ _ N) (realize _ _ _ B))
   as (x&y&(p&P&L&T)&(q&Q&D&Y)&E).
 specialize (M _ _ P ltac:(lia) T);specialize (A _ _ Q ltac:(lia) Y);lia.
Qed.

Theorem slots k s c d :
 (forall j,j<=k -> trade k j (S s) (S (S s))) ->
 clean_clock k (S (S s)) c -> clean_clock k (S s) d ->
 (forall j,j<k -> exists n p,came j s n p /\ load p=1 /\ top p=true) ->
 slot_rule k s c d.
Proof.
 intros H C D W j J. destruct (W j J) as (n&p&P&L&T).
 assert (Z:clean j s n) by (exists p;auto).
 destruct (minimum _ _ _ (widen_clean _ _ (S s) _ Z ltac:(lia))) as (b&B&_).
 destruct (minimum _ _ _ (widen_clean _ _ (S (S s)) _ Z ltac:(lia))) as (a&A&_).
 exists a,b. split;[auto|]. split;[auto|].
 exact (compare _ _ _ _ _ _ _ _ (H j ltac:(lia)) D C B A).
Qed.

(* Give reachability at a deadline, without any supplied times.
   The assumptions here concern space alone. *)
Theorem at_jump k s :
 miss (S k) (S s) -> (exists n,clean k (S s) n) ->
 (forall j,j<k -> exists n p,came j s n p /\ load p=1 /\ top p=true) ->
 (forall j,j<=k -> trade k j (S s) (S (S s))) ->
 let a:=S (S s) in let N:=tree_size (S k) in
 forall t,(exists ms,legal N (heap_kids N) a empty ms /\ run empty ms 0=true /\ length ms<=t)
 <->
 exists c r,attains k a 1 c /\ attains k (S s) s r /\ S (c+r)<=t.
Proof.
 intros O (n&Z) W B a N t.
 destruct (minimum _ _ _ Z) as (d&D&_).
 destruct (minimum _ _ _ (widen_clean _ _ a _ Z ltac:(unfold a;lia))) as (c&C&_).
 pose proof (slots _ _ _ _ B C D W) as G.
 pose proof (jump_pin _ _ _ O D W) as H.
 split.
 - intros (ms&L&A&K).
   pose proof (to_trip (S k) a empty ms ltac:(unfold held;rewrite filter_empty;lia) L) as T.
   assert (F:top (view (S k) 0 (run empty ms))=true) by now rewrite roots.
   destruct (bounded k (S s) s t) as [(r&R)|R].
   + exists c,r;split;[exact C|]. split;[exact R|].
     pose proof (proj1 (jump _ _ _ _ _ O W C D R G) _ L A);lia.
   + pose proof (split_lower k s c t H
        (fun i p I D0 E=>proj2 C i p I ltac:(lia) E) R (from_slots _ _ _ _ D G) _ _ T F);lia.
 - intros (v&r&V&R&K).
   destruct (proj2 (jump _ _ _ _ _ O W V D R (slots _ _ _ _ B V D W))) as (ms&L&A&E).
   exists ms;split;[exact L|]. split;[exact A|lia].
Qed.
Print Assumptions at_jump.
End Trade.
