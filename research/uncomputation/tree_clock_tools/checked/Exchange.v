(* Split a visit without assuming that the first branch is the one
   which finishes clean. Costs are attached to real walks, not to a
   particular order of swapping blocks. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch22_tree_floors TreeView Crossing Recover Watch.

Definition blocked s x := forall n p,trip s x n p -> top p=true -> False.
(* At a jump a visit may be possible, but can use every place. *)
Definition pinned s x := forall n p,trip s x n p -> top p=true -> s<=load p.
Lemma advance s x y : pinned s x -> tick x y -> load y<=s -> pinned s y.
Proof. intros B T D n p H. exact (B _ _ (go _ _ _ _ _ T D H)). Qed.
Lemma end_load s p : pinned s p -> top p=true -> s<=load p.
Proof. intro B. apply (B 0 p);constructor. Qed.

Section Split.
Variables k s clean visit:nat.
Local Notation room := (S (S s)).
Local Notation tight := (S s).
Hypothesis solo:forall x, level k x -> load x<=1 -> top x=false -> pinned s x.
Hypothesis first:forall i x,came k room i x -> load x=1 -> top x=true -> clean<=i.
Hypothesis second:forall j y,came k tight j y -> load y<=s -> top y=true -> visit<=j.

(* If the second branch can finish alone in tight space, its extra
   cost pays for rebuilding the first branch's lone penny there. *)
Definition rebuild i x := forall j p,came k tight j p -> load p=1 -> top p=true ->
 exists t,came k tight t x /\ clean+t<=i+j.
Hypothesis gap:forall i x,came k room i x -> load x=1 -> top x=false -> rebuild i x.

Definition finished j:=exists n p,came k tight n p /\ load p=1 /\ top p=true /\ n<=j.
Definition order x y t := exists i j, came k room i x /\ came k tight j y /\ i+j<=t /\
 (clean<=i \/ pinned s y \/ (rebuild i x /\ (pinned s x \/ finished j))).
Definition account x y t := order x y t \/ order y x t.

Lemma start t i x y : came k room i x -> i<=t -> level k y -> load y=0 -> order x y t.
Proof.
 intros X A Y Z. exists i,0. split;[exact X|].
 split;[rewrite (cleared _ _ Y Z);constructor|]. split;[lia|].
 right;left. apply solo;auto;[lia|].
 destruct (top y) eqn:E;[pose proof (paid _ E);lia|auto].
Qed.
Lemma left_move x y t q : order x y t -> tick x q -> load q+load y<=room -> order q y (S t).
Proof.
 intros (i&j&X&Y&D&H) T K.
 assert (Q:came k room (S i) q) by (eapply extend;[exact X|exact T|lia]).
 destruct (Nat.eq_dec (load y) 0) as [Z|Z].
 { eapply start;[exact Q|lia|exact (shape _ _ _ _ Y)|exact Z]. }
 exists (S i),j. split;[exact Q|]. split;[exact Y|]. split;[lia|].
 destruct H as [A|[A|[R B]]];[left;lia|tauto|].
 assert (M:rebuild (S i) q).
 { intros n p P L H. destruct (R n p P L H) as (u&U&N).
   exists (S u). split;[eapply extend;[exact U|exact T|lia]|lia]. }
 destruct (le_dec (load q) s) as [E|E].
 - right;right;split;[exact M|].
   destruct B as [B|B];[left;eapply advance;eauto|tauto].
 - destruct (top y) eqn:A.
   + right;right;split;[exact M|]. right. exists j,y. repeat split;auto;lia.
   + right;left. apply solo;[exact (shape _ _ _ _ Y)|lia|exact A].
Qed.
Lemma right_move x y t q : order x y t -> tick y q -> load x+load q<=room ->
 account x q (S t).
Proof.
 intros (i&j&X&Y&D&H) T K.
 destruct (Nat.eq_dec (load x) 0) as [Z|Z].
 { right. apply (start _ (S j)).
   - eapply extend;[eapply widen;[exact Y|lia]|exact T|lia].
   - lia.
   - exact (shape _ _ _ _ X).
   - exact Z. }
 left. exists i,(S j). split;[exact X|].
 split;[eapply extend;[exact Y|exact T|lia]|]. split;[lia|].
 destruct (le_dec (load q) s) as [E|E].
 - destruct H as [A|[A|[R [B|(n&p&P&L&U&N)]]]];[tauto| |tauto|].
   + right;left. eapply advance;eauto.
   + right;right. split;[exact R|]. right. exists n,p. repeat split;auto;lia.
 - destruct (top x) eqn:A.
   + left. exact (first _ _ X ltac:(lia) A).
   + right;right. split;[exact (gap _ _ X ltac:(lia) A)|].
     left. apply solo;[exact (shape _ _ _ _ X)|lia|exact A].
Qed.

Lemma more x y t q :
 account x y t -> tick x q -> load q+load y<=room -> account q y (S t).
Proof.
 intros [A|A] T K.
 - left;eapply left_move;eauto.
 - apply or_comm. apply (right_move _ _ _ _ A T);lia.
Qed.
Lemma finish x y t : order x y t -> top x=true -> top y=true ->
 S (load x+load y)<=room -> clean+visit<=t.
Proof.
 intros (i&j&X&Y&D&H) A B K.
 pose proof (paid _ A). pose proof (paid _ B).
 destruct H as [H|[H|[R [H|(n&p&P&L&U&N)]]]].
 - pose proof (second _ _ Y ltac:(lia) B);lia.
 - pose proof (end_load _ _ H B).
   pose proof (first _ _ X ltac:(lia) A).
   pose proof (second _ _ Y ltac:(lia) B);lia.
 - pose proof (end_load _ _ H A).
   destruct (R _ _ Y ltac:(lia) B) as (m&M&G).
   pose proof (second _ _ M ltac:(lia) A);lia.
 - destruct (R _ _ P L U) as (m&M&G).
   pose proof (second _ _ M ltac:(lia) A);lia.
Qed.
Theorem split_lower n f : trip room (blank (S k)) n f ->
    top f=true -> S (clean+visit)<=n.
Proof.
  assert (walk:forall m t x y z, account x y t -> trip room (fork false x y) m z ->
      top z=true -> S (clean+visit)<=t+m).
  { induction m as [|m IH];intros t x y z A P H;
      inversion P as [|p q u w T K Y];subst;[discriminate|].
    inversion T;subst;cbn [load one negb] in K.
    - destruct A as [A|A].
      + pose proof (finish _ _ _ A ltac:(eassumption) ltac:(eassumption) ltac:(lia));lia.
      + pose proof (finish _ _ _ A ltac:(eassumption) ltac:(eassumption) ltac:(lia));lia.
    - pose proof (IH _ _ _ _ (more _ _ _ _ A ltac:(eassumption) K) Y H);lia.
    - assert (R:account y x t) by (unfold account in *;tauto).
      match goal with D:tick y ?w |- _ =>
        pose proof (more _ _ _ w R D ltac:(lia)) as B;
        assert (C:account x w (S t)) by (unfold account in *;tauto);
        pose proof (IH _ _ _ _ C Y H);lia end. }
  replace (blank (S k)) with (fork false (blank k) (blank k)).
  - apply (walk n 0). left. apply (start _ 0);[constructor|lia|apply initial|apply initial].
  - change (fork false (blank k) (blank k)=fork false (view k 1 empty) (view k 2 empty)).
    now rewrite !bare.
Qed.
End Split.
Print Assumptions split_lower.
Lemma together s a b n x y m z :
 trip s a n x -> load b=0 ->
 trip y b m z -> load x+y<=s -> top x=true -> top z=true ->
 S (load x+load z)<=s ->
 trip s (fork false a b) (S (n+m)) (fork true x z).
Proof.
 intros T B U D A C K. induction T as [a|a q n x M L T IH].
 - cbn. clear B. induction U as [b|b p m z G F U IH].
   + eapply go;[apply parent;assumption|cbn [load one negb];lia|constructor].
   + eapply go;[apply right_step;exact G|cbn [load one negb];lia|].
     apply IH;auto.
 - cbn. eapply go;[apply left_step;exact M|cbn [load one negb];lia|].
   apply IH;auto.
Qed.
Definition attains k stock limit time :=
 (exists p,came k stock time p /\ load p<=limit /\ top p=true) /\
 (forall n p,came k stock n p -> load p<=limit -> top p=true -> time<=n).

Theorem split_exact k s c r :
 (forall x,level k x -> load x<=1 -> top x=false -> pinned s x) ->
 attains k (S (S s)) 1 c -> attains k (S s) s r ->
 (forall i x,came k (S (S s)) i x -> load x=1 -> top x=false -> rebuild k s c i x) ->
 let N:=tree_size (S k) in let a:=S (S s) in
 (forall ms,legal N (heap_kids N) a empty ms ->
             run empty ms 0=true -> S (c+r)<=length ms) /\
 (exists ms,legal N (heap_kids N) a empty ms /\
             run empty ms 0=true /\ length ms=S (c+r)).
Proof.
 intros H [(x&X&D&A) L] [(y&Y&F&B) M] G N a. split.
 - intros ms T E. pose proof (to_trip (S k) a empty ms
       ltac:(unfold held;rewrite filter_empty;lia) T) as U.
   apply (split_lower k s c r H (fun i p P D H => L i p P (ltac:(lia)) H) M G _ _ U).
   + rewrite roots;exact E.
 - assert (P:trip a (blank (S k)) (S (c+r)) (fork true x y)).
   { change (trip a (fork false (view k 1 empty) (view k 2 empty)) (S (c+r)) (fork true x y)).
     rewrite !bare. unfold a.
     eapply together;[exact X|apply initial|exact Y|lia|exact A|exact B|lia]. }
   destruct (recover (S k) a empty _ _ P) as (ms&T&Z&V).
   exists ms;split;[exact T|]. split;[rewrite <-roots with (h:=S k),V;auto|exact Z].
Qed.
Print Assumptions split_exact.

(* Project out one child. The other child and the parent may have
   changed arbitrarily, but cannot reduce the stock needed here. *)
Lemma parts s n b x y d u v :
 trip s (fork b x y) n (fork d u v) ->
 (exists i,i<=n /\ trip s x i u) /\ (exists j,j<=n /\ trip s y j v).
Proof.
 induction n as [|n IH] in b,x,y|-*;intro T.
 - inversion T;subst. split;exists 0;split;[lia|constructor|lia|constructor].
 - inversion T;subst. match goal with Q:tick _ _ |- _ =>inversion Q;subst end;
   match goal with Z:trip _ _ _ _ |- _ =>
    destruct (IH _ _ _ Z) as [(i&I&X) (j&J&Y)] end;
   cbn [load] in *.
   + split;[exists i|exists j];auto with arith.
   + split;[exists (S i);split;[lia|eapply go;eauto;lia]|exists j;split;auto;lia].
   + split;[exists i;split;auto;lia|exists (S j);split;[lia|eapply go;eauto;lia]].
Qed.

Lemma start_fork k : blank (S k)=fork false (blank k) (blank k).
Proof.
 change (fork false (view k 1 empty) (view k 2 empty)=fork false (blank k) (blank k)).
 now rewrite !bare.
Qed.
Lemma lift_side k s i x : came k s i x ->
 came (S k) s i (fork false x (blank k)) /\ came (S k) s i (fork false (blank k) x).
Proof.
 unfold came. rewrite start_fork. generalize (proj2 (initial k)).
 generalize (blank k). intros b B H.
 assert (join:forall a n,trip s a n x ->
   trip s (fork false a b) n (fork false x b) /\ trip s (fork false b a) n (fork false b x)).
 { intros a n T;clear H;induction T;[split;constructor|].
   destruct IHT as [P Q]. split.
   - eapply go;[apply left_step;eassumption|cbn [load one];lia|exact P].
   - eapply go;[apply right_step;eassumption|cbn [load one];lia|exact Q]. }
 now apply join.
Qed.

Lemma one_spot k x y : level k x -> level k y -> load x=1 -> load y=1 ->
 top x=true -> top y=true -> x=y.
Proof.
 destruct k as [|k];destruct x as [[]|[] a b],y as [[]|[] u v];
 cbn [load level one top];try contradiction;try discriminate;try reflexivity.
 intros [A B] [U V] I J _ _. rewrite (cleared k a A ltac:(lia)),(cleared k b B ltac:(lia)),
  (cleared k u U ltac:(lia)),(cleared k v V ltac:(lia));auto.
Qed.

Definition spot k x j :=
 (forall s i,came k s i x -> exists n p,n<=i /\ came j s n p /\ load p=1 /\ top p=true) /\
 (forall s n p,came j s n p -> load p=1 -> top p=true -> came k s n x).

Lemma address k x : level k x -> load x=1 ->
 exists j,j<=k /\ (top x=false -> j<k) /\ spot k x j.
Proof.
 intros H L. induction k as [|k IH] in x,H,L|-*;
 destruct (top x) eqn:A;
 try (eexists;split;[apply Nat.le_refl|];split;[discriminate|];
      split;[intros s i X;exists i,x;auto|intros s n p P D E;
      rewrite (one_spot _ _ _ H (shape _ _ _ _ P) L D A E);assumption]).
 - destruct x as [[]|[]];cbn [level top load one] in *;intuition discriminate.
 - destruct x as [b|[] x y];try contradiction;try discriminate.
   destruct H as [X Y]. cbn [load one] in L.
   destruct (Nat.eq_dec (load y) 0) as [Z|Z].
   + rewrite (cleared k y Y Z). destruct (IH x X ltac:(lia)) as (j&J&_&F&G).
     exists j;split;[lia|]. split;[lia|]. split.
     * intros s i T. unfold came in T;rewrite start_fork in T.
       destruct (proj1 (parts _ _ _ _ _ _ _ _ T)) as (m&M&U).
       destruct (F s m U) as (n&p&N&P).
       exists n,p;split;[lia|exact P].
     * intros s n p P D E. apply lift_side. exact (G _ _ _ P D E).
   + rewrite (cleared k x X ltac:(lia)). destruct (IH y Y ltac:(lia)) as (j&J&_&F&G).
     exists j;split;[lia|]. split;[lia|]. split.
     * intros s i T. unfold came in T;rewrite start_fork in T.
       destruct (proj2 (parts _ _ _ _ _ _ _ _ T)) as (m&M&U).
       destruct (F s m U) as (n&p&N&P).
       exists n,p;split;[lia|exact P].
     * intros s n p P D E. apply lift_side. exact (G _ _ _ P D E).
Qed.
Print Assumptions address.

Definition clean_clock k s t := attains k s 1 t.
Definition slot_rule k s c d :=
 forall j,j<k -> exists a b,clean_clock j (S (S s)) a /\ clean_clock j (S s) b /\ b+c<=a+d.

Theorem from_slots k s c d :
 clean_clock k (S s) d -> slot_rule k s c d ->
 forall i x,came k (S (S s)) i x -> load x=1 -> top x=false -> rebuild k s c i x.
Proof.
 intros [_ D] H i x X L F j y Y M E.
 destruct (address k x (shape _ _ _ _ X) L) as (r&_&R&A&B).
 destruct (H _ (R F)) as (a&b&[_ U]&[(q&Q&W&P) _]&N).
 destruct (A _ _ X) as (t&p&I&T&Z&O).
 pose proof (U _ _ T ltac:(lia) O).
 pose proof (D _ _ Y ltac:(lia) E). pose proof (paid _ P).
 exists b;split;[exact (B _ _ _ Q ltac:(lia) P)|lia].
Qed.
Print Assumptions from_slots.

(* A reconstruction in the small room suffices at a jump. *)
Lemma can_start k s :
 (forall p,small k s p -> top p=true -> False) ->
 (forall j,j<k -> exists n p,came j s n p /\ load p=1 /\ top p=true) ->
 forall x,level k x -> load x<=1 -> top x=false -> blocked s x.
Proof.
 intros L H x X U A n p T E. apply (L p);[|assumption].
 assert (I:small k s x).
 { destruct (Nat.eq_dec (load x) 0) as [Z|Z];[exact (idle _ _ _ X Z)|].
   destruct (address k x X ltac:(lia)) as (j&_&D&_&F).
   destruct (H j (D A)) as (m&b&B&J&K). exists m;exact (F _ _ _ B J K). }
 clear A E X U. induction T;[assumption|].
 apply IHT. destruct I as (i&Y). exists (S i);eapply extend;eauto.
Qed.

(* In ordinary rooms the smaller branch cannot reach its own root. *)
Lemma wait_case h s : (forall p,small h s p -> top p=true -> False) ->
 forall x,level (S h) x -> load x<=1 -> top x=false -> blocked (S s) x.
Proof.
 intros H x X L F n p T.
 pose proof (single h s _ X L F) as W. clear L F.
 induction T.
 - destruct p as [b|[]];discriminate || contradiction.
 - apply IHT;[eapply same_level;eassumption|].
   eapply keep_waiting;eassumption.
Qed.
Print Assumptions can_start.
Print Assumptions wait_case.

Lemma reverse_tick x y : tick x y -> tick y x.
Proof.
 induction 1.
 - replace (tip b) with (tip (negb (negb b))) by now rewrite negb_involutive. constructor.
 - replace (fork b x y) with (fork (negb (negb b)) x y) by now rewrite negb_involutive.
   constructor;assumption.
 - constructor;auto.
 - constructor;auto.
Qed.
Lemma reverse_path s x n y : trip s x n y -> load x<=s -> trip s y n x.
Proof.
 induction 1;intro L;[constructor|]. eapply extend;[auto|apply reverse_tick;eassumption|auto].
Qed.

Lemma no_clean h s (none:forall p,small h s p -> top p=true -> False) n p :
 came (S h) (S (S s)) n p -> load p=1 -> top p=true -> False.
Proof.
 intros T L A. pose proof (shape _ _ _ _ T) as H.
 pose proof (reverse_path _ _ _ _ T ltac:(rewrite (proj2 (initial (S h)));lia)) as R.
 clear T.
 assert (stay:forall m x y q,level h x -> level h y ->
    small h s x \/ small h s y ->
    trip (S (S s)) (fork true x y) m q -> top q=true).
 { induction m as [|m IH];intros x y q X Y U M;inversion M;subst;[auto|].
   match goal with G:tick _ _ |- _ =>inversion G;subst end; cbn [load one] in *.
   - destruct U;exfalso;eapply none;eassumption.
   - eapply IH;[eapply same_level;[eassumption|exact X]|exact Y| |eassumption].
     eapply keep_small;[exact Y|eassumption|lia|exact U].
   - eapply IH;[exact X|eapply same_level;[eassumption|exact Y]| |eassumption].
     apply or_comm. eapply keep_small;[exact X|eassumption|lia|tauto]. }
 destruct p as [b|[] x y];try contradiction;try discriminate.
 destruct H as [X Y]. cbn [load one] in L.
 pose proof (stay n x y _ X Y (or_introl (idle h s x X ltac:(lia))) R).
 now rewrite start_fork in H.
Qed.
Print Assumptions no_clean.

(* Decide just enough finite walks to turn lower bounds into actual
   witnesses. No assumption that either child job is possible. *)
Import ListNotations.
Fixpoint children (p:picture) : list picture :=
 match p with
 | tip b => [tip (negb b)]
 | fork b x y =>
   (if top x && top y then [fork (negb b) x y] else []) ++
   map (fun z=>fork b z y) (children x) ++ map (fork b x) (children y)
 end.
Lemma children_ok p q : In q (children p) <-> tick p q.
Proof.
 induction p as [b|b x X y Y] in q|-*.
 - cbn. split;[intros [<-|[]];constructor|intro T;inversion T;auto].
 - cbn [children]. rewrite !in_app_iff,!in_map_iff.
   split.
   + intros [I|[(z&<-&I)|(z&<-&I)]].
     * destruct (top x && top y) eqn:A;[|contradiction].
       destruct I as [<-|[]]. apply andb_true_iff in A as [L R];constructor;auto.
     * apply left_step;now apply X.
     * apply right_step;now apply Y.
   + intro T. inversion T;subst.
     * left. replace (top x && top y) with true by (symmetry;apply andb_true_iff;auto). now left.
     * right;left. eexists. split;[reflexivity|apply X;assumption].
     * right;right. eexists. split;[reflexivity|apply Y;assumption].
Qed.

Lemma decide s l n x :
 (exists p,trip s x n p /\ load p<=l /\ top p=true) \/
 (forall p,trip s x n p -> load p<=l -> top p=true -> False).
Proof.
 induction n as [|n IH] in x|-*.
 - destruct (le_dec (load x) l), (top x) eqn:A;
   try (right;intros p T;inversion T;subst;congruence || lia).
   left;exists x;repeat split;auto;constructor.
 - assert (test:forall ys,
     (exists y p,In y ys /\ load y<=s /\ trip s y n p /\ load p<=l /\ top p=true) \/
     (forall y p,In y ys -> load y<=s -> trip s y n p -> load p<=l -> top p=true -> False)).
   { induction ys as [|z zs Z];[right;intros y p I;contradiction|].
     destruct Z as [(y&p&I&A&B)|Z].
     - left;exists y,p;split;[now right|auto].
     - destruct (le_dec (load z) s) as [L|L];[destruct (IH z) as [(p&P&F)|N]|].
       + left;exists z,p;split;[now left|auto].
       + right;intros y p [<-|I];[intros; eapply N;eauto|eapply Z;eauto].
       + right;intros y p [<-|I];[lia|eapply Z;eauto]. }
   destruct (test (children x)) as [(y&p&I&A&B&C)|N].
   + left;exists p. split;[apply children_ok in I;eapply go;eauto|assumption].
   + right;intros p T L H. inversion T;subst. eapply N;[apply children_ok| | | |];eassumption.
Qed.

Lemma bounded k s l n :
 (exists t,attains k s l t) \/
 (forall i p,came k s i p -> load p<=l -> top p=true -> n<=i).
Proof.
 induction n as [|n [H|H]];[right;intros;lia|tauto|].
 destruct (decide s l n (blank k)) as [D|D].
 - left. exists n. split;assumption.
 - right. intros i p X L A. specialize (H i p X L A).
   destruct (Nat.eq_dec i n) as [E|E];[subst i;exfalso;exact (D _ X L A)|lia].
Qed.

(* Even if no prices are supplied, a visit forces the existence of
   both child optima. *)
Theorem factor h s (none:forall p,small h s p -> top p=true -> False) :
 let k:=S h in let a:=S (S (S s)) in let N:=tree_size (S k) in
 forall t,(exists ms,legal N (heap_kids N) a empty ms /\ run empty ms 0=true /\ length ms<=t)
 <->
 exists c r,attains k a 1 c /\ attains k (S (S s)) (S s) r /\ S (c+r)<=t.
Proof.
 intros k a N t.
 assert (G:forall c i x,came k a i x -> load x=1 -> top x=false -> rebuild k (S s) c i x).
 { intros c i x _ _ _ j p Y L A. exfalso. exact (no_clean h s none j p Y L A). }
 assert (H:forall x,level k x -> load x<=1 -> top x=false -> pinned (S s) x).
 { intros x P L U i q Q A. exfalso. exact (wait_case h s none _ P L U i q Q A). }
 split.
 - intros (ms&L&A&D).
   pose proof (to_trip (S k) a empty ms ltac:(unfold held;rewrite filter_empty;lia) L) as T.
   assert (F:top (view (S k) 0 (run empty ms))=true) by now rewrite roots.
   assert (P:forall c r,
     (forall i p,came k a i p -> load p<=1 -> top p=true -> c<=i) ->
     (forall i p,came k (S (S s)) i p -> load p<=S s -> top p=true -> r<=i) ->
     S (c+r)<=t).
   { intros c r X Y.
     pose proof (split_lower k (S s) c r H
       (fun i p I R B=>X i p I ltac:(lia) B) Y (G c) _ _ T F);lia. }
   destruct (bounded k a 1 t) as [(c&C)|C].
   + destruct (bounded k (S (S s)) (S s) t) as [(r&R)|R].
     * exists c,r. split;[exact C|]. split;[exact R|exact (P c r (proj2 C) (proj2 R))].
     * pose proof (P c t (proj2 C) R);lia.
   + pose proof (P t 0 C ltac:(intros;lia));lia.
 - intros (c&r&C&R&D).
   destruct (proj2 (split_exact k (S s) c r H C R (G c))) as (ms&L&A&B).
   exists ms;split;[exact L|]. split;[exact A|lia].
Qed.
Print Assumptions factor.

(* At a jump, a spare on a visit one place down would let us
   visit the parent one place below its minimum. *)
Theorem jump_pin k s d :
 (forall p,small (S k) (S s) p -> top p=true -> False) ->
 clean_clock k (S s) d ->
 (forall j,j<k -> exists n p,came j s n p /\ load p=1 /\ top p=true) ->
 forall x,level k x -> load x<=1 -> top x=false -> pinned s x.
Proof.
 intros none [(z&Z&D&A) _] H x X U F n p T B.
 assert (I:small k s x).
 { destruct (Nat.eq_dec (load x) 0) as [E|E];[exact (idle _ _ _ X E)|].
   destruct (address k x X ltac:(lia)) as (j&_&R&_&G).
   destruct (H j (R F)) as (m&b&V&L&K). exists m;exact (G _ _ _ V L K). }
 assert (P:small k s p).
 { clear U X F B. induction T;[assumption|].
   apply IHT. destruct I as (i&Y). exists (S i);eapply extend;eauto. }
 destruct P as (t&Y).
 destruct (le_dec s (load p)) as [E|E];[assumption|].
 exfalso. apply (none (fork true z p));[|reflexivity].
 exists (S (d+t)). unfold came;rewrite start_fork.
 eapply together;[exact Z|apply initial|exact Y|lia|exact A|exact B|lia].
Qed.
Print Assumptions jump_pin.

Theorem jump k s c d r :
 (forall p,small (S k) (S s) p -> top p=true -> False) ->
 (forall j,j<k -> exists n p,came j s n p /\ load p=1 /\ top p=true) ->
 clean_clock k (S (S s)) c -> clean_clock k (S s) d ->
 attains k (S s) s r -> slot_rule k s c d ->
 let N:=tree_size (S k) in let a:=S (S s) in
 (forall ms,legal N (heap_kids N) a empty ms ->
             run empty ms 0=true -> S (c+r)<=length ms) /\
 (exists ms,legal N (heap_kids N) a empty ms /\
             run empty ms 0=true /\ length ms=S (c+r)).
Proof.
 intros N H C D R G.
 exact (split_exact k s c r (jump_pin _ _ _ N D H) C R (from_slots _ _ _ _ D G)).
Qed.
Print Assumptions jump.
