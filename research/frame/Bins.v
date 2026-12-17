(* Cut a chain at selected links. A bin carries a penny exactly while a
   label in it survives. The conclusion is the book's clean price. *)
From Coq Require Import List Arith Lia Bool Sorted NArith.
Require Import ch22_mixexact ch22_toll Overlap.
Import ListNotations PairReduction TickCount.
Local Open Scope nat_scope.
Module Bins.

(* All possible lists, one cut per band of L consecutive positions. *)
Fixpoint choices (lo L m:nat) : list (list nat) :=
 match m with
 | 0 => [[]]
 | S n => flat_map (fun i=>map (cons i) (choices (lo+L) L n)) (seq lo L)
 end.

Lemma sizes {A B} (f:A->list B) xs n :
 (forall i,In i xs -> length (f i)=n) -> length (flat_map f xs)=length xs*n.
Proof.
 induction xs as [|x xs IH];cbn;auto. intro H. rewrite app_length,H by auto.
 rewrite IH by auto. reflexivity.
Qed.

Lemma count lo L m : length (choices lo L m)=L^m.
Proof.
 revert lo. induction m;intro lo;cbn;auto.
 erewrite sizes with (n:=L^m);[rewrite seq_length;auto|].
 intros. rewrite map_length;auto.
Qed.

Lemma ranges lo L m C : In C (choices lo L m) ->
  length C=m /\ NoDup C /\ (forall i, In i C -> lo<=i<lo+m*L).
Proof.
 revert lo C. induction m;intros lo C H;cbn in H.
 - destruct H as [<-|[]]. split;auto. split;[constructor|intros i []].
 - apply in_flat_map in H as (i&A&B). apply in_seq in A.
   apply in_map_iff in B as (R&<-&U). destruct (IHm _ _ U) as (V&D&F).
   split;[cbn;lia|]. split.
   + constructor;auto. intro J. specialize (F _ J);lia.
   + intros j [<-|I];cbn;[lia|specialize (F _ I);lia].
Qed.

(* A list of forbidden cuts may differ at every tick. *)
Definition hits (bad:nat->bool) C := length (filter bad C).
Definition losses bad lo L m r :=
 length (filter (fun C=>r<=?hits bad C) (choices lo L m)).

Lemma filter_sum {A B} (f:A->list B) (p:B->bool) (q:A->bool) xs a b :
 (forall i, In i xs ->
   length (filter p (f i)) <= a + (if q i then b else 0)) ->
 length (filter p (flat_map f xs)) <= length xs*a+length (filter q xs)*b.
Proof.
 induction xs as [|x xs IH]; [cbn;lia|].
 intro H. specialize (IH (fun i J=>H i (or_intror J))).
 specialize (H x (or_introl eq_refl)).
 cbn [flat_map]. rewrite filter_app,app_length. cbn [length filter].
 destruct (q x);cbn [length];nia.
Qed.

Lemma cons_count i (f:list nat->bool) xs :
 length (filter f (map (cons i) xs)) =
 length (filter (fun l=>f (i::l)) xs).
Proof.
 induction xs;cbn;auto. destruct (f (i::a));cbn;auto.
Qed.

Lemma bad_count (bad:nat->bool) lo L m r :
 L^r * losses bad lo L m r <= hits bad (seq lo (m*L))^r * L^m.
Proof.
 revert lo r. induction m;intros lo [|r].
 - cbn. lia.
 - unfold losses. cbn. lia.
 - unfold losses. pose proof (filter_length (fun C=>0<=?hits bad C) (choices lo L (S m))) as H. rewrite count in H. rewrite !Nat.pow_0_r. lia.
 - set (A:=losses bad (lo+L) L m (S r)).
   set (B:=losses bad (lo+L) L m r).
   set (u:=hits bad (seq lo L)).
   set (v:=hits bad (seq (lo+L) (m*L))).
   assert (E:hits bad (seq lo (S m*L))=u+v).
   { cbn [Nat.mul]. unfold u,v,hits. now rewrite seq_app,filter_app,app_length. }
   assert (F:losses bad lo L (S m) (S r)<=L*A+u*B).
   { unfold losses at 1. cbn [choices]. eapply Nat.le_trans with (m:=length (seq lo L)*A+length (filter bad (seq lo L))*B);
      [|rewrite seq_length;apply Nat.le_refl].
     apply filter_sum. intros i I.
     rewrite cons_count. unfold A,B,losses,hits. cbn [filter]. destruct (bad i) eqn:D.
     - apply Nat.le_add_l.
     - rewrite Nat.add_0_r. apply Nat.le_refl. }
   rewrite E. pose proof (IHm (lo+L) (S r)) as HA. pose proof (IHm (lo+L) r) as HB.
   fold A v in HA. fold B v in HB.
   assert (G:v^r<=(u+v)^r) by (apply Nat.pow_le_mono_l;lia).
   eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact F|].
   rewrite Nat.mul_add_distr_l.
   eapply Nat.le_trans with (m:=L*(v^S r*L^m)+u*L*(v^r*L^m)).
   + pose proof (Nat.mul_le_mono_l _ _ L HA).
     pose proof (Nat.mul_le_mono_l _ _ (u*L) HB). rewrite (Nat.pow_succ_r' L r) in *. nia.
   + rewrite (Nat.pow_succ_r' v r), (Nat.pow_succ_r' (u+v) r), (Nat.pow_succ_r' L m).
     pose proof (Nat.mul_le_mono_r _ _ ((u+v)*L*L^m) G). nia.
Qed.

Definition excess r (bad:nat->bool) C := r<=?hits bad C.
Definition any r (bs:list (nat->bool)) C := existsb (fun bad=>excess r bad C) bs.

Lemma union_count {A} (p q:A->bool) xs :
 length (filter (fun i=>p i || q i) xs) <= length (filter p xs)+length (filter q xs).
Proof.
 induction xs;[cbn;lia|]. cbn. destruct (p a),(q a);cbn;lia.
Qed.

Lemma avoid L m r b bs :
 (forall bad,In bad bs -> hits bad (seq 1 (m*L))<=b) ->
 length bs*b^r < L^r -> 0<L ->
 exists C, In C (choices 1 L m) /\ forall bad, In bad bs -> hits bad C<r.
Proof.
 intros bound small pos. set (X:=choices 1 L m).
 assert (H:forall ys, incl ys bs ->
  L^r * length (filter (any r ys) X) <= length ys*b^r*L^m).
 { induction ys as [|f ys IH];intro sub.
   - assert (Z:filter (any r []) X=[]).
     { clear sub. induction X;[auto|]. cbn. assumption. }
     rewrite Z. cbn. lia.
   - assert (A:hits f (seq 1 (m*L))<=b) by (apply bound,sub;left;auto).
     specialize (IH (fun x E=>sub x (or_intror E))).
     pose proof (bad_count f 1 L m r) as F.
     pose proof (Nat.mul_le_mono_r _ _ (L^m) (Nat.pow_le_mono_l _ _ r A)) as G.
     eapply Nat.le_trans; [apply Nat.mul_le_mono_l;apply (union_count (excess r f) (any r ys))|].
     unfold losses in F. unfold X, excess in *. cbn [length]. nia. }
 specialize (H bs (incl_refl _)).
 destruct (existsb (fun C=>negb (any r bs C)) X) eqn:E.
 - apply existsb_exists in E as [C [I E]]. exists C. split;auto.
   intros f F. apply Nat.ltb_lt. destruct (hits f C <? r) eqn:Lr;auto.
   apply Nat.ltb_ge in Lr. assert (B:any r bs C=true).
   { apply existsb_exists. exists f. split;[auto|apply Nat.leb_le,Lr]. }
   rewrite B in E. discriminate.
 - assert (Z:length (filter (fun x=>negb (any r bs x)) X)=0).
   { apply length_zero_iff_nil. destruct (filter (fun x=>negb (any r bs x)) X) as [|x xs] eqn:V;auto.
     assert (W:In x (filter (fun x=>negb (any r bs x)) X)) by (rewrite V;left;auto).
     apply filter_In in W as [I D]. exfalso.
     assert (B:existsb (fun C=>negb (any r bs C)) X=true)
       by (apply existsb_exists;exists x;auto). congruence. }
   pose proof (filter_length (any r bs) X) as D.
   rewrite Z,Nat.add_0_r in D. unfold X in *. rewrite D,count in H.
   assert (P:0<L^m) by (pose proof (Nat.pow_nonzero L m ltac:(lia));lia).
   apply (proj1 (Nat.mul_lt_mono_pos_r _ _ _ P)) in small.
   nia.
Qed.

Definition bin (C:list nat) j := S (length (filter (fun i=>i<?j) C)).
Lemma advance C i : NoDup C ->
 bin C (S i) = if in_dec Nat.eq_dec i C then S (bin C i) else bin C i.
Proof.
 unfold bin. induction 1 as [|x C I D IH]; [reflexivity|].
 cbn [filter]. destruct (Nat.eq_dec x i) as [E|E].
 - subst x. destruct (in_dec Nat.eq_dec i C);[contradiction|].
   destruct (in_dec Nat.eq_dec i (i::C));[|exfalso;apply n0;left;auto].
   rewrite Nat.ltb_irrefl, (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _));cbn [length];lia.
 - assert ((x<?S i)=(x<?i)).
   { destruct (x<?S i) eqn:A, (x<?i) eqn:B;try reflexivity;
       (apply Nat.ltb_lt in A||apply Nat.ltb_ge in A);
       (apply Nat.ltb_lt in B||apply Nat.ltb_ge in B);lia. }
   rewrite H. destruct (in_dec Nat.eq_dec i (x::C)) as [[X|X]|X];
   destruct (in_dec Nat.eq_dec i C) as [Y|Y];try contradiction;
   [|exfalso;apply X;right;auto|];destruct (x<?i);cbn [length];lia.
Qed.

Inductive joined (a:list nat) (bad:nat->bool) : nat -> Prop :=
 | anchor i : In i a -> joined a bad i
 | bridge i : joined a bad i -> bad i=true -> joined a bad (S i).

Lemma paid C a bad j : NoDup C -> joined a bad j ->
 In (bin C j) (map (bin C) a ++ map (fun i=>S (bin C i)) (filter bad C)).
Proof.
 intros D H. induction H.
 - apply in_or_app. left. now apply in_map.
 - rewrite advance by assumption. destruct (in_dec Nat.eq_dec i C);auto.
   apply in_or_app. right. apply in_map_iff. exists i. split;[reflexivity|]. apply filter_In. auto.
Qed.

Definition seen n C (R:list N) k :=
 exists j, In j (seq 1 n) /\ live R j /\ bin C j=k.
Definition observes n C R c := forall k, In k c <-> seen n C R k.
Lemma decide_seen n C R k : seen n C R k \/ ~seen n C R k.
Proof.
 let f:=constr:(fun j=> (bin C j=?k) && existsb (fun x=>tb x j) R) in
 destruct (existsb f (seq 1 n)) eqn:E.
 - apply existsb_exists in E as (j&I&J). apply andb_true_iff in J as [A B].
   apply Nat.eqb_eq in A. apply existsb_exists in B. left. exists j. auto.
 - right. intros (j&I&J&K).
   assert (V:existsb (fun j=> (bin C j=?k) && existsb (fun x=>tb x j) R) (seq 1 n)=true).
   { apply existsb_exists. exists j. split;auto. apply andb_true_iff.
     split;[apply Nat.eqb_eq|apply existsb_exists];auto. }
   congruence.
Qed.

Lemma across n C R Q : NoDup C -> ~In 0 C -> pstep R Q 0 ->
 (forall k,seen n C R k <-> seen n C Q k) \/
 exists i, 1<=i /\ (i=1 \/ seen n C R (i-1)) /\
   (forall k, k<>i -> (seen n C R k <-> seen n C Q k)).
Proof.
 intros D pos step. destruct (unchanged _ _ step) as (i&I&G&A).
 assert (off:forall k, (In i (seq 1 n) -> bin C i<>k) ->
   (seen n C R k <-> seen n C Q k)).
 { intros k P. split;intros (j&J&V&K);exists j;split;auto;split;auto.
   - apply A;[intro;subst;tauto|assumption].
   - apply A;[intro;subst;tauto|assumption]. }
 destruct (in_dec Nat.eq_dec i (seq 1 n)) as [W|W];[|left;intro;apply off;tauto].
 assert (enough: (bin C i=1 \/ seen n C R (bin C i-1)) ->
    exists h, 1<=h /\ (h=1 \/ seen n C R (h-1)) /\
      (forall k, k<>h -> (seen n C R k <-> seen n C Q k))).
 { intro H. exists (bin C i). split;[unfold bin;lia|]. split;[exact H|].
   intros k K. apply off. congruence. }
 destruct (Nat.eq_dec i 1) as [E|E];[subst i|destruct G as [H|G];[contradiction|]].
 - right. apply enough. left. rewrite (advance C 0 D). destruct (in_dec Nat.eq_dec 0 C);try contradiction.
   unfold bin. assert (Z:filter (fun k=>k<?0) C=[]).
   { clear - C. induction C as [|x C IH];[reflexivity|]. cbn [filter]. rewrite (proj2 (Nat.ltb_ge x 0) (Nat.le_0_l x)). exact IH. }
   rewrite Z;auto.
 - destruct i as [|j];[lia|]. replace (S j-1) with j in G by lia.
   assert (J:In j (seq 1 n)) by (apply in_seq in W;apply in_seq;lia).
   assert (K:live Q j) by (apply A;[lia|auto]).
   pose proof (advance C j D) as Eq. destruct (in_dec Nat.eq_dec j C).
   + right. apply enough. right. exists j. rewrite Eq. auto with arith.
   + left. intro k. destruct (Nat.eq_dec (bin C j) k) as [<-|B].
     * split;intro;exists j;auto.
     * apply off;congruence.
Qed.

(* The bs list records one set of possible splits per board after a move. *)
Inductive route n p b R : list (nat->bool) -> list N -> Prop :=
 | stop : route n p b R [] R
 | move Q F a bad bs : pstep R Q 0 -> length a<=p ->
    (forall j,In j (seq 1 n) -> live Q j -> joined a bad j) ->
    hits bad (seq 1 (n-1))<=b ->
    route n p b Q bs F -> route n p b R (bad::bs) F.

Lemma follow n p b R bs F (C:list nat) r : route n p b R bs F ->
 NoDup C -> ~In 0 C -> (forall bad, In bad bs -> hits bad C<r) ->
 forall c, good (p+r) c -> observes n C R c ->
 exists ms d,length ms<=length bs /\ play (p+r) c ms 0 d /\ observes n C F d.
Proof.
 intro trail. induction trail as [R|R Q F a bad bs step size covers _ run IH];
   intros D P hit c G T.
 - exists [],c;split;auto. split;[constructor|auto].
 - specialize (IH D P (fun f J=>hit f (or_intror J))).
   specialize (hit bad (or_introl eq_refl)).
   assert (cap:forall d,StronglySorted lt d -> observes n C Q d -> length d<=p+r).
   { intros d SO O. eapply Nat.le_trans with
       (m:=length (map (bin C) a++map (fun j=>S (bin C j)) (filter bad C))).
     - apply NoDup_incl_length;[apply distinct,SO|].
       intros k I. apply O in I as (j&J&V&<-). apply paid;auto.
     - rewrite app_length,!map_length. unfold hits in hit. lia. }
   destruct (across n C R Q D P step) as [flat|(i&I&K&W)].
   { destruct (IH c G (fun k=>iff_trans (T k) (flat k))) as (l&d&L&B&V).
     exists l,d. split;[cbn;lia|auto]. }
   unfold observes in T.
   assert (guard:i=1 \/ In (i-1) c) by (rewrite T;exact K).
   assert (same: observes n C Q c \/ exists m d, mstep (p+r) c m d 0 /\ observes n C Q d).
   { destruct (in_dec Nat.eq_dec i c) as [J|J];destruct (decide_seen n C Q i) as [V|V].
     - left. intro j. destruct (Nat.eq_dec j i) as [->|A];[tauto|rewrite T;auto].
     - right. exists (Unplace i),(del i c). split;[constructor;auto|].
       intro j. rewrite in_del. destruct (Nat.eq_dec j i) as [->|A];[tauto|rewrite T,W;tauto].
     - right. exists (Place i),(ins i c).
       assert (U:observes n C Q (ins i c)).
       { intro j. rewrite in_ins. destruct (Nat.eq_dec j i) as [->|A];[tauto|rewrite T,W;tauto]. }
       split;auto. constructor;auto.
       pose proof (cap _ (sorted_ins i c (proj1 G)) U) as H.
       rewrite length_ins in H by auto. lia.
     - left. intro j. destruct (Nat.eq_dec j i) as [->|A];[tauto|rewrite T;auto]. }
   destruct same as [U|(m&d&M&U)].
   + destruct (IH _ G U) as (l&d&L&B&V). exists l,d;split;[cbn;lia|auto].
   + destruct (IH _ (mstep_good _ _ _ _ _ M G) U) as (l&z&L&B&V).
     exists (m::l),z. split;[cbn;lia|]. split;auto.
     exact (play_cons _ _ _ _ 0 _ 0 _ M B).
Qed.

Theorem smaller n L m p b r s bs F : 0<L -> m*L<n ->
 route n p b (repeat 0%N s) bs F -> clean F n ->
 length bs * b^r < L^r -> exists u, cost (S m) (p+r) u /\ u<=length bs.
Proof.
 intros lp inside trail [_ finish] bound.
 assert (limited:forall bad,In bad bs -> hits bad (seq 1 (m*L))<=b).
 { clear finish bound. induction trail as [|R Q F a bad bs step size cover cap tail IH].
   - intros x [].
   - intros x [<-|I];[|apply IH,I].
     unfold hits in *. replace (n-1) with (m*L+(n-1-m*L)) in cap by lia.
     rewrite seq_app,filter_app,app_length in cap. lia. }
 destruct (avoid L m r b bs limited bound lp) as (C&H&J).
 destruct (ranges _ _ _ _ H) as (size&D&E).
 assert (P:~In 0 C) by (intro K;specialize (E _ K);lia).
 assert (Z:observes n C (repeat 0%N s) []).
 { intro k. split;[intros []|]. intros (j&U&(w&I&V)&_).
   apply repeat_spec in I. subst. rewrite tb_0 in V. discriminate. }
 destruct (follow _ _ _ _ _ _ _ _ trail D P J [] (good_empty _) Z) as (l&d&A&B&V).
 assert (last: bin C n=S m).
 { unfold bin. rewrite <- size. f_equal. apply f_equal.
   clear - E inside. induction C as [|x C IH];auto.
   cbn [filter]. rewrite (proj2 (Nat.ltb_lt x n) ltac:(specialize (E x (or_introl eq_refl));lia)).
   f_equal. apply IH. intros i I. exact (E i (or_intror I)). }
 assert (d=[S m]).
 { apply sorted_ext; [exact (proj1 (play_good _ _ _ _ _ B (good_empty _)))|constructor;constructor|].
   unfold observes in V. unfold tracks in finish. intro k. rewrite V. split.
   - intros (j&_&X&<-). apply finish in X as [<-|[]]. left;auto.
   - intros [<-|[]]. exists n. split;[apply in_seq;lia|]. split;[apply finish;left;auto|auto]. }
 subst d. destruct (proj1 (knill_recursion _ _) _ B) as (u&U&M).
 exists u. split;[assumption|lia].
Qed.

(* A cover can change completely from one board to the next. Only the
   eventual cuts must stay fixed. Labels past n need no cover. *)
Definition near n p D R := exists a:list nat, length a<=p /\
 forall j,1<=j<=n -> live R j -> exists x, In x a /\ x<=j<=x+D.

Inductive local_walk n p D R : nat -> list N -> Prop :=
 | still : local_walk n p D R 0 R
 | more Q t F : pstep R Q 0 -> near n p D Q ->
    local_walk n p D Q t F -> local_walk n p D R (S t) F.

Lemma annotate n p D R t F : local_walk n p D R t F ->
 exists bs, length bs=t /\ route n p (p*D) R bs F.
Proof.
 induction 1 as [|R Q t F step (a&small&cover) rest (bs&B&trail)].
 - exists [];split;[reflexivity|constructor].
 - set (U:=flat_map (fun x=>seq x D) a).
   set (bad:=fun i=>if in_dec Nat.eq_dec i U then true else false).
   exists (bad::bs). split;[cbn;lia|]. econstructor; [exact step|exact small| | |exact trail].
   + intros j J V. apply in_seq in J.
     destruct (cover j ltac:(lia) V) as (x&A&G).
     assert (H:forall i, x<=i<=x+D -> joined a bad i).
     { intro i. induction i;intro I.
       - replace 0 with x by lia. constructor;auto.
       - destruct (Nat.eq_dec (S i) x) as [->|X];[constructor;auto|].
         apply bridge;[apply IHi;lia|]. unfold bad. destruct (in_dec Nat.eq_dec i U);auto.
         exfalso;apply n0. apply in_flat_map. exists x;split;[auto|apply in_seq;lia]. }
     apply H,G.
   + unfold hits. eapply Nat.le_trans with (m:=length U).
     * apply NoDup_incl_length;[apply NoDup_filter,seq_NoDup|].
       intros i I. apply filter_In in I as [_ H]. unfold bad in H.
       destruct (in_dec Nat.eq_dec i U);[auto|discriminate].
     * unfold U. rewrite sizes with (n:=D);[nia|intros;apply seq_length].
Qed.

Theorem local_cost n L m p D r s t F : 0<L -> m*L<n ->
 local_walk n p D (repeat 0%N s) t F -> clean F n ->
 t * (p*D)^r < L^r -> exists u, cost (S m) (p+r) u /\ u<=t.
Proof.
 intros lp inside run finish low.
 destruct (annotate _ _ _ _ _ _ run) as (bs&<-&trail).
 eapply smaller;eauto.
Qed.

Theorem powers s D d e r t F :
 d+r<=s -> 2*s<r*r -> (s+1+e)*D<=2^d -> t<=2^(2*s) ->
 local_walk (2^s) (s+1+e) D (repeat 0%N (s+1)) t F -> clean F (2^s) ->
 exists u,cost (2^(s-(d+r))) (s+1+e+r) u /\ u<=t.
Proof.
 intros A B C T path clear.
 assert (pos:0<2^(d+r)) by (pose proof (Nat.pow_nonzero 2 (d+r) ltac:(lia));lia).
 assert (N:0<2^(s-(d+r))) by (pose proof (Nat.pow_nonzero 2 (s-(d+r)) ltac:(lia));lia).
 assert (E:2^(s-(d+r))*2^(d+r)=2^s).
 { rewrite <- Nat.pow_add_r. f_equal. lia. }
 assert (D1:(2^(s-(d+r))-1)*2^(d+r)<2^s) by nia.
 assert (U:t*((s+1+e)*D)^r<(2^(d+r))^r).
 { eapply Nat.le_lt_trans;[apply Nat.mul_le_mono;[exact T|apply Nat.pow_le_mono_l;exact C]|].
   rewrite <- !Nat.pow_mul_r, <- Nat.pow_add_r.
   apply Nat.pow_lt_mono_r;nia. }
 pose proof (local_cost _ _ _ _ _ _ _ _ _ pos D1 path clear U) as P.
 replace (S (2^(s-(d+r))-1)) with (2^(s-(d+r))) in P by lia. exact P.
Qed.
End Bins.
Print Assumptions Bins.avoid.
Print Assumptions Bins.follow.
Print Assumptions Bins.smaller.
Print Assumptions Bins.local_cost.
Print Assumptions Bins.powers.
