(* Every placement starts a block. A lift in that block belongs to the
   same branch, even when the two branches interleave at other times. *)
From Coq Require Import List Arith Bool Lia Sorting.Permutation.
Require Import ch22_tree_floors Early Fill CleanFill Hills Finish Plan Pending TreeView Assign.
Import ListNotations.

Definition inside n h i := NoDup (places h i) /\
 (forall v, In v (places h i) -> v<n) /\ n<=(i+1)*2^(h+1)-1.
Lemma full h : inside (tree_size h) h 0.
Proof.
 pose proof (all_places h) as P. split.
 - exact (Permutation_NoDup (Permutation_sym P) (seq_NoDup _ _)).
 - split;[intros v I;apply (Permutation_in v P) in I;apply in_seq in I;lia|].
   unfold tree_size;rewrite Nat.mul_1_l;lia.
Qed.
Lemma head h i : In i (places h i).
Proof. destruct h;now left. Qed.
Lemma parts n h i : inside n (S h) i ->
 inside n h (2*i+1) /\ inside n h (2*i+2) /\
 (forall v,In v (places h (2*i+1)) -> ~In v (places h (2*i+2))) /\
 ~In i (places h (2*i+1)++places h (2*i+2)).
Proof.
 intros [N [B R]]. cbn [places] in N,B. inversion N as [|? ? U W];subst.
 destruct (separate _ _ W) as [A [C D]].
 replace (S h+1) with (S (h+1)) in R by lia. rewrite Nat.pow_succ_r in R by lia.
 split;[|split;[|now split]];split;auto;split;try nia;
 intros;apply B;right;apply in_app_iff;auto.
Qed.
Lemma below n h i : inside n h i -> forall v, In v (places h i) ->
 needs (heap_kids n) i v.
Proof.
 induction h as [|h IH] in i|-*;intros B v V.
 - destruct V as [<-|[]];constructor.
 - destruct (parts _ _ _ B) as [L [R _]].
   assert (D:2*i+2<n) by (apply (proj1 (proj2 R));apply head).
   destruct V as [<-|V];[constructor|]. apply in_app_iff in V as [V|V].
   + eapply needs_kid;[|exact (IH _ L v V)].
     unfold heap_kids;rewrite (proj2 (Nat.ltb_lt _ _) D);now left.
   + eapply needs_kid;[|exact (IH _ R v V)].
     unfold heap_kids;rewrite (proj2 (Nat.ltb_lt _ _) D);right;now left.
Qed.
Lemma closed n h i : inside n h i -> forall v, In v (places h i) ->
 forall u,In u (heap_kids n v) -> In u (places h i).
Proof.
 induction h as [|h IH] in i|-*;intros B v V u K.
 - destruct V as [<-|[]]. destruct B as [_ [_ F]]. cbn in F.
   unfold heap_kids in K. destruct (_ <? _) eqn:D;[apply Nat.ltb_lt in D;lia|contradiction].
 - destruct (parts _ _ _ B) as [L [R _]].
   destruct V as [<-|V];right;apply in_app_iff.
   + unfold heap_kids in K. destruct (_ <? _);[|contradiction].
     destruct K as [<-|[<-|[]]];[left|right];apply head.
   + apply in_app_iff in V as [V|V];[left|right];eapply IH;eauto.
Qed.

Lemma local_block n h i p w g b :
 inside n h i -> In w (places h i) ->
 normal (heap_kids n) ((p++w::g)++b) -> run empty p w=false ->
 puts (toggle w (run empty p)) g=[] -> incl (w::g) (places h i).
Proof.
 intros D W N Z P. intros v V.
 destruct (in_dec Nat.eq_dec v (places h i)) as [I|I];auto.
 exfalso.
 assert (F:forall l, (exists u,In u l /\ ~In u (places h i)) ->
     exists t x r, l=t++x::r /\ incl t (places h i) /\ ~In x (places h i)).
 { induction l as [|a l IH];intros [u [U B]];[contradiction|].
   destruct (in_dec Nat.eq_dec a (places h i)) as [A|A].
   - destruct U as [<-|U];[contradiction|].
     destruct (IH ltac:(eauto)) as (t&x&r&E&J&K).
     exists (a::t),x,r. split;[now rewrite E|]. split;[now apply incl_cons|exact K].
   - exists [],a,l. split;[reflexivity|]. split;[apply incl_nil_l|assumption]. }
 destruct (F (w::g) ltac:(eauto)) as (t&x&r&E&J&K).
 assert (T:run empty p x=true).
 { assert (A:In x (w::g)) by (rewrite E;apply in_or_app;right;now left).
   destruct A as [<-|A];[contradiction|].
   pose proof (@no_new _ _ _ P A) as H. unfold toggle in H.
   destruct (Nat.eqb_spec x w);[subst;contradiction|assumption]. }
 assert (Q:quiet (heap_kids n) x t).
 { intros u U. specialize (J u U). split;[congruence|]. intro X.
   apply K;exact (closed _ _ _ D u J x X). }
 specialize (N p t x (r++b) ltac:(rewrite E;now rewrite <- !app_assoc) T Q).
 destruct t as [|a t];inversion E;subst;[contradiction|].
 cbn [puts] in N;rewrite Z in N;discriminate.
Qed.

Lemma end_load h p xs : plan h p xs -> last xs 0=Finish.held p.
Proof.
 induction 1 as [k|h p q x y z k P I Q J W];[reflexivity|].
 unfold finish. rewrite last_app by discriminate.
 rewrite (last_default _ _ 0 (Finish.top p q)).
 apply (proj1 (@give_lifts _ _ (proj1 (proj2 (proj2 (counts k (sound_load P) (sound_load Q))))))).
Qed.


Lemma starts x y z : walk x y z -> x<>[] /\ y<>[] /\ z<>[].
Proof.
 induction 1;split;try discriminate;split;try discriminate;tauto.
Qed.
Lemma last_walk x y z : walk x y z -> last z 0=last x 0+last y 0.
Proof.
 induction 1;[reflexivity| |];
 destruct (starts _ _ _ H) as [X [Y Z]];destruct z;try contradiction.
 - destruct xs;[contradiction|exact IHwalk].
 - destruct ys;[contradiction|exact IHwalk].
Qed.
Lemma leave a b t :
 walk (a::t) [b] ((a+b)::map (fun v=>v+b) t).
Proof.
 induction t as [|u t IH] in a|-*;[constructor|now apply west].
Qed.
Lemma extend x y z : walk x y z -> forall t,
 walk (x++t) y (z++map (fun v=>v+last y 0) t).
Proof.
 induction 1;intro t.
 - apply leave.
 - cbn [app]. apply west. apply IHwalk.
 - cbn [app]. apply east. destruct ys;[inversion H|apply IHwalk].
Qed.

Definition sum_on b h i := tally b (places h i).
Lemma forks b h i : sum_on b (S h) i =
 one (b i)+sum_on b h (2*i+1)+sum_on b h (2*i+2).
Proof.
 unfold sum_on,tally. cbn [places]. rewrite length_filter_cons,filter_app,app_length;lia.
Qed.
Inductive progress (b f:board) : nat->nat->list nat->Prop :=
| unused i : b i=false -> progress b f 0 i [0]
| complete h i x : b i=true ->
   plan h (record_at b f (places h i)) x -> progress b f h i x
| partial h i x y z : b i=false ->
   progress b f h (2*i+1) x -> progress b f h (2*i+2) y ->
   walk x y z -> progress b f (S h) i z.

Lemma last_sum b f h i x : progress b f h i x ->
 last x 0=sum_on b h i.
Proof.
 induction 1.
 - unfold sum_on,tally. cbn [places]. now rewrite length_filter_cons,H.
 - apply (end_load _ _ _ H0).
 - rewrite (last_walk _ _ _ H2),IHprogress1,IHprogress2,forks,H;reflexivity.
Qed.
Lemma idle h i f : progress empty f h i [0].
Proof.
 induction h in i|-*;[apply unused;reflexivity|].
 change (progress empty f (S h) i [0+0]).
 eapply partial;[reflexivity|apply IHh|apply IHh|constructor].
Qed.
Lemma preserve b f h i x : progress b f h i x -> forall d,
 (forall v,In v (places h i) -> b v=d v) -> progress d f h i x.
Proof.
 induction 1;intros d E.
 - apply unused;rewrite <-E;[assumption|apply head].
 - apply complete;[rewrite <-E;[assumption|apply head]|].
   unfold record_at in *. rewrite <-(on_sites _ _ _ E). assumption.
 - eapply partial;[rewrite <-E;[assumption|apply head]| | |exact H2].
   + apply IHprogress1;intros;apply E;right;apply in_app_iff;auto.
   + apply IHprogress2;intros;apply E;right;apply in_app_iff;auto.
Qed.

Lemma found b f h i x : progress b f h i x -> b i=true ->
 plan h (record_at b f (places h i)) x.
Proof. intros P E;inversion P;subst;congruence. Qed.
Lemma present h i : In i (places h i).
Proof. apply head. Qed.

Section Block.
Variables n s:nat.
Variables p g b:list nat.
Variable w:nat.
Let moves := (p++w::g)++b.
Let old := run empty p.
Let spike := toggle w old.
Let now := run empty (p++w::g).
Let final := run empty moves.
Let kids := heap_kids n.
Hypotheses (L:legal n kids s empty moves) (O:once moves) (N:normal kids moves)
 (Z:old w=false) (P:puts spike g=[]) (E:gap_end (p++w::g) b)
 (end_ok:final w=true \/ exists u,In w (kids u) /\ u<>w /\ In u moves).
Lemma remains : now w=true.
Proof. exact (@root_still_down n s kids p g b w L O Z P end_ok). Qed.
Lemma parent_ready : forall u,In u (kids w) -> old u=true.
Proof.
 pose proof L as R. unfold moves in R. apply legal_app in R as [R _].
 apply legal_app in R as [_ [[_ [K _]] _]]. exact K.
Qed.
Lemma fresh : ~In w p.
Proof.
 intro I. apply occ_In in I. specialize (O w).
 unfold moves in O. rewrite !split_count in O. cbn [occ] in O.
 rewrite Nat.eqb_refl in O;cbn [one] in O.
 unfold old in Z. rewrite run_parity in Z. replace (occ p w) with 1 in Z by lia.
 discriminate.
Qed.
Lemma ancestor h i : inside n h i -> In w (places h i) ->
 old i=false /\ (w<>i -> now i=false).
Proof.
 intros D W.
 assert (A:old i=false).
 { destruct (old i) eqn:J;auto. exfalso. apply fresh.
   pose proof L as R. unfold moves in R. apply legal_app in R as [R _].
   apply legal_app in R as [R _].
   eapply closure;[exact R|discriminate| |exact (below _ _ _ D _ W)].
   apply (run_changed p empty i). unfold old in J. rewrite J;discriminate. }
 split;auto. intro Y. unfold now. rewrite run_app,run_cons.
 assert (B:spike i=false).
 { unfold spike,toggle. rewrite (proj2 (Nat.eqb_neq i w) ltac:(congruence)). exact A. }
 rewrite run_untouched;[exact B|]. intro J. pose proof (@no_new _ _ _ P J);congruence.
Qed.
Lemma apart h i : inside n h i -> In w (places h i) ->
 forall v, ~In v (places h i) -> old v=now v /\ old v=spike v.
Proof.
 intros D W v V. split.
 - unfold now. rewrite run_app, run_untouched;[reflexivity|].
   intro J. exact (V (local_block n h i p w g b D W N Z P _ J)).
 - unfold spike,toggle. rewrite (proj2 (Nat.eqb_neq v w) ltac:(congruence));reflexivity.
Qed.


Lemma made h i : inside n (S h) i -> w=i ->
 forall x y z,progress old final h (2*i+1) x -> progress old final h (2*i+2) y ->
 walk x y z -> exists t, progress now final (S h) i (z++t) /\
 forall v, In v t -> v<=sum_on spike (S h) i.
Proof.
 intros D <- x y z X Y W.
 destruct (parts _ _ _ D) as [A [B [C U]]].
 assert (small:2*w+2<n) by (apply (proj1 (proj2 B));apply head).
 assert (K:kids w=[2*w+1;2*w+2]).
 { unfold kids,heap_kids;rewrite (proj2 (Nat.ltb_lt _ _) small);reflexivity. }
 pose proof (found _ _ _ _ _ X (parent_ready (2*w+1) ltac:(rewrite K;now left))) as Q.
 pose proof (found _ _ _ _ _ Y (parent_ready (2*w+2) ltac:(rewrite K;right;now left))) as R.
 set (a:=record_at old final (places h (2*w+1))) in *.
 set (d:=record_at old final (places h (2*w+2))) in *.
 assert (T:forall v, In v (places h (2*w+1)++places h (2*w+2)) ->
    exists r,In r (kids w) /\ needs kids r v).
 { intros v V. apply in_app_iff in V as [I|I].
   - exists (2*w+1);split;[rewrite K;now left|apply (below _ _ _ A);exact I].
   - exists (2*w+2);split;[rewrite K;right;now left|apply (below _ _ _ B);exact I]. }
 destruct (@handoff n s kids (single_parent n) p g b w _ _ L O N Z P E end_ok T)
    as [height step].
 change (sum_on spike (S h) w=Finish.top a d) in height.
 change (record_at now final (places (S h) w)=after (final w) a d) in step.
 exists (Finish.top a d::give (Finish.top a d-Finish.held (after (final w) a d))
    (Finish.held (after (final w) a d))). split.
 - apply complete;[apply remains|]. rewrite step. exact (Plan.fork (final w) Q R W).
 - rewrite height. exact (proj2 (proj2 (give_lifts
   (proj1 (proj2 (proj2 (counts (final w) (sound_load Q) (sound_load R)))))))).
Qed.

Lemma grow h i : inside n h i -> In w (places h i) ->
 forall z,progress old final h i z ->
 exists t,progress now final h i (z++t) /\ forall v,In v t -> v<=sum_on spike h i.
Proof.
 induction h as [|h IH] in i|-*;intros D I z Q;
 destruct (ancestor _ _ D I) as [M F].
 - destruct I as [A|[]];subst i. inversion Q;subst;try congruence.
   exists [1]. assert (J:now w=true) by apply remains.
   split.
   + apply complete;[assumption|].
     change (plan 0 (record_at now final [w]) [0;1]).
     unfold record_at,tally. rewrite !length_filter_cons,J.
     destruct (final w) eqn:U;[exact (Plan.first true)|exact (Plan.first false)].
   + intros v [<-|[]]. unfold sum_on,tally. cbn [places].
     rewrite length_filter_cons. unfold spike,toggle. now rewrite Nat.eqb_refl,Z.
 - inversion Q as [| |? ? x y ? _ X Y W];subst;try congruence.
   destruct (Nat.eq_dec w i) as [E0|E0];[eapply made;eauto|].
   specialize (F E0).
   assert (J:spike i=false).
   { unfold spike,toggle;rewrite (proj2 (Nat.eqb_neq i w) ltac:(congruence));exact M. }
   destruct (parts _ _ _ D) as [A [B [C U]]].
   destruct I as [I|I];[congruence|]. apply in_app_iff in I as [I|I].
   + destruct (IH _ A I _ X) as [t [T H]].
     assert (G:forall v,In v (places h (2*i+2)) -> old v=now v /\ old v=spike v).
     { intros v V;apply (apart _ _ A I v);intro L0;exact (C v L0 V). }
     exists (map (fun v=>v+last y 0) t). split.
     * eapply partial;[exact F|exact T| |apply extend;exact W].
       eapply preserve;[exact Y|intros;apply G;auto].
     * intros v V;apply in_map_iff in V as [u [<- R]].
       rewrite (last_sum _ _ _ _ _ Y),forks,J. specialize (H u R).
       assert (U0:sum_on old h (2*i+2)=sum_on spike h (2*i+2))
         by (apply on_sites;intros;apply G;auto). cbn [one];lia.
   + destruct (IH _ B I _ Y) as [t [T H]].
     assert (G:forall v,In v (places h (2*i+1)) -> old v=now v /\ old v=spike v).
     { intros v V;apply (apart _ _ B I v);exact (C v V). }
     exists (map (fun v=>v+last x 0) t). split.
     * eapply partial;[exact F| |exact T|apply flip,extend,flip;exact W].
       eapply preserve;[exact X|intros;apply G;auto].
     * intros v V;apply in_map_iff in V as [u [<- R]].
       rewrite (last_sum _ _ _ _ _ X),forks,J. specialize (H u R).
       assert (U0:sum_on old h (2*i+1)=sum_on spike h (2*i+1))
         by (apply on_sites;intros;apply G;auto). cbn [one];lia.
Qed.
End Block.
Print Assumptions grow.
