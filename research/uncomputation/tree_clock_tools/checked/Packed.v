(* Execute the table recursion with finite lists of corners. *)
From Coq Require Import Arith Bool Lia List.
Require Import Weave Hills Match Finish Prune.
Import ListNotations.
Set Implicit Arguments.
Require Import Corners.
Definition leaf_row k := Row (Load 1 k) [(1,1)].
Lemma leaf_exact k : models (leaf_row k) (describe (Load 1 k) [0;1]).
Proof.
 split;[reflexivity|]. intros i u. cbn [leaf_row describe highs ask].
 split.
 - intros (p&[<-|[]]&H&K). cbn in H,K.
   exists 1;split;[|assumption]. exists [0],[1];simpl;intuition lia.
 - intros (v&(prefix&tail&E&I&L)&D).
   assert (J:In v [0;1]) by (rewrite E;apply in_or_app;auto).
   specialize (L v I). exists (1,1);simpl in J|-*;intuition lia.
Qed.

Definition place a l :=
 if existsb (fun b=>prefer_row b a) l then l
 else a::filter (fun b=>negb (prefer_row a b)) l.
Definition reduce l := fold_right place [] l.
Definition candidates l :=
 flat_map (fun a=>flat_map (fun b=>[put_top false a b;put_top true a b]) l) l.

Lemma in_candidates c l : In c (candidates l) <->
 exists a b keep, In a l /\ In b l /\ c=put_top keep a b.
Proof.
 unfold candidates. split.
 - intro H. apply in_flat_map in H as (a&I&J).
   apply in_flat_map in J as (b&J&[E|[E|[]]]).
   + exists a,b,false;auto.
   + exists a,b,true;auto.
 - intros (a&b&k&I&J&->). apply in_flat_map. exists a;split;auto.
   apply in_flat_map. exists b;split;auto. destruct k;simpl;auto.
Qed.

Definition faithful l table :=
 forall a, In a l -> exists p,In p table /\ models a p.
Definition adequate s l table :=
 forall p, In p table -> fits s p ->
 exists a q, In a l /\ models a q /\ cheaper q p.

Lemma drop_ok l table :
 faithful l table ->
 faithful (reduce l) table /\
 forall a p, In a l -> models a p ->
 exists b q,In b (reduce l) /\ models b q /\ cheaper q p.
Proof.
 induction l as [|r l IH];intros F.
 - split;[exact F|contradiction].
 - destruct (IH (fun a I=>F a (in_cons _ _ _ I))) as [U V].
   destruct (F r (in_eq _ _)) as (x&X&A).
   replace (reduce (r::l)) with (place r (reduce l)) by reflexivity. unfold place.
   destruct (existsb (fun b=>prefer_row b r) (reduce l)) eqn:E.
   + split;[exact U|]. intros a p [<-|H] P;[|now apply V with a].
     apply existsb_exists in E as (b&B&D). destruct (U b B) as (q&I&Q).
     exists b,q;split;[auto|]. split;[auto|]. apply (compare_rows Q P);auto.
   + split.
     * intros a [<-|H];[exists x;auto|apply U;now apply filter_In in H as [H _]].
     * intros a p [<-|H] P.
       -- exists r,p;split;[now left|auto using same].
       -- destruct (V a p H P) as (b&q&I&M&C).
          destruct (prefer_row r b) eqn:D.
          ++ exists r,x. split;[now left|]. split;[auto|].
             eapply through;[apply (compare_rows A M);exact D|exact C].
          ++ exists b,q. split;[right;apply filter_In;rewrite D;auto|auto].
Qed.

Fixpoint packed s h :=
 match h with
 | 0=>[leaf_row 0;leaf_row 1]
 | S m=>reduce (filter (fun r=>under s (highs r)) (candidates (packed s m)))
 end.

Theorem tables s h :
 faithful (packed s h) (all_rows h) /\ adequate s (packed s h) (all_rows h).
Proof.
 induction h as [|h [A B]].
 - split.
   + intros a [<-|[<-|[]]].
     * exists (describe (Load 1 0) [0;1]);split;[now left|apply leaf_exact].
     * exists (describe (Load 1 1) [0;1]);split;[now right;left|apply leaf_exact].
   + intros p [<-|[<-|[]]] F.
     * exists (leaf_row 0),(describe (Load 1 0) [0;1]);split;[now left|auto using leaf_exact,same].
     * exists (leaf_row 1),(describe (Load 1 1) [0;1]);split;[now right;left|auto using leaf_exact,same].
 - set (l:=filter (fun r=>under s (highs r)) (candidates (packed s h))).
   assert (T:faithful l (all_rows (S h))).
   { intros r I. apply filter_In in I as [J _].
     apply in_candidates in J as (a&b&k&U&V&->).
     destruct (A a U) as (x&X&P). destruct (A b V) as (y&Y&Q).
     exists (join k x y);split;[apply in_pairs;exists x,y,k;auto|now apply put_top_exact]. }
   destruct (drop_ok T) as [D E]. split;[exact D|].
   intros p I F. apply in_pairs in I as (x&y&k&X&Y&->).
   destruct (child_fits F) as [U V].
   destruct (B x X U) as (a&u&G&M&C). destruct (B y Y V) as (b&v&H&N&K).
   assert (VU:valid_card u).
   { destruct (A a G) as (w&W&J). unfold valid_card. rewrite <-(proj1 M),(proj1 J). now apply (@valid_rows h). }
   assert (VV:valid_card v).
   { destruct (A b H) as (w&W&J). unfold valid_card. rewrite <-(proj1 N),(proj1 J). now apply (@valid_rows h). }
   pose proof (join_less k VU VV (@valid_rows h x X) (@valid_rows h y Y) C K) as R.
   pose proof (put_top_exact k M N) as Z.
   assert (P:In (put_top k a b) l).
   { apply filter_In;split.
     - apply in_candidates;exists a,b,k;auto.
     - apply (screen_exact s Z). eapply substitute_fit;eauto. }
   destruct (E _ _ P Z) as (c&q&J&W&L).
   exists c,q;split;[exact J|]. split;[auto|eapply through;eauto].
Qed.
Print Assumptions tables.

Definition try_pair spare s a b :=
 same_kind (load_now a) && same_kind (load_now b) &&
 (top (load_now a) (load_now b)<=?s) &&
 forallb (fun p=>snd p+spare<=?s) (interleave a b).
Definition succeeds limit h spare s :=
 let l:=packed limit h in
 existsb (fun a=>existsb (try_pair spare s a) l) l.

Lemma try_pair_ok spare s a b x y :
 models a x -> models b y ->
 (try_pair spare s a b=true <-> accepts spare s x y).
Proof.
 intros P Q. unfold try_pair,accepts,same_kind,stays.
 rewrite !andb_true_iff,forallb_forall,(proj1 P),(proj1 Q), !Nat.eqb_eq,Nat.leb_le.
 assert (J:(forall p, In p (interleave a b) -> (snd p+spare<=?s)=true) <->
           forall t, joint x y 0 t -> t+spare<=s).
 { split.
   - intros H t R. apply (merge_exact 0 t P Q) in R as (p&I&L&U).
     specialize (H p I). apply Nat.leb_le in H;lia.
   - intros H p I. apply Nat.leb_le,H. apply (merge_exact 0 _ P Q).
     exists p;auto using Nat.le_0_l. }
 rewrite J;tauto.
Qed.

Theorem decides limit h spare s : s<=limit ->
 (succeeds limit h spare s=true <-> possible spare s (all_rows h)).
Proof.
 intros L. unfold succeeds;rewrite existsb_exists.
 destruct (tables limit h) as [A B]. split.
 - intros (a&I&H). apply existsb_exists in H as (b&J&T).
   destruct (A a I) as (x&X&P). destruct (A b J) as (y&Y&Q).
   exists x,y;split;[auto|]. split;[auto|]. now apply (try_pair_ok spare s P Q).
 - intros (x&y&X&Y&R&S&T&U).
   assert (J:fits limit x /\ fits limit y).
   { split;intros t D;assert (G:joint x y 0 t) by (unfold joint;auto);
     specialize (U _ G);lia. }
   destruct (B x X (proj1 J)) as (a&u&I&P&C).
   destruct (B y Y (proj2 J)) as (b&v&F&Q&D).
   exists a;split;[auto|apply existsb_exists]. exists b;split;[auto|].
   apply (try_pair_ok spare s P Q).
   destruct (proj1 C) as [G [M _]]. destruct (proj1 D) as [H [N _]].
   unfold accepts; split;[now apply G|]. split;[now apply H|].
   split;[unfold top in *;lia|]. intros t W. apply U. eapply joint_less;eauto.
Qed.
Print Assumptions decides.
