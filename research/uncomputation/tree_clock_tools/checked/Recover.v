From Coq Require Import Arith Lia Bool List Sorting.Permutation.
Require Import ch22_tree_floors TreeView Crossing.
Import ListNotations.

(* Read a branch in isolation, using its own heap addresses. *)
Lemma read_tick h i b q n :
  NoDup (places h i) -> n <= (i+1)*2^(h+1)-1 ->
  tick (view h i b) q ->
  exists v, In v (places h i) /\
    (forall k, In k (heap_kids n v) -> b k=true) /\
    q=view h i (toggle v b).
Proof.
  revert i q. induction h as [|h IH];intros i q N B T;cbn [view] in T.
  - inversion T;subst. exists i. split;[now left|]. split.
    + unfold heap_kids. change (n <= (i+1)*2-1) in B.
      rewrite (proj2 (Nat.ltb_ge (2*i+2) n) ltac:(lia)). contradiction.
    + cbn [view]. unfold toggle. now rewrite Nat.eqb_refl.
  - cbn [places] in N. inversion N as [|? ? U W];subst.
    destruct (separate _ _ W) as [L [R D]]. rewrite in_app_iff in U.
    cbn [places view]. replace (S h+1) with (S (h+1)) in B by lia.
    rewrite Nat.pow_succ_r' in B. inversion T;subst.
    + exists i. split;[now left|]. split.
      * unfold heap_kids. destruct (_ <? _);[|contradiction].
        rewrite !roots in *. intros k [<-|[<-|[]]];assumption.
      * rewrite !unchanged by tauto. unfold toggle. now rewrite Nat.eqb_refl.
    + destruct (IH (2*i+1) _ L ltac:(nia) ltac:(eassumption)) as (v&V&K&->).
      exists v. split;[right;apply in_app_iff;auto|]. split;[assumption|].
      rewrite (unchanged h (2*i+2)) by (apply D;assumption).
      unfold toggle. now rewrite (proj2 (Nat.eqb_neq i v) ltac:(intros ->;tauto)).
    + destruct (IH (2*i+2) _ R ltac:(nia) ltac:(eassumption)) as (v&V&K&->).
      exists v. split;[right;apply in_app_iff;auto|]. split;[assumption|].
      rewrite (unchanged h (2*i+1)) by (intro A;exact (D v A V)).
      unfold toggle. now rewrite (proj2 (Nat.eqb_neq i v) ltac:(intros ->;tauto)).
Qed.

Lemma put_more n b v : v<n -> b v=false ->
  S (held n b) <= held n (toggle v b).
Proof.
  intros V B. unfold held.
  change (length (v::filter b (seq 0 n))<=length (filter (toggle v b) (seq 0 n))).
  apply NoDup_incl_length.
  - constructor;[intro I;apply filter_In in I as [I A];congruence|apply NoDup_filter,seq_NoDup].
  - intros u [<-|I];apply filter_In; unfold toggle.
    + rewrite Nat.eqb_refl,B. split;[apply in_seq;lia|reflexivity].
    + apply filter_In in I as [I A]. rewrite (proj2 (Nat.eqb_neq u v) ltac:(congruence));auto.
Qed.

Theorem recover h s b t f : trip s (view h 0 b) t f ->
  exists ms, legal (tree_size h) (heap_kids (tree_size h)) s b ms /\
             length ms=t /\ view h 0 (run b ms)=f.
Proof.
  revert b. induction t as [|t IH] in f|-*;intros b P;inversion P as [|p q u z Q A Y];subst.
  - exists []. repeat split.
  - pose proof (all_places h) as G.
    destruct (read_tick h 0 b q (tree_size h)
      (Permutation_NoDup (Permutation_sym G) (seq_NoDup _ _))
      ltac:(unfold tree_size;rewrite Nat.mul_1_l;lia) Q) as (v&I&K&->).
    apply (Permutation_in v G) in I. apply in_seq in I.
    rewrite total_view in A. destruct (IH _ _ Y) as (ms&L&W&F).
    exists (v::ms). split.
    + split;[|assumption]. split;[lia|]. split;[assumption|].
      intro B. pose proof (put_more (tree_size h) b v ltac:(lia) B). lia.
    + rewrite run_cons. simpl length. auto.
Qed.

Lemma lone n b : b 0=true -> held n b=1 ->
  forall u, u<n -> (b u=true <-> u=0).
Proof.
  destruct n as [|n];[intros H U;discriminate|].
  intros H U u I. unfold held in U. cbn [seq filter] in U. rewrite H in U.
  destruct (filter b (seq 1 n)) eqn:E;[|discriminate].
  split;[|intros ->;assumption]. intro A. destruct u;[reflexivity|].
  assert (In (S u) (filter b (seq 1 n))) by (apply filter_In;split;[apply in_seq;lia|exact A]).
  rewrite E in H0. contradiction.
Qed.
Print Assumptions recover.
