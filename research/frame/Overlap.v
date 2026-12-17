(* One penny for every DISTINCT live label. Even an unrestricted
   zero-erasure clean computation needs at most twice the stock in
   this simulation, after deleting redundant toggles. *)
From Coq Require Import List Arith Lia Bool Sorted NArith.
Require Import ch22_mixexact ch22_toll.
Import ListNotations PairReduction TickCount.
Local Open Scope nat_scope.

Definition live (R:list N) j := exists x, In x R /\ tb x j = true.
Definition fits p R := exists L:list nat, length L <= p /\ forall j, live R j -> In j L.
Definition tracks (R:list N) c := forall j, In j c <-> live R j.

Lemma label x : simple x=true -> exists i, forall j, tb x j=true -> j=i.
Proof.
  intro E. destruct (simple_cases _ E) as [->|[i ->]].
  - exists 0. intro j. rewrite tb_0. discriminate.
  - exists i. intro j. rewrite tb_e. apply Nat.eqb_eq.
Qed.

Lemma pair x : thin x=true -> exists a b, forall j, tb x j=true -> j=a \/ j=b.
Proof.
  unfold thin. rewrite orb_true_iff. intros [H|H];destruct (label _ H) as [i I].
  - exists i,i;auto.
  - exists (lead x),i. intros j J. destruct (Nat.eq_dec j (lead x)) as [->|D];auto.
    right. apply I. rewrite tb_ldiff,tb_e,(proj2 (Nat.eqb_neq _ _) D),J. reflexivity.
Qed.

Lemma twice R : Forall (fun x=>thin x=true) R -> fits (2*length R) R.
Proof.
  induction 1 as [|x R H T [L [B K]]].
  - exists []. split;[auto|intros j [w [[] _]]].
  - destruct (pair _ H) as [a [b A]]. exists (a::b::L).
    split;[cbn;lia|]. intros j [w [[<-|W] J]].
    + specialize (A _ J). cbn. tauto || intuition congruence.
    + right;right. apply K. exists w;auto.
Qed.

Lemma distinct c : StronglySorted lt c -> NoDup c.
Proof.
  induction 1;constructor;auto. intro I. rewrite Forall_forall in *. specialize (H0 _ I). lia.
Qed.

Lemma capacity R c p : fits p R -> StronglySorted lt c -> tracks R c -> length c<=p.
Proof.
  intros (L&B&K) S T. eapply Nat.le_trans;[apply NoDup_incl_length;[now apply distinct|]|exact B].
  intros x X. apply K,T,X.
Qed.

Lemma apart A r B j : live (A++r::B) j <-> live (A++B) j \/ tb r j=true.
Proof.
  unfold live. split.
  - intros [w [I T]]. apply in_app_iff in I as [I|[<-|I]];auto;
    left;exists w;rewrite in_app_iff;auto.
  - intros [[w [I T]]|T].
    + exists w. rewrite in_app_iff in *. cbn. tauto.
    + exists r. rewrite in_app_iff. cbn;auto.
Qed.

Lemma unchanged R Q : pstep R Q 0 ->
 exists i, 1<=i /\ (i=1 \/ live R (i-1)) /\
  (forall j, j<>i -> (live R j <-> live Q j)).
Proof.
  intro step. apply moves_exact,moves_parts in step.
  destruct step as (A&r&B&bit&->&->&gate). cbn [rev app] in gate |- *.
  assert (G:exists k,bit=e k /\ (k=1 \/ 2<=k /\ In (e (k-1)) (A++B))).
  { destruct gate as [E|(k'&K&I&E)];[exists 1|exists k'];auto. }
  destruct G as (i&->&G). exists i. split;[lia|]. split.
  - destruct G as [->|[K I]];auto. right. apply apart. left.
    exists (e (i-1)). rewrite tb_e,Nat.eqb_refl;auto.
  - intros j D. rewrite !apart,tb_xor,tb_e,(proj2 (Nat.eqb_neq _ _) D),xorb_false_r. tauto.
Qed.

Inductive bounded p R : nat -> list N -> Prop :=
 | done : bounded p R 0 R
 | next Q t F : pstep R Q 0 -> fits p Q -> bounded p Q t F -> bounded p R (S t) F.

Lemma follow p R t F : bounded p R t F ->
 forall c, good p c -> tracks R c ->
 exists ms d, length ms<=t /\ play p c ms 0 d /\ tracks F d.
Proof.
  induction 1 as [R|R Q t F step room tail IH]; intros c G T.
  - exists [],c. split;[auto|]. split;[constructor|auto].
  - destruct (unchanged _ _ step) as (i&I&K&W).
    unfold tracks in T.
    assert (guard:i=1 \/ In (i-1) c) by (rewrite T;exact K).
    assert (same: tracks Q c \/ exists m d, mstep p c m d 0 /\ tracks Q d).
    { assert (V:live Q i \/ ~live Q i).
      { unfold live. destruct (existsb (fun x=>tb x i) Q) eqn:E.
        - left. now apply existsb_exists in E.
        - right. intros [w [U V]]. assert (A:existsb (fun x=>tb x i) Q=true)
            by (apply existsb_exists;exists w;auto). congruence. }
      destruct (in_dec Nat.eq_dec i c) as [J|J];destruct V as [V|V].
      - left. intro j. destruct (Nat.eq_dec j i) as [->|D];[tauto|rewrite T;auto].
      - right. exists (Unplace i),(del i c). split;[constructor;auto|].
        intro j. rewrite in_del. destruct (Nat.eq_dec j i) as [->|D];[tauto|rewrite T,W;tauto].
      - right. exists (Place i),(ins i c).
        assert (U:tracks Q (ins i c)).
        { intro j. rewrite in_ins. destruct (Nat.eq_dec j i) as [->|D];[tauto|rewrite T,W;tauto]. }
        split;auto. constructor;auto.
        pose proof (capacity _ _ _ room (sorted_ins i c (proj1 G)) U) as H.
        rewrite length_ins in H by auto. lia.
      - left. intro j. destruct (Nat.eq_dec j i) as [->|D];[tauto|rewrite T;auto]. }
    destruct same as [U|(m&d&M&U)].
    + destruct (IH _ G U) as (l&b&L&P&B). exists l,b;auto.
    + destruct (IH _ (mstep_good _ _ _ _ _ M G) U) as (l&b&L&P&B).
      exists (m::l),b. split;[cbn;lia|]. split;auto.
      exact (play_cons _ _ _ _ 0 _ 0 _ M P).
Qed.

Definition clean F n := Forall (fun x=>simple x=true) F /\ tracks F [n].

Theorem price p s t F n : bounded p (repeat 0%N s) t F -> clean F n ->
 exists u, cost n p u /\ u<=t.
Proof.
  intros B [_ E]. assert (Z:tracks (repeat 0%N s) []).
  { intro j. split;[intros []|]. intros [w [I J]]. apply repeat_spec in I. subst.
    rewrite tb_0 in J. discriminate. }
  destruct (follow _ _ _ _ B [] (good_empty p) Z) as (l&d&L&P&D).
  assert (d=[n]).
  { apply sorted_ext; [exact (proj1 (play_good _ _ _ _ _ P (good_empty p)))|
      constructor;constructor|unfold tracks in D,E;intro j;rewrite D,E;tauto]. }
  subst d. destruct (proj1 (knill_recursion p n) _ P) as (u&C&U). exists u;split;[assumption|lia].
Qed.

(* Strengthen PairReduction.compress at the endpoint. Preserving
   membership of the target alone would not prove a clean finish. *)
Lemma finish R past next : Forall (fun x=>simple x=true) R ->
  cut (masks (remembered R past) next) 0 R=R.
Proof.
  intro H. apply nth_ext with (d:=0%N) (d':=0%N);[apply cut_len|].
  intros i B. rewrite cut_len in B.
  change (reading (cut (masks (remembered R past) next) 0 R) i=reading R i). rewrite cut_read.
  assert (E:simple (reading R i)=true).
  { rewrite Forall_forall in H. apply H,nth_In,B. }
  unfold masks,remembered. cbn [Nat.add]. rewrite E,absorb_r. reflexivity.
Qed.
Theorem compress_clean R t F : path R t F -> Forall (fun x=>simple x=true) F ->
 exists future, (forall i,simple (future i)=true) /\
    (forall i,simple (reading R i)=true -> future i=reading R i) /\
 forall past, (forall i,simple (past i)=true) ->
 exists u, u<=t /\ short_path (cut (masks (remembered R past) future) 0 R) u F.
Proof.
  induction 1 as [R|R Q t F step tail IH0];intro C.
  - exists (remembered R (fun _=>0%N)). split;[apply remember_simple;reflexivity|].
    split;[intros i E;unfold remembered;now rewrite E|].
    intros past P. exists 0. rewrite finish by auto. split;constructor.
  - destruct (IH0 C) as [next [simple_next [remember_next IH]]]. exists (remembered R next). split;[now apply remember_simple|].
    split;[intros i E;unfold remembered;now rewrite E|]. intros past P.
    set (last:=remembered R past). assert (SL:forall i,simple(last i)=true) by (apply remember_simple;auto).
    destruct (IH last SL) as (u&U&run).
    set (mask:=masks last next).
    assert (start:cut (masks last (remembered R next)) 0 R=cut mask 0 R).
    { apply cut_same;intro i. unfold mask,masks,last,remembered.
      destruct (simple (reading R i)); [now rewrite !absorb_r|reflexivity]. }
    assert (finish:cut (masks (remembered Q last) next) 0 Q=cut mask 0 Q).
    { apply cut_same;intro i. unfold mask,masks,remembered. destruct (simple (reading Q i)) eqn:E;auto.
      rewrite (remember_next _ E),absorb_r,absorb_l;auto. }
    assert (preserve:forall i,simple (reading R i)=true -> N.land (reading R i) (mask i)=reading R i).
    { unfold mask,masks,last,remembered. intros i E;rewrite E;apply absorb_r. }
    rewrite finish in run. change (exists u,u<=S t /\ short_path (cut (masks last (remembered R next)) 0 R) u F).
    rewrite start. destruct (project_step _ _ _ step preserve) as [same|move].
    + exists u. rewrite same. repeat split;auto;lia.
    + exists (S u). split;[lia|]. econstructor;[exact move|apply cut_is_thin;auto|exact run].
Qed.

Lemma all_pairs R t F : short_path R t F -> bounded (2*length R) R t F.
Proof.
  induction 1 as [R|R Q t F step H tail IH];[constructor|].
  assert (L:length R=length Q).
  { apply moves_exact,moves_parts in step. destruct step as (A&r&B&v&->&->&_).
    cbn [rev app]. now rewrite !app_length. }
  rewrite L. econstructor;[exact step|apply twice,H|exact IH].
Qed.

Theorem unrestricted s t F n : timed s t F -> clean F n ->
 exists u, cost n (2*s) u /\ u<=t.
Proof.
  intros T C.
  destruct (compress_clean _ _ _ (from_timed _ _ _ T) (proj1 C)) as (future&_&_&A).
  destruct (A (fun _=>0%N) ltac:(reflexivity)) as (l&L&P).
  rewrite cut_zero in P. apply all_pairs in P. rewrite repeat_length in P.
  destruct (price _ _ _ _ _ P C) as (u&U&B). exists u;split;[assumption|lia].
Qed.

Print Assumptions compress_clean.
Print Assumptions price.
Print Assumptions unrestricted.
