(* Fixed random tape. A question is a readout from the surviving state.
   Two different list replies are allowed. All totals below count errors. *)
From Coq Require Import List Bool Arith Lia.
Require Import UniversalCertificationCost.
Import ListNotations.
Definition misses {X} (g:X->bool) xs := length (filter g xs).

Section Count.
Context {X S:Type} (states:list S) (keep:X->S).
Variable starts:list X.
Hypotheses (distinct:NoDup starts) (room:forall x,In x starts -> In (keep x) states).

Lemma at_most (bad:X->bool)
    (one:forall x y, In x starts -> In y starts ->
       bad x=false -> bad y=false -> keep x=keep y -> x=y) :
    length starts <= length states + misses bad starts.
Proof.
  set (good:=fun x=>negb (bad x)).
  assert (nd:NoDup (map keep (filter good starts))).
  { assert (aux:forall l, incl l starts -> NoDup l -> NoDup (map keep (filter good l))).
    { intros l inc h. induction h as [|x l out nd ih];[constructor|].
      cbn [filter]. assert (sm:incl l starts) by (intros u i;apply inc;now right).
      destruct (good x) eqn:a;[|now apply ih].
      constructor;[|now apply ih]. intro hi. apply in_map_iff in hi as [y [e b]].
      apply filter_In in b as [i j]. unfold good in a,j. apply negb_true_iff in a,j.
      assert (y=x) by (apply one;auto;apply inc;now left).
      subst;contradiction. }
    apply aux;auto using incl_refl. }
  assert (bound:length (map keep (filter good starts))<=length states).
  { apply NoDup_incl_length;auto. intros u i. apply in_map_iff in i as [x [<- a]].
    apply room. now apply filter_In in a as [a _]. }
  rewrite map_length in bound.
  assert (partition:forall l,length l=length (filter good l)+misses bad l).
  { unfold misses,good. induction l as [|x l ih];auto. cbn [filter].
    destruct (bad x);simpl;lia. }
  specialize (partition starts);lia.
Qed.
End Count.

Lemma union {X} (f g:X->bool) xs :
  misses (fun x=>f x || g x) xs <= misses f xs + misses g xs.
Proof.
  unfold misses. induction xs as [|x xs ih];[simpl;lia|].
  cbn [filter]. destruct (f x),(g x);simpl;lia.
Qed.

Section Test.
Context {B S:Type} (eqb:B->B->bool) (correct:forall x y,eqb x y=true <-> x=y).
Local Notation X:=((bool*bool)*B)%type.
Variable states:list S.
Variable starts:list X.
Variable encode:X->S.
Variable first second:S->bool.
Hypotheses (nd:NoDup starts) (size:length starts=2*length states)
   (room:forall x,In x starts -> In (encode x) states).
Definition wrong1 (x:X):=xorb (fst (fst x)) (first (encode x)).
Definition wrong2 (x:X):=xorb (snd (fst x)) (second (encode x)).
Definition lost (give:S->B) (x:X):=negb (eqb (snd x) (give (encode x))).
Definition wrong (x:X):=wrong1 x || wrong2 x.

Lemma pair_right x : wrong x=false -> fst x=(first (encode x),second (encode x)).
Proof.
  destruct x as [[a b] w]. unfold wrong,wrong1,wrong2;simpl.
  destruct a,b,(first _),(second _);intuition discriminate.
Qed.

Lemma one_reply give : length states <=
  misses wrong1 starts + misses wrong2 starts + misses (lost give) starts.
Proof.
  pose proof (at_most states encode starts nd room (fun x=>wrong x || lost give x)) as a.
  assert (u:forall x y,In x starts -> In y starts ->
    wrong x || lost give x=false -> wrong y || lost give y=false -> encode x=encode y -> x=y).
  { intros x y _ _ px py e. apply orb_false_iff in px as [px lx], py as [py ly].
    apply pair_right in px,py. unfold lost in lx,ly.
    apply negb_false_iff in lx,ly. apply correct in lx,ly.
    destruct x as [p b],y as [r d]. simpl in *. congruence. }
  specialize (a u). pose proof (union wrong (lost give) starts).
  pose proof (union wrong1 wrong2 starts). unfold wrong in *. lia.
Qed.

(* Divide by twice the number of starts: 2(1-s) + e >= 1/2. *)
Theorem frontier give1 give2 :
  length starts <= 2*(misses wrong1 starts + misses wrong2 starts)
     + misses (lost give1) starts + misses (lost give2) starts.
Proof. pose proof (one_reply give1). pose proof (one_reply give2). lia. Qed.

Theorem no_merge (fixed:forall p u v,encode (p,u)=encode (p,v)->u=v) :
  length states <= misses wrong1 starts + misses wrong2 starts.
Proof.
  pose proof (at_most states encode starts nd room wrong) as a.
  assert (u:forall x y,In x starts -> In y starts ->
    wrong x=false -> wrong y=false -> encode x=encode y -> x=y).
  { intros [p b] [r d] _ _ px py e. apply pair_right in px,py. simpl in *.
    assert (p=r) by congruence. subst r. now apply fixed in e;subst. }
  specialize (a u). pose proof (union wrong1 wrong2 starts). unfold wrong in *. lia.
Qed.
End Test.
Print Assumptions frontier.
Print Assumptions no_merge.

Section Bit.
Context {S:Type} (same:S->S->bool) (ok:forall x y,same x y=true <-> x=y).
Definition pairs:=[(false,false);(false,true);(true,false);(true,true)].
Definition eight:=list_prod pairs [false;true].
Variable encode:((bool*bool)*bool)->S.
Variable first second:S->bool.
Definition merged p:=same (encode (p,false)) (encode (p,true)).
Definition extra (x:(bool*bool)*bool):=merged (fst x) && snd x.

Theorem lost_pairs (states:list S) (cap:length states=4)
    (room:forall x,In x eight -> In (encode x) states) :
  4 <= misses (wrong1 encode first) eight + misses (wrong2 encode second) eight
       + misses merged pairs.
Proof.
  assert (nd:NoDup eight) by (unfold eight,pairs;simpl;repeat constructor;simpl;intuition congruence).
  set (w:=wrong encode first second).
  pose proof (at_most states encode eight nd room (fun x=>w x || extra x)) as a.
  assert (u:forall x y,In x eight -> In y eight ->
    w x || extra x=false -> w y || extra y=false -> encode x=encode y -> x=y).
  { intros [p b] [r d] _ _ px py e.
    apply orb_false_iff in px as [px ax],py as [py ay].
    unfold w in px,py. apply pair_right in px,py. simpl in px,py.
    assert (p=r) by congruence. subst r. unfold extra,merged in ax,ay. simpl in ax,ay.
    destruct b,d;auto.
    - rewrite (proj2 (ok _ _) (eq_sym e)) in ax;discriminate.
    - rewrite (proj2 (ok _ _) e) in ay;discriminate. }
  specialize (a u).
  assert (z:misses extra eight=misses merged pairs).
  { unfold misses,eight,pairs,extra. cbn [list_prod map app filter fst snd].
    repeat match goal with |- context[merged ?p] => destruct (merged p) end; reflexivity. }
  pose proof (union w extra eight). pose proof (union (wrong1 encode first) (wrong2 encode second) eight).
  assert (e:length eight=8) by reflexivity. unfold w,wrong in *. lia.
Qed.
End Bit.

(* For each fixed tail there are eight starts, with the same four
   available settings. In both protocols return the saved list as is. *)
Definition store (overwrite:bool) (x:(bool*bool)*bool) :=
  (fst (fst x),if overwrite then snd (fst x) else snd x).
Definition guess2 (overwrite:bool) (s:bool*bool):=if overwrite then snd s else false.
Theorem endpoints (overwrite:bool) :
  let f:=store overwrite in
  (misses (wrong1 f fst) eight+misses (wrong2 f (guess2 overwrite)) eight,
   misses (lost Bool.eqb f snd) eight) =
   if overwrite then (0,4) else (4,0).
Proof. destruct overwrite;reflexivity. Qed.
Print Assumptions lost_pairs.
Print Assumptions endpoints.

(* Charge a recording run on the whole machine. Only its retained view
   is available after the question is chosen. The charge buys no exception
   to the two-question frontier. *)
Section Handoff.
Context {B S:Type} (eqb:B->B->bool) (correct:forall x y,eqb x y=true <-> x=y).
Local Notation X:=((bool*bool)*B)%type.
Variable machine:CertificationSystem.
Variable initial:X->cs_state machine.
Variable program:X->list (cs_instr machine).
Variable view:cs_state machine->S.
Definition finish x := cs_run machine (program x) (initial x).
Definition retained x := view (finish x).
Theorem paid_frontier (states:list S) (starts:list X)
    (nd:NoDup starts) (size:length starts=2*length states)
    (room:forall x,In x starts -> In (retained x) states)
    (record:forall x,In x starts ->
        cs_cert machine (initial x)=false /\ cs_cert machine (finish x)=true)
    (first second:S->bool) (give1 give2:S->B) :
    (forall x,In x starts -> cs_total_cost machine (program x)>=1) /\
    length starts <= 2*(misses (wrong1 retained first) starts +
                         misses (wrong2 retained second) starts)
     + misses (lost eqb retained give1) starts + misses (lost eqb retained give2) starts.
Proof.
  split.
  - intros x hx. destruct (record x hx) as [a b].
    exact (universal_nfi_any_substrate machine (program x) (initial x) a b).
  - exact (frontier eqb correct states starts retained first second nd size room give1 give2).
Qed.
End Handoff.
Print Assumptions paid_frontier.
