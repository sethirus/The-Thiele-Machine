(* Chapters 8 and 9. Track the last passing check, even when the
   predicate checked differs from the one printed on the box. *)
From Coq Require Import List Arith Bool Lia.
Require Import CountRuns.
Import ListNotations.

Section Desk.
Variable L:Type.
Variable passes:L -> bool.
Inductive move := write (x:L) | test | raise.
Record state := S { item:L; mark:bool; up:bool }.
Definition start x := S x false false.
Definition step (s:state) i :=
  match i with
  | write x => S x false (up s)
  | test => S (item s) (passes (item s) || mark s) (up s)
  | raise => S (item s) (mark s) (up s || mark s)
  end.
Definition price (_:state) (i:move) := match i with write _ => 0 | _ => 1 end.
Definition run x := finish state move step (start x).
Definition total x := cost state move step price (start x).
Lemma append x l i : run x (l++[i]) = step (run x l) i.
Proof.
  unfold run. generalize (start x). clear x.
  intro s. revert s. induction l; intro s; simpl;auto.
Qed.
Theorem machine :
  (forall s i, up s = true -> up (step s i) = true) /\
  (forall s i, up s=false -> up (step s i)=true -> 1 <= price s i) /\
  (forall w, passes w=true ->
    up (start w)=false /\ up (run w [test;raise])=true).
Proof.
  split; [intros [x m []] [];simpl;congruence|].
  split; [intros [x m []] [];simpl;intuition (try discriminate;try lia)|].
  intros w P. split; [reflexivity|]. cbn [run finish step start item up mark]. rewrite P. reflexivity.
Qed.

Definition receipt x l :=
  exists before after, l = before ++ test :: after /\
    passes (item (run x before)) = true /\
    (forall v, ~In (write v) after) /\ item (run x before) = item (run x l).
Lemma keep x l i :
  receipt x l -> (forall v,i <> write v) ->
  item (run x (l++[i])) = item (run x l) -> receipt x (l++[i]).
Proof.
  intros [a [b [E [P [N same]]]]] quiet V. exists a,(b++[i]).
  split; [rewrite E, <-app_assoc;reflexivity|].
  split; [exact P|]. split;[|congruence].
  intros v H. apply in_app_iff in H. destruct H as [H|[H|[]]];[exact (N v H)|exact (quiet v H)].
Qed.
Theorem marked x l : mark (run x l)=true -> receipt x l.
Proof.
  induction l using rev_ind; [discriminate|].
  rewrite append. destruct x0; simpl.
  - discriminate.
  - intro h. apply orb_true_iff in h. destruct h as [P|M].
    + exists l,[]. rewrite append. repeat split;auto.
    + apply keep; [auto|discriminate|rewrite append;reflexivity].
  - intro M. apply keep; [auto|discriminate|rewrite append;reflexivity].
Qed.
Theorem established x l i :
  up (run x l)=false -> up (run x (l++[i]))=true -> receipt x l /\ i=raise.
Proof.
  rewrite append. intros D U. destruct i; simpl in U; rewrite D in U;try discriminate.
  split; [apply marked;exact U|reflexivity].
Qed.
Theorem collision w b : passes w=true ->
  S w false b <> S w true b /\ step (S w false b) test = step (S w true b) test.
Proof. intro P. split; [discriminate|]. simpl. rewrite P. reflexivity. Qed.
Theorem copy x w : passes w=true ->
  run x [write w;test;raise] = S w true true /\ total x [write w;test;raise]=2 /\
  run x [write w;raise]= S w false false /\ total x [write w;raise]=1.
Proof.
  intro P. cbn [run finish step start item up mark]. rewrite P. repeat split.
Qed.
Theorem later x w u : passes w=true -> run x [write w;test;raise;write u] = S u false true.
Proof.
  intro P. cbn [run finish step start item up mark]. rewrite P. reflexivity.
Qed.
End Desk.

Theorem wrong (L:Type) (ok:L->bool) x u : ok u=false ->
  let final := run L (fun _ => true) x [write L u;test L;raise L] in
  up L final=true /\ ok (item L final)=false /\
  receipt L (fun _ => true) x [write L u;test L].
Proof.
  intro P. split;[reflexivity|]. split;[exact P|]. apply marked. reflexivity.
Qed.

Theorem door (X I:Type) (q:X->bool) (step:X->I->X) :
  (forall x i,q x=true -> q (step x i)=true) <->
  (forall x i,Bool.le (q x) (q (step x i))).
Proof. unfold Bool.le;split;intros h x i; specialize (h x i);destruct (q x),(q (step x i));intuition congruence. Qed.

Inductive order := A123 | A132 | A213 | A231 | A312 | A321.
Definition left12 c := match c with A123 | A132 | A312 => true | _ => false end.
Definition first3 c := match c with A312 | A321 => true | _ => false end.
Theorem cards :
  (forall c, left12 c = true <-> In c [A123;A132;A312]) /\
  (forall b, exists c, left12 c = b) /\
  (forall b, exists c, left12 c = true /\ first3 c = b).
Proof.
  split; [intros [];simpl;intuition congruence|].
  split;intros [];[exists A123|exists A213|exists A312|exists A123];auto.
Qed.
