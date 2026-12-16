(* Lower distances on cards. Count stages by the number of changes
   still to come. A change costs no move, even at a repeated card. *)
From Coq Require Import List Bool Arith Lia.
Require Import ch22_tree_floors TreeView Fold Weave Supply Offers Drawer VisitCards.
Import ListNotations.

Section Checks.
Variables (load:nat->nat) (arrows:nat->list nat) (limit:nat).
Variable price:nat->nat->nat.

Definition move_test stock a c :=
  forallb (fun d=> ((d <? limit) && ((stock <? load d) || (price a d <=? S (price a c))))) (arrows c).

Fixpoint check stock (cs:cuts) :=
  forallb (fun c=>move_test stock (length cs) c &&
    match cs with
    | []=>true
    | (i,_)::r=>(i <? load c) || (price (length r) c <=? price (length cs) c)
    end) (seq 0 limit) &&
  match cs with
  | []=>true
  | (_,s)::r=>check s r
  end.

Inductive trail (endcard:nat) : nat -> nat -> list nat -> Prop :=
| stop : trail endcard endcard 0 []
| more c d t xs : In d (arrows c) -> trail endcard d t xs ->
    trail endcard c (S t) (load d::xs).

Lemma later z c t xs : trail z c t xs ->
  forall d, In d (arrows z) -> trail d c (S t) (xs++[load d]).
Proof.
  induction 1; intros v h.
  - econstructor;[exact h|constructor].
  - simpl. econstructor;[eauto|auto].
Qed.
Lemma forward c t xs : trip 1 (link arrows) load c t xs ->
  exists tail, xs=0::tail /\ trail c 1 t tail.
Proof.
  induction 1.
  - exists [];split;[auto|constructor].
  - destruct IHtrip as [tail [-> path]]. exists (tail++[load d]).
    split;[auto|]. now apply (later _ _ _ _ path).
Qed.
Lemma advance stock cs c d :
  check stock cs=true -> c<limit -> In d (arrows c) -> load d<=stock ->
  d<limit /\ price (length cs) d <= S (price (length cs) c).
Proof.
  intros valid side hit bound.
  destruct cs as [|[i s] cs];cbn [check] in valid;
    apply andb_true_iff in valid as [valid _];
    apply forallb_forall with (x:=c) in valid;try (apply in_seq;lia);
    apply andb_true_iff in valid as [step _];
    apply forallb_forall with (x:=d) in step;auto;
    rewrite andb_true_iff,orb_true_iff,Nat.ltb_lt,Nat.ltb_lt,Nat.leb_le in step;lia.
Qed.

Theorem lower stock cs c z t xs :
  check stock cs=true -> c<limit -> trail z c t xs ->
  stages stock cs (load c::xs) ->
  z<limit /\ price 0 z <= t + price (length cs) c.
Proof.
  induction cs as [|[i s] rest ih] in stock,c,t,xs|-*;
    intros test small path.
  - induction path as [|c d t xs edge path back];intros [bound _].
    + simpl;auto.
    + destruct (advance stock [] c d test small edge (bound _ ltac:(simpl;auto))) as [sd le].
      specialize (back sd ltac:(split;[intros u h;apply bound;now right|auto])).
      lia.
  - induction path as [|c d t xs edge path back];
      intros [bound (pre&b&tail&cut&atmost&holds)];
      destruct pre as [|p u].
    + inversion cut;subst. cbn [check] in test.
      apply andb_true_iff in test as [entries run].
      apply forallb_forall with (x:=z) in entries;[|apply in_seq;lia].
      apply andb_true_iff in entries as [_ drop].
      rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in drop.
      destruct (ih s z 0 [] run small (stop _) holds). lia.
    + inversion cut. destruct u;discriminate.
    + inversion cut;subst. cbn [check] in test.
      apply andb_true_iff in test as [entries run].
      apply forallb_forall with (x:=c) in entries;[|apply in_seq;lia].
      apply andb_true_iff in entries as [_ drop].
      rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in drop.
      destruct (ih s c (S t) _ run small (more _ _ _ _ _ edge path) holds). lia.
    + destruct (advance _ _ _ _ test small edge (bound _ ltac:(simpl;auto))) as [sd le].
      assert (continued:stages stock ((i,s)::rest) (load d::xs)).
      { split;[intros u0 h;apply bound;now right|].
        exists u,b,tail. inversion cut;auto. }
      specialize (back sd continued). lia.
Qed.
End Checks.
Print Assumptions lower.

Theorem numbered h supply g limit price stock cs ms :
  valid h supply g ->
  legal (tree_size h) (heap_kids (tree_size h)) supply empty ms ->
  ordered 0 stock cs ->
  passes stock cs (0::following (tree_size h) empty ms) ->
  1<limit -> weight g 1=0 -> price (length cs) 1=0 ->
  check (weight g) (next g) limit price stock cs=true ->
  exists c, c<limit /\ weight g c=held (tree_size h) (run empty ms) /\
    finish g c=run empty ms 0 /\ price 0 c<=length ms.
Proof.
  intros valid_graph legal_moves sorted fits sides initial free verified.
  destruct (project _ _ _ _ valid_graph legal_moves) as (c&path&count&root).
  destruct (forward _ _ _ _ _ path) as (tail&e&sequence).
  inversion e;subst.
  apply (proj1 (schedule 0 stock cs 0 _ sorted ltac:(lia))) in fits.
  replace 0 with (weight g 1) in fits by auto.
  destruct (lower _ _ _ _ _ _ _ _ _ _ verified sides sequence fits) as [lo hi].
  exists c. repeat split;auto;lia.
Qed.
Print Assumptions numbered.


Module LeafPrice.
Definition table (a c:nat) := if c =? 2 then 1 else 0.
Definition test := check (weight leaves) (next leaves) 3.
Example reached :
  exists c, c<3 /\ weight leaves c=held 1 (run empty [0]) /\
    finish leaves c=run empty [0] 0 /\ table 0 c<=1.
Proof.
  apply (numbered 0 1 leaves 3 table 2 [(0,1)] [0]).
  - apply base.
  - cbn;repeat split; intros; try lia; try contradiction;constructor.
  - simpl;lia.
  - apply (proj2 (schedule 0 2 [(0,1)] 0 [1] ltac:(simpl;lia) ltac:(lia))).
    split;[unfold under;simpl;intuition lia|].
    exists [],0,[1]. repeat split;try lia. unfold under;simpl;intuition lia.
  - lia.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Example bad_edge : test (fun _ c=>if c =? 2 then 2 else 0) 1 []=false.
Proof. reflexivity. Qed.
Example charged_change : test (fun a c=>if a =? 0 then S (table a c) else table a c)
                             2 [(0,1)]=false.
Proof. reflexivity. Qed.
End LeafPrice.
Print Assumptions LeafPrice.reached.
Print Assumptions LeafPrice.bad_edge.
Print Assumptions LeafPrice.charged_change.

(* A sparse second proof can raise the lower price on individual boards
   without materialising the full board graph. For every raised destination
   it must cover ALL incoming moves and any permitted change in place. *)
Section Sparse.
Variables (load:nat->nat) (arrows:nat->list nat) (limit:nat).
Variables base_cost extra:nat->nat->nat.
Definition combined a c:=Nat.max (base_cost a c) (extra a c).
Fixpoint incoming stock (cs:cuts) : Prop :=
  (forall c d,c<limit -> In d (arrows c) -> load d<=stock ->
    extra (length cs) d <= S (combined (length cs) c)) /\
  match cs with
  | []=>True
  | (i,s)::r=>
      (forall c,c<limit -> load c<=i -> extra (length r) c<=combined (length cs) c)
      /\ incoming s r
  end.
Theorem strengthen stock cs :
  check load arrows limit base_cost stock cs=true -> incoming stock cs ->
  check load arrows limit combined stock cs=true.
Proof.
  induction cs as [|[i s] r ih] in stock|-*;intros C [moves changes];
    cbn [check] in *;apply andb_true_iff in C as [every tailcheck];
    apply andb_true_iff;split;try reflexivity.
  3: apply ih;tauto.
  all: apply forallb_forall;intros c inside;
    specialize (proj1 (forallb_forall _ _) every c inside) as entry;
    apply in_seq in inside;apply andb_true_iff in entry as [step drop];
    apply andb_true_iff;split;try reflexivity.
  3: {
    destruct changes as [cost _].
    rewrite orb_true_iff,Nat.ltb_lt,Nat.leb_le in *.
    destruct (le_dec (load c) i) as [ok|no];[|lia].
    specialize (cost c ltac:(lia) ok). unfold combined in *. lia. }
  all: unfold move_test;apply forallb_forall;intros d edge;
    apply forallb_forall with (x:=d) in step;auto;
    rewrite andb_true_iff,orb_true_iff,!Nat.ltb_lt,Nat.leb_le in *;
    destruct (le_dec (load d) stock) as [ok|no];[|lia];
    specialize (moves c d ltac:(lia) edge ok);unfold combined in *;lia.
Qed.
End Sparse.
Print Assumptions strengthen.

Section Projection.
Variables (load weight:nat->nat) (arrows edge:nat->list nat) (limit bound:nat).
Variable price:nat->nat->nat.
Variable label:nat->nat.
Hypotheses (preserve:forall c, c<bound ->
  label c<limit /\ weight c=load (label c))
  (links:forall c d, c<bound -> In d (edge c) ->
    d<bound /\ In (label d) (arrows (label c))).
Theorem pullback stock cs :
  check load arrows limit price stock cs=true ->
  check weight edge bound (fun a c=>price a (label c)) stock cs=true.
Proof.
  induction cs as [|[i s] rest ih] in stock|-*;intros cert;
    cbn [check] in *;apply andb_true_iff in cert as [steps tailcheck];
    apply andb_true_iff;split;try reflexivity.
  3: now apply ih.
  all: apply forallb_forall;intros c idx;apply in_seq in idx;
    destruct (preserve c (proj2 idx)) as [lc use];
    apply forallb_forall with (x:=label c) in steps;try (apply in_seq;lia);
    apply andb_true_iff in steps as [move drop];apply andb_true_iff;split;try reflexivity.
  3: now rewrite use.
  all: unfold move_test;apply forallb_forall;intros d hit;
    destruct (links c d (proj2 idx) hit) as [db arc];
    apply forallb_forall with (x:=label d) in move;auto;
    rewrite (proj2 (preserve d db)),andb_true_iff,Nat.ltb_lt;
    apply andb_true_iff in move;tauto.
Qed.
End Projection.
Print Assumptions pullback.
