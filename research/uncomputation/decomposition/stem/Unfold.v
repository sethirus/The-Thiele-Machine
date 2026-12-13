(** Keep the original board at the change of capacity. A move of the
    original tree may disappear on folding, but cannot get dearer. *)
From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll Projection Double Footprint StripLock Two.
Import ListNotations.

Lemma lower_image sp C ms w D : gplay laid sp C ms w D ->
 forall B, NoDup B -> BoardFolding.image fold C B ->
 exists ns z E, gplay graph sp B ns z E /\ z<=w /\ BoardFolding.image fold D E.
Proof.
 intros P B N I.
 assert (U:forall v,laid v<>[] -> graph (fold v)<>[]).
 { intros v X. change (StemBoard.graph (fold v)<>[]).
   rewrite correspond. destruct (laid v);[contradiction|discriminate]. }
 assert (feed:forall v u,In u (graph (fold v)) ->
               graph u=[] \/ exists x,In x (laid v) /\ laid x<>[] /\ fold x=u).
 { intros v u A. change (In u (StemBoard.graph (fold v))) in A.
   rewrite correspond in A. apply in_map_iff in A as (x&<-&X).
   destruct (list_eq_dec Nat.eq_dec (laid x) []) as [E|F].
   - left;change (StemBoard.graph (fold x)=[]);rewrite correspond,E;auto.
   - right;exists x;auto. }
 destruct (BoardFolding.image_play laid graph fold U feed _ _ _ _ _ P B N I)
    as (ns&z&E&Q&_&W&R).
 exists ns,z,E;auto.
Qed.

Theorem obstruction :
 (forall i,i<=2 -> stable (layers i)=true) ->
 (forall i,i<2 -> discard (layers i) (layers (S i))=true) ->
 forall C ms w v, gplay laid 7 [] ms w C -> w<=2 -> 138<=v<=146 -> In v C ->
 forall ns D,gplay laid 8 C ns 0 D -> up D.
Proof.
 intros K Q C ms w v P W V I ns D R.
 destruct (lower_image _ _ _ _ _ P [] (NoDup_nil _)) as (a&u&E&G&L&A).
 { intro y. split;[intros []|intros (x&[]&_ )]. }
 destruct (lower_image _ _ _ _ _ R E (gplay_nodup _ _ _ _ _ _ G (NoDup_nil _)) A)
   as (b&z&F&T&Z&B).
 assert (z=0) by lia;subst z.
 assert (J:In v E).
 { apply A;exists v;split;auto. unfold fold.
   rewrite (proj2 (Nat.ltb_ge v 64) ltac:(lia)), (proj2 (Nat.ltb_ge v 100) ltac:(lia));auto. }
 destruct (folded_closed K Q _ _ _ _ G ltac:(lia) V J b F T) as (y&Y&H).
 apply B in Y as (x&X&U). exists x;split;auto.
 assert (low:forallb (fun q=>fold q<?100) (seq 0 100)=true) by (vm_compute;reflexivity).
 destruct (le_dec 100 x);auto. rewrite forallb_forall in low.
 specialize (low x ltac:(apply in_seq;lia));apply Nat.ltb_lt in low;lia.
Qed.

(** Above a true height-five tree, reaching any of squares 39 through
    47 in seven slots for two marks precludes clearing the strip for
    free even in eight slots. No condition on the final tree board. *)
Theorem strip_return_blocked C ms w v :
 gplay laid 7 [] ms w C -> w<=2 -> 138<=v<=146 -> In v C ->
 forall ns D,gplay laid 8 C ns 0 D -> exists x, In x D /\ 100<=x.
Proof.
 apply obstruction.
 - intros [|[|[|i]]] H;[exact stable0|exact stable1|exact stable2|lia].
 - intros [|[|i]] H;[exact discard0|exact discard1|lia].
Qed.
Print Assumptions strip_return_blocked.
