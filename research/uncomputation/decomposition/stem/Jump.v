(** A marked reach of the tall tree would have to pass square 47 of
    the folded foot before reaching square 62. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll TreeHome TreePrices FirstJump Second Mixed
 Layout LongLayout Projection Double Two StepProof.
Import ListNotations TriangleFive.

Definition layer i := match i with 0=>two0 | 1=>two1 | _=>two2 end.
Lemma bottom : admits (layer 0) [].
Proof. vm_compute;reflexivity. Qed.
Lemma none i : i<=2 -> follow 0 true (layer i)=Leaf false.
Proof. destruct i as [|[|i]];intros _;vm_compute;reflexivity. Qed.

Lemma folded47 ms w D : gplay laid 7 [] ms w D -> In 146 D ->
  exists ns z E, gplay graph 7 [] ns z E /\ z<=w /\ In 146 E.
Proof.
  intros P I.
  assert (N:forall v,laid v<>[] -> graph (fold v)<>[]).
  { intros v X. change (StemBoard.graph (fold v)<>[]).
    rewrite correspond. destruct (laid v);[contradiction|discriminate]. }
  assert (feed:forall v u,In u (graph (fold v)) ->
               graph u=[] \/ exists x,In x (laid v) /\ laid x<>[] /\ fold x=u).
  { intros v u U. change (In u (StemBoard.graph (fold v))) in U.
    rewrite correspond in U. apply in_map_iff in U as (x&<-&X).
    destruct (list_eq_dec Nat.eq_dec (laid x) []) as [E|F].
    - left;change (StemBoard.graph (fold x)=[]);rewrite correspond,E;auto.
    - right;exists x;auto. }
  destruct (BoardFolding.image_play laid graph fold N feed _ _ _ _ _ P [] (NoDup_nil _))
    as (ns&z&E&Q&_&B&R).
  { intro y. split;[intros []|intros (x&[]&_ )]. }
  exists ns,z,E. split;[exact Q|]. split;[exact B|]. apply R. exists 146;split;[exact I|reflexivity].
Qed.

Lemma cut_to_table :
 (forall i,i<=2 -> stable (layer i)=true) ->
 (forall i,i<2 -> discard (layer i) (layer (S i))=true) ->
 ~play_to 5 62 2.
Proof.
 intros keep charge G.
 destruct (at_47 G) as (ms&w&D&P&cost&hit).
 destruct (folded47 _ _ _ P hit) as (ns&z&E&Q&B&R).
 exact (avoided layer keep charge none [] ns z E Q (Nat.le_0_l _) 0 ltac:(lia) bottom R).
Qed.

Lemma simultaneous_lower h w z :
 5<=h -> exact_at h -> paid_trip h w z -> price h<=w /\ 1<=z.
Proof.
 intros H bound P. split;[|exact (proj2 (both_floors h w z H P))].
 destruct P as (D&ms&down&R&G&_).
 exact (proj2 bound ms w D G R).
Qed.

Lemma exact_return h : (5<=h<=43 \/ 67<=h<=68) -> exact_at h ->
 paid_trip h (price h) 1 /\
 forall w z,paid_trip h w z -> price h<=w /\ 1<=z.
Proof.
 intros [low|high] bound;[apply return_through_43;exact low|].
 split;[|intros w z;apply (simultaneous_lower h w z ltac:(lia) bound)].
 destruct (return_bounds h ltac:(lia)) as (w&z&T&Z&low&middle&upper&_).
 pose proof (simultaneous_lower h w z ltac:(lia) bound T) as lower.
 assert (price h=h-3).
 { unfold price. rewrite (proj2 (Nat.leb_gt h 4) ltac:(lia)), (proj2 (Nat.leb_gt h 35) ltac:(lia)), (proj2 (Nat.leb_gt h 66) ltac:(lia));auto. }
 assert (price h=w) by lia. rewrite H0;replace 1 with z by lia;exact T.
Qed.

Lemma attained h : 1<=h -> exact_at h ->
 (forall s ms w D,gplay (tpreds h) s [] ms w D -> In 1 D -> h+2<=s) /\
 (exists ms D,gplay (tpreds h) (h+2) [] ms (price h) D /\ In 1 D) /\
 floor_at h (price h).
Proof.
 intros H [(ms&w&D&P&L&R&_) bound].
 split.
 - intros s a z B G I. exact (a_tree_takes_two_more_than_its_height h s a z B H G I).
 - split;[|exact bound]. specialize (bound ms w D P R).
   exists ms,D;replace (price h) with w by lia;auto.
Qed.

Theorem no_two_mark_foot : ~play_to 5 62 2.
Proof.
 apply cut_to_table.
 - intros [|[|[|i]]] H;[exact stable0|exact stable1|exact stable2|lia].
 - intros [|[|i]] H;[exact discard0|exact discard1|lia].
Qed.

Theorem prices_through_133 h : 1<=h<=133 -> exact_at h.
Proof. exact (all_prices_if_foot no_two_mark_foot h). Qed.

Theorem last_penny h : 1<=h<=133 ->
 (forall s ms w D,gplay (tpreds h) s [] ms w D -> In 1 D -> h+2<=s) /\
 (exists ms D,gplay (tpreds h) (h+2) [] ms (price h) D /\ In 1 D) /\
 floor_at h (price h).
Proof.
 intro H. exact (attained h (proj1 H) (prices_through_133 h H)).
Qed.

Theorem both_legs h : 5<=h<=43 \/ 67<=h<=68 ->
 paid_trip h (price h) 1 /\
 forall w z,paid_trip h w z -> price h<=w /\ 1<=z.
Proof.
 intro H;exact (exact_return h H (prices_through_133 h ltac:(lia))).
Qed.

Print Assumptions no_two_mark_foot.
Print Assumptions prices_through_133.
Print Assumptions last_penny.
Print Assumptions both_legs.
