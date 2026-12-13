(** The zero and one-mark invariants also separate two obstacles to getting
    down to a single penny. The lone root is outside both sets. Every
    other singleton is in the free component, which cannot see the root. *)
From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll StemBoard Upper Checks Projection StemProof Track Layout.
Import ListNotations TriangleFive.

Lemma no_lone_root : ~ accepts inv0 [1] /\ ~ accepts inv1 [1].
Proof. vm_compute;split;discriminate. Qed.

Lemma one_mark_board ms w D :
  gplay graph 7 [] ms w D -> w<=1 -> accepts inv0 D \/ accepts inv1 D.
Proof.
  intro P.
  enough (forall C ms w D, gplay graph 7 C ms w D -> length C<=7 ->
          accepts inv0 C -> w<=1 -> accepts inv0 D \/ accepts inv1 D) as go.
  { exact (go _ _ _ _ P (Nat.le_0_l _) start). }
  clear P ms w D.
  intros C ms w D G;induction G as [C|C m B k ms w D H R IH];intros size A bound.
  - left;exact A.
  - assert (room:length B<=7) by (inversion H;subst;try (pose proof (del_length_le v C));simpl;lia).
    destruct k.
    + apply IH;auto. exact (free_step inv0 stable0 C m B H size A).
    + inversion H;subst. destruct (in_dec Nat.eq_dec v cells) as [X|X].
      * right. exact (free_play inv1 stable1 _ _ _ _ R ltac:(lia)
          room (spend C v X ltac:(assumption) size A)).
      * apply IH;auto;[|lia].
        unfold accepts;rewrite (outside_on cells _ _ v X (lift_member C v));auto.
Qed.

Lemma not_root_alone ms w : gplay (tpreds 5) 7 [] ms w [1] -> w<=1 -> False.
Proof.
 intros G W.
 destruct (tree_first _ _ _ _ G ltac:(split;[constructor|intros x []])
   (Nat.le_0_l _) [] (NoDup_nil _) (sameb_refl [])) as (X&R&E).
 assert (N:forall v,laid v<>[] -> graph (fold v)<>[]).
 { intros v U. rewrite correspond. destruct (laid v);[contradiction|discriminate]. }
 assert (feed:forall v u,In u (graph (fold v)) ->
               graph u=[] \/ exists x,In x (laid v) /\ laid x<>[] /\ fold x=u).
 { intros v u U. rewrite correspond in U. apply in_map_iff in U as (x&<-&Y).
   destruct (list_eq_dec Nat.eq_dec (laid x) []) as [F|F].
   - left;rewrite correspond,F;auto.
   - right;exists x;auto. }
 destruct (BoardFolding.image_play laid graph fold N feed _ _ _ _ _ R [] (NoDup_nil _))
    as (ns&z&Y&P&_&B&I).
 { intro y. split;[intros []|intros (x&[]&_ )]. }
 assert (J:sameb Y [1]).
 { intro y;rewrite (I y);split.
   - intros (x&A&<-);apply E in A;destruct A as [<-|[]];left;reflexivity.
   - intros [<-|[]];exists 1;split;[apply E;left|];reflexivity. }
 pose proof (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _)) as nd.
 assert (Y=[1]) by (apply only_one;auto). subst Y.
 pose proof (one_mark_board ns z [1] P ltac:(lia)).
 pose proof no_lone_root;tauto.
Qed.

Lemma singletons : forallb (fun x =>
 reads 0 (flags [BoardFolding.folded x] nodes) invariant) (seq 2 62)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma lone_other v ms D : 2<=v<64 ->
 gplay (tpreds 5) 7 [v] ms 0 D -> ~In 1 D.
Proof.
 intros V G R.
 assert (F:forall v, tpreds 5 v<>[] -> BoardFolding.triangle 5 (BoardFolding.folded v)<>[]).
 { intros x N;rewrite BoardFolding.folded_inputs;destruct (tpreds 5 x);simpl;congruence. }
 assert (A:forall v y,In y (BoardFolding.triangle 5 (BoardFolding.folded v)) ->
   BoardFolding.triangle 5 y=[] \/ exists x, In x (tpreds 5 v) /\ tpreds 5 x<>[] /\ BoardFolding.folded x=y).
 { intros x y Y. rewrite BoardFolding.folded_inputs in Y. apply in_map_iff in Y as [z [<- X]].
   destruct (tpreds 5 z) as [|a l] eqn:N.
   - left. rewrite BoardFolding.folded_inputs,N; reflexivity.
   - right. exists z. repeat split; auto; congruence. }
 destruct (BoardFolding.image_play _ _ _ F A _ _ _ _ _ G [BoardFolding.folded v]
   ltac:(constructor;[tauto|constructor])) as (ns&z&Y&P&_&B&I).
 { intro y. split;[intros [<-|[]];exists v;split;[left|];reflexivity|intros (x&[<-|[]]&<-);left;reflexivity]. }
 pose proof singletons as S0. apply forallb_forall with (x:=v) in S0;[|apply in_seq;lia].
 apply (omits_root Y).
 - exact (zero_preserves nodes pred 6 invariant nodes_nd stored handles_moves _ _ _ _ P ltac:(lia) ltac:(cbn;lia) S0).
 - apply I;exists 1;split;[exact R|reflexivity].
Qed.

Theorem two_after_root ms w C rest D :
 gplay (tpreds 5) 7 [] ms w C -> w<=1 -> In 1 C ->
 gplay (tpreds 5) 7 C rest 0 D -> 2<=length D.
Proof.
 intros P W R G.
 pose proof (LastPennyFloor.segment_end_space _ _ _ _ _ _ P (Nat.le_0_l _)) as cap.
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ P ltac:(split;[constructor|intros x []])) as clean.
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ G clean) as tidyD.
 destruct (gplay_back _ _ _ _ _ _ G eq_refl clean cap D (proj1 tidyD) (sameb_refl D)) as (xs&Y&A&_&I).
 assert (hit:In 1 Y) by (apply I;auto).
 destruct D as [|v [|x l]];[| |cbn;lia].
 - pose proof (LastPennyFloor.no_free_root_above_five 5 ltac:(lia) _ _ _ A hit);lia.
 - exfalso. destruct (Nat.eq_dec v 1) as [->|other].
   + eapply not_root_alone;[exact (gplay_join _ _ _ _ _ _ _ _ _ P G)|lia].
   + pose proof (tpreds_cases 5 v (proj2 tidyD v (or_introl eq_refl))) as [[lo hi] _].
     change (v<64) in hi. exact (lone_other v xs Y ltac:(lia) A hit).
Qed.
Print Assumptions two_after_root.
