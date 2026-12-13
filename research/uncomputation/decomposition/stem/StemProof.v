From Coq Require Import Arith Bool List Lia.
Require Import ch22_toll StemBoard Upper Checks Projection.
Import ListNotations TriangleFive.

Lemma distinct_cells : NoDup cells.
Proof.
  unfold cells. apply nodup_append.
  - apply NoDup_rev, seq_NoDup.
  - apply nodes_nd.
  - intros x H I.
    rewrite <- in_rev, in_seq in H.
    assert (B:forallb (fun i=>i <? 100) nodes=true) by (vm_compute;reflexivity).
    apply forallb_forall with (x:=x) in B; [apply Nat.ltb_lt in B;lia|exact I].
Qed.
Lemma graph_stored x : In x cells -> graph x<>[].
Proof.
  assert (A:forallb (fun v=>negb (length (graph v)=?0)) cells=true) by (vm_compute;reflexivity).
  intros X E. apply forallb_forall with (x:=x) in A;auto. rewrite E in A;discriminate.
Qed.
Lemma loose_stored x : In x cells -> loose x<>[].
Proof.
  assert (A:forallb (fun v=>negb (length (loose v)=?0)) cells=true) by (vm_compute;reflexivity).
  intros X E. apply forallb_forall with (x:=x) in A;auto. rewrite E in A;discriminate.
Qed.

Definition accepts t C := reads 0 (flags C cells) t=true.
Lemma start : accepts inv0 [].
Proof. vm_compute; reflexivity. Qed.
Lemma head0 : follow 0 true inv0 = Leaf false.
Proof. vm_compute;reflexivity. Qed.
Lemma head1 : follow 0 true inv1 = Leaf false.
Proof. vm_compute;reflexivity. Qed.
Local Opaque inv0 inv1.
Lemma omits t C : follow 0 true t=Leaf false -> accepts t C -> ~In 130 C.
Proof.
  intros head. unfold accepts.
  change (reads 0 (flags C (130::tl cells)) t=true -> ~In 130 C).
  apply excludes_head. exact head.
Qed.
Lemma spend C v : In v cells -> In v C -> length C<=7 ->
  accepts inv0 C -> accepts inv1 (del v C).
Proof.
  intros X V L A. pose proof Checks.discard as F.
  apply forallb_forall with (x:=v) in F;auto.
  eapply preserves_sound.
  - apply (set_flags cells loose C (del v C) v false).
    + exact loose_stored.
    + intros u U. unfold loose in U. destruct (v=?0);[contradiction|].
      destruct U as [<-|[]];left;auto.
    + apply memb_spec;auto.
    + apply memb_false;intro Y;apply in_del in Y;tauto.
    + apply lift_member.
  - exact F.
  - pose proof (flags_space cells distinct_cells C);lia.
  - exact A.
Qed.

Lemma free_step t : stable t=true -> forall C m D,
  gmstep graph 7 C m D 0 -> length C<=7 -> accepts t C -> accepts t D.
Proof.
  unfold stable, accepts. exact (safe_step cells graph 6 t distinct_cells graph_stored).
Qed.
Lemma free_play t : stable t=true -> forall C ms w D,
  gplay graph 7 C ms w D -> w=0 -> length C<=7 -> accepts t C -> accepts t D.
Proof.
  unfold stable, accepts. exact (zero_preserves cells graph 6 t distinct_cells graph_stored).
Qed.
Theorem excludes_top ms w D :
  gplay graph 7 [] ms w D -> w<=1 -> ~In 130 D.
Proof.
  intro P.
  enough (forall C ms w D, gplay graph 7 C ms w D -> length C<=7 ->
          accepts inv0 C -> w<=1 -> ~In 130 D) as go.
  { exact (go _ _ _ _ P (Nat.le_0_l _) start). }
  clear P ms w D.
  intros C ms w D G;induction G as [C|C m B k ms w D H R IH];intros size A bound.
  - eapply omits;eauto using head0.
  - assert (room:length B<=7) by (inversion H;subst;try (pose proof (del_length_le v C));simpl;lia).
    destruct k.
    + apply IH;auto. exact (free_step inv0 stable0 C m B H size A).
    + inversion H;subst. destruct (in_dec Nat.eq_dec v cells) as [X|X].
      * apply (omits inv1 D head1).
        exact (free_play inv1 stable1 _ _ _ _ R ltac:(lia)
          room (spend C v X ltac:(assumption) size A)).
      * apply IH;auto;[|lia].
        unfold accepts;rewrite (outside_on cells _ _ v X (lift_member C v));auto.
Qed.
Print Assumptions excludes_top.


Theorem no_long_stem ms w D :
  gplay laid 7 [] ms w D -> w<=1 -> ~In 130 D.
Proof.
  intros P W R. destruct (to_triangle ms w D P R) as (ns&z&E&Q&L&I).
  exact (excludes_top ns z E Q ltac:(lia) I).
Qed.
Print Assumptions no_long_stem.
