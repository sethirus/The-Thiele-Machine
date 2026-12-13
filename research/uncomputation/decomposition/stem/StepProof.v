(** The last six cells of the triangle are hidden. A free change to a
    vertex immediately above them requires both hidden children. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll Double.
Import ListNotations TriangleFive.

Lemma distinct : NoDup cells.
Proof.
 unfold cells. apply nodup_append.
 - apply NoDup_rev,seq_NoDup.
 - refine (NoDup_app_remove_r _ (skipn 15 nodes) _);rewrite firstn_skipn;exact nodes_nd.
 - intros x H I. rewrite <- in_rev,in_seq in H.
   assert (A:forallb (fun x=>x<?100) (firstn 15 nodes)=true) by (vm_compute;reflexivity).
   apply forallb_forall with (x:=x) in A;[apply Nat.ltb_lt in A;lia|exact I].
Qed.
Lemma stored_here x : In x cells -> graph x<>[].
Proof.
  assert (A:forallb (fun v=>negb (length (graph v)=?0)) cells=true) by (vm_compute;reflexivity).
  intros X E. apply forallb_forall with (x:=x) in A;auto. rewrite E in A;discriminate.
Qed.
Lemma loose_here x : In x cells -> loose x<>[].
Proof.
  assert (A:forallb (fun v=>negb (length (loose v)=?0)) cells=true) by (vm_compute;reflexivity).
  intros X E. apply forallb_forall with (x:=x) in A;auto. rewrite E in A;discriminate.
Qed.

Definition hidden v :=
 match graph v with
 | [x;y] => negb (x=?y) && negb (memb x cells) && negb (memb y cells)
         && negb (length (graph x)=?0) && negb (length (graph y)=?0)
 | _ => false
 end.
Lemma hidden_pair C v : memb v fringe=true ->
 (forall x, In x (graph v) -> covered graph C x) ->
 2+occupied (flags C cells)<=length C.
Proof.
 intros V ready. apply memb_spec in V.
 assert (P:forallb hidden fringe=true) by (vm_compute;reflexivity).
 apply forallb_forall with (x:=v) in P;auto.
 unfold hidden in P.
 destruct (graph v) as [|x [|y [|z rest]]] eqn:E;try discriminate.
 repeat rewrite andb_true_iff in P.
 destruct P as [[[[D A] B] F] G].
 apply negb_true_iff,Nat.eqb_neq in D.
 apply negb_true_iff,memb_false in A. apply negb_true_iff,memb_false in B.
 assert (N:NoDup (x::y::cells)) by
    (constructor;[intros [E1|E1];[apply D;symmetry;exact E1|exact (A E1)]|constructor;[exact B|apply distinct]]).
 assert (X:memb x C=true) by
   (apply memb_spec;destruct (ready x (or_introl eq_refl)) as [H|H];[rewrite H in F;discriminate|auto]).
 assert (Y:memb y C=true) by
   (apply memb_spec;destruct (ready y (or_intror (or_introl eq_refl))) as [H|H];[rewrite H in G;discriminate|auto]).
 pose proof (flags_space _ N C) as bound.
 change (occupied (memb x C::memb y C::flags C cells)<=length C) in bound.
 rewrite X,Y in bound;exact bound.
Qed.

Lemma capacity C v : (forall x,In x (graph v) -> covered graph C x) ->
 length C<=7 -> occupied (flags C cells)<=supply v /\
 (length C<7 -> occupied (flags C cells)<=supply v-1).
Proof.
 intros ready H. unfold supply;destruct (memb v fringe) eqn:V.
 - pose proof (hidden_pair C v V ready);lia.
 - pose proof (flags_space _ distinct C);lia.
Qed.

Definition admits t C := reads 0 (flags C cells) t=true.

Local Opaque cells graph supply.
Lemma zero t C m D : stable t=true -> gmstep graph 7 C m D 0 ->
 length C<=7 -> admits t C -> admits t D.
Proof.
  intros H step room I. unfold stable in H;rewrite forallb_forall in H.
  inversion step as [C0 v V F R B|C0 v V R|]; subst.
  - destruct (in_dec Nat.eq_dec v cells) as [X|X].
    + specialize (H v X);apply andb_true_iff in H as [H _].
      eapply preserves_sound.
      * eapply (set_flags cells graph C (v::C) v true);[exact stored_here|exact R|apply memb_false;exact F|apply memb_spec;left;reflexivity|apply add_member].
      * exact H.
      * exact (proj2 (capacity C v R room) B).
      * exact I.
    + unfold admits in *;rewrite (outside_on cells _ _ _ X (add_member C v));assumption.
  - destruct (in_dec Nat.eq_dec v cells) as [X|X].
    + specialize (H v X);apply andb_true_iff in H as [_ H].
      eapply preserves_sound.
      * eapply (set_flags cells graph C (del v C) v false);[exact stored_here|exact R|apply memb_spec;exact V|apply memb_false;intro E;apply in_del in E;tauto|apply lift_member].
      * exact H.
      * exact (proj1 (capacity C v R room)).
      * exact I.
    + unfold admits in *;rewrite (outside_on cells _ _ _ X (lift_member C v));assumption.
Qed.

Lemma paid t t' C v :
 discard t t'=true -> In v cells -> In v C -> length C<=7 ->
 admits t C -> admits t' (del v C).
Proof.
 intros H X V L A. unfold discard in H.
 apply forallb_forall with (x:=v) in H;auto.
 eapply preserves_sound.
 - apply (set_flags cells loose C (del v C) v false).
   + exact loose_here.
   + intros u U. unfold loose in U. destruct (v=?0);[contradiction|].
     destruct U as [<-|[]];left;auto.
   + apply memb_spec;auto.
   + apply memb_false;intro Y;apply in_del in Y;tauto.
   + apply lift_member.
 - exact H.
 - pose proof (flags_space cells distinct C);lia.
 - exact A.
Qed.

Local Transparent cells.
Lemma avoided (pick:nat->diagram) :
 (forall i,i<=2 -> stable (pick i)=true) ->
 (forall i,i<2 -> discard (pick i) (pick (S i))=true) ->
 (forall i,i<=2 -> follow 0 true (pick i)=Leaf false) ->
 forall C ms w D,gplay graph 7 C ms w D -> length C<=7 ->
 forall i,i+w<=2 -> admits (pick i) C -> ~In 146 D.
Proof.
 intros keep charge absent C ms w D G.
 induction G as [C|C m B k ms w D H R IH];intros room i bound A.
 - change (reads 0 (flags C (146::tl cells)) (pick i)=true) in A.
   eapply excludes_head;[apply (absent i);lia|exact A].
 - assert (L:length B<=7) by (inversion H;subst;try (pose proof (del_length_le v C));simpl;lia).
   destruct k.
   + exact (IH L i ltac:(lia) (zero _ _ _ _ (keep i ltac:(lia)) H room A)).
   + inversion H;subst. destruct (in_dec Nat.eq_dec v cells) as [X|X].
     * apply (IH L (S i));[lia|]. eapply paid;[apply (charge i);lia|exact X|assumption|exact room|exact A].
     * apply (IH L i);[lia|]. unfold admits;rewrite (outside_on cells _ _ v X (lift_member C v));auto.
Qed.
