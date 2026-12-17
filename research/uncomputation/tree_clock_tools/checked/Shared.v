(* Follow one walk out and the other backwards. The representation
   need not be unique. Reach the meeting board once, then follow the
   edges from THAT card back to the unique empty card. *)
From Coq Require Import Arith Lia Bool PArith List.
Require Import ch22_tree_floors TreeView Fold Crossing Watch Exchange.

Section Shared.
Variables h s t:nat.
Variables g:graph.
Variables a b:table nat.

Definition dist i := match get b i with Some n => n | None => t end.
Definition verify i z :=
  match get a i with
  | None => false
  | Some d =>
    ((negb (used z =? 0)) || (dist i =? 0)) &&
    (negb (marked z) || (s <=? used z) || (t <=? d + dist i)) &&
    forallb (fun j =>
      match get a j,get g j with
      | Some e,Some w => (e <=? S d) && (((s <? used z) || (s <? used w)) || (dist i <=? S (dist j)))
      | _,_ => false end) (edges z)
  end.
Theorem shared_bound : valid h (S s) g ->
 get a xH=Some 0 -> every verify g=true ->
 forall i j x,came h (S s) i x -> came h s j x -> top x=true -> load x<s -> t<=i+j.
Proof.
 intros [rep [E M]] start H i j x I J T L.
 assert (tag:forall p n q c d, trip (S s) p n q -> rep p c -> get a c=Some d ->
    exists k f,rep q k /\ get a k=Some f /\ f<=d+n).
 { intros p n q c d P. induction P in c,d|-*;intros R D.
   - exists c,d;auto with arith.
   - destruct (M _ _ R) as (z&Z&_&U).
     destruct (U _ H0 H1) as (k&K&B).
     pose proof (every_get _ _ _ _ H Z) as W. unfold verify in W. rewrite D in W.
     apply andb_true_iff in W as [_ W].
     apply forallb_forall with (x:=k) in W;[|assumption].
     destruct (get a k) as [e|] eqn:Q;[|discriminate].
     destruct (get g k);[|discriminate]. apply andb_true_iff in W as [A _].
     apply Nat.leb_le in A. destruct (IHP k e B Q) as (u&fc&V&Y&F).
     exists u,fc;auto with arith;repeat split;auto;lia. }
 assert (back:forall p n q c,trip s p n q -> rep p c -> load p<=s -> load q=0 -> dist c<=n).
 { intros p n q c P. induction P in c|-*;intros R P0 D;
     destruct (M _ _ R) as (z&Z&[B F]&U);
     pose proof (every_get _ _ _ _ H Z) as W;unfold verify in W;
     destruct (get a c);[|discriminate| |discriminate].
   - rewrite <-B,D in W. cbn in W. apply andb_true_iff in W as [W _].
     apply andb_true_iff in W as [W _]. apply Nat.eqb_eq in W;lia.
   - destruct (U _ H0 ltac:(lia)) as (k&K&G).
     destruct (M _ _ G) as (w&V&[A _]&_).
     apply andb_true_iff in W as [_ W].
     apply forallb_forall with (x:=k) in W;[|assumption].
     rewrite V in W. destruct (get a k);[|discriminate].
     apply andb_true_iff in W as [_ W]. apply orb_true_iff in W.
     specialize (IHP k G H1 D). destruct W as [U1|U1];[rewrite orb_true_iff,!Nat.ltb_lt in U1|apply Nat.leb_le in U1];lia. }
 destruct (tag _ _ _ _ _ I (E 0) start) as (k&f&R&Q&F).
 destruct (M _ _ R) as (z&Z&[B A]&_).
 pose proof (back _ _ _ _ (reverse_path _ _ _ _ J ltac:(rewrite (proj2 (initial h));lia))
    R ltac:(lia) (proj2 (initial h))).
 pose proof (every_get _ _ _ _ H Z) as W.
 unfold verify in W. rewrite Q,<-A,T,<-B in W.
 apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [_ W].
 cbn [negb orb] in W. rewrite orb_true_iff,!Nat.leb_le in W;lia.
Qed.
End Shared.
Print Assumptions shared_bound.
