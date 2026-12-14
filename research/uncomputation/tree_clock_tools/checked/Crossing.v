(* Cut a walk at the LAST placement of the root. Both routes to each
   child must finish on the same card. The route home gets one less slot. *)
From Coq Require Import List Arith Bool PArith Lia.
Require Import ch22_tree_floors TreeView Fold.
Import ListNotations.

Definition peaks := list nat.
Record ticket := T { cost : nat; loads : peaks }.
Definition sheet := table (list ticket).
Definition room (s:nat) (p:peaks) := forall i, nth i p 0 <= s.
Definition fit s (p q:peaks) := forall i j, i < length p -> j < length q ->
  nth i p 0 + S j <= s \/ S i + nth j q 0 <= s.
Definition after (p q:ticket) :=
  cost q <= S (cost p) /\
  forall i, nth i (loads q) 0 <= max (length (loads q)) (nth i (loads p) 0).

Lemma flip s x y : fit s x y -> fit s y x.
Proof. intros H i j I J. specialize (H j i J I). lia. Qed.
Lemma grow s x y z :
  room s (loads x) -> fit s (loads x) (loads y) -> after x z ->
  length (loads z) + length (loads y) <= s ->
  room s (loads z) /\ fit s (loads z) (loads y).
Proof.
  intros R F [_ H] C. split.
  - intro i. specialize (H i). specialize (R i). lia.
  - intros i j I J. specialize (H i).
    destruct (lt_dec i (length (loads x))) as [L|L].
    + specialize (F i j L J). lia.
    + rewrite (nth_overflow (loads x)) in H by lia. lia.
Qed.

(* Every represented position has a supply of lower labels. A legal
   child edge carries each label across in either direction. *)
Definition offers (l:sheet) (i:positive) x :=
  exists ps, get l i=Some ps /\ In x ps.
Definition follows l i j :=
  forall x, offers l i x -> exists y, offers l j y /\ after x y.
Definition ready (g:graph) l :=
  offers l xH (T 0 []) /\
  forall i r, get g i=Some r ->
    (used r=0 -> i=xH) /\
    (forall x, offers l i x -> length (loads x)=used r) /\
    forall j, In j (edges r) -> follows l i j /\ follows l j i.

Definition arrived (l:sheet) s i j t :=
  exists x y, offers l i x /\ offers l j y /\ cost x+cost y<=t /\
    room s (loads x) /\ room s (loads y) /\ fit s (loads x) (loads y).
Lemma start g l s : ready g l -> arrived l s xH xH 0.
Proof.
  intros [B _]. exists (T 0 []),(T 0 []). split; [exact B|]. split; [exact B|].
  change (0+0<=0 /\ room s [] /\ room s [] /\ fit s [] []).
  assert (R : room s []) by (intros [|k];simpl;lia).
  repeat split; auto. intros i j I. simpl in I;lia.
Qed.
Lemma exchange l s i j t : arrived l s i j t -> arrived l s j i t.
Proof.
  intros (x&y&X&Y&C&P&Q&F). exists y,x. repeat split; auto using flip;lia.
Qed.
Lemma carry g l s i j k t a b :
  ready g l -> get g k=Some a -> get g j=Some b ->
  used a + used b<=s -> follows l i k ->
  arrived l s i j t -> arrived l s k j (S t).
Proof.
  intros [_ H] A B C L (x&y&X&Y&D&P&Q&F).
  destruct (L x X) as (z&Z&E).
  pose proof (proj1 (proj2 (H k a A)) z Z) as K.
  pose proof (proj1 (proj2 (H j b B)) y Y) as J.
  destruct (grow s x y z P F E ltac:(lia)) as [R G].
  exists z,y. split; [exact Z|]. split; [exact Y|].
  destruct E. split; [lia|]. auto.
Qed.

Definition meet g l s visit clean :=
  forall i j a b t, get g i=Some a -> get g j=Some b ->
    marked a=true -> marked b=true -> S (used a + used b)<=s ->
    arrived l s i j t ->
    visit<=S t /\ forall d, arrived l (s-1) i j d -> clean <= S t+d.

Inductive trip (s:nat) : picture -> nat -> picture -> Prop :=
| done p : trip s p 0 p
| go p q n f : tick p q -> load q <= s -> trip s q n f -> trip s p (S n) f.

Lemma to_trip h s b ms :
  held (tree_size h) b<=s ->
  legal (tree_size h) (heap_kids (tree_size h)) s b ms ->
  trip s (view h 0 b) (length ms) (view h 0 (run b ms)).
Proof.
  revert b. induction ms as [|v ms IH]; intros b A L; [constructor|].
  destruct L as [V L]. rewrite run_cons.
  assert (D:held (tree_size h) (toggle v b)<=s) by
    (destruct (held_step _ _ _ _ _ V);lia).
  eapply go; [exact (heap_step _ _ _ _ V)|now rewrite total_view|auto].
Qed.

Lemma pause l s i j t : arrived l s i j t -> arrived l s i j (S t).
Proof.
  intros (x&y&X&Y&D&F). exists x,y. split;[exact X|]. split;[exact Y|].
  split; [lia|exact F].
Qed.

Theorem last_root h s g l visit clean :
  valid h s g -> ready g l -> meet g l s visit clean ->
  bounds (S h) s visit (Some clean).
Proof.
  intros [rep [empty_card steps]] R M ms L H.
  (* If a future placement occurs it pays both bounds. Otherwise the
     root stays on from here, and a clean suffix gives reverse labels
     back to this very pair of cards. *)
  assert (cut:forall n b x y i j t f,
    rep x i -> rep y j -> load (fork b x y)<=s ->
    arrived l s i j t -> trip s (fork b x y) n f -> top f=true ->
    (visit<=t+n /\ (load f=1 -> clean<=t+n)) \/
    (b=true /\ (load f=1 -> arrived l (s-1) i j n))).
  { induction n as [|n IH]; intros b x y i j t f X Y C A P F;
      destruct (steps _ _ X) as (a&G&[U B]&K);
      destruct (steps _ _ Y) as (d&D&[V E]&J);
      inversion P as [ |p q m z Q W P']; subst.
    - right. cbn [top] in F. subst b. split; [reflexivity|].
      cbn [load one]. intro O.
      rewrite (proj1 (proj2 R i a G) ltac:(lia)),(proj1 (proj2 R j d D) ltac:(lia)).
      exact (start g l _ R).
    - cbn [load] in C. inversion Q; subst; cbn [load] in W.
      + destruct (IH _ _ _ _ _ _ _ X Y W (pause _ _ _ _ _ A) P' F)
          as [[Z T']|[Z T']].
        * left. split; [lia|intro O;specialize (T' O);lia].
        * rewrite Z in W. cbn [one] in W.
          destruct (M i j a d t G D ltac:(congruence) ltac:(congruence)
            ltac:(lia) A) as [I O]. left. split;[lia|].
          intro N. specialize (O n (T' N)). lia.
      + destruct (K _ ltac:(eassumption) ltac:(lia)) as (k&edge&X').
        destruct (steps _ _ X') as (a'&G'&[U' _]&_).
        destruct (proj2 (proj2 (proj2 R i a G)) k edge) as [out back].
        pose proof (carry g l s _ _ _ _ _ _ R G' D ltac:(lia) out A) as A'.
        destruct (IH _ _ _ _ _ _ _ X' Y W A' P' F) as [[Z T']|[Z T']].
        * left. split; [lia|intro O;specialize (T' O);lia].
        * right. split; [exact Z|]. subst b. cbn [one] in C.
          intro O. exact (carry g l (s-1) _ _ _ _ _ _ R G D ltac:(lia) back (T' O)).
      + destruct (J _ ltac:(eassumption) ltac:(lia)) as (k&edge&Y').
        destruct (steps _ _ Y') as (d'&D'&[V' _]&_).
        destruct (proj2 (proj2 (proj2 R j d D)) k edge) as [out back].
        pose proof (carry g l s _ _ _ _ _ _ R D' G ltac:(lia) out (exchange _ _ _ _ _ A)) as A'.
        destruct (IH _ _ _ _ _ _ _ X Y' W (exchange _ _ _ _ _ A') P' F)
          as [[Z T']|[Z T']].
        * left. split; [lia|intro O;specialize (T' O);lia].
        * right. split; [exact Z|]. subst b. cbn [one] in C.
          intro O. apply exchange.
          exact (carry g l (s-1) _ _ _ _ _ _ R D G ltac:(lia) back
                    (exchange _ _ _ _ _ (T' O))). }
  assert (O:held (tree_size (S h)) empty<=s) by
    (unfold held;rewrite filter_empty;lia).
  pose proof (to_trip (S h) s empty ms O L) as P.
  pose proof (cut _ false _ _ _ _ _ _ (empty_card 1) (empty_card 2)
    ltac:(change (load (view (S h) 0 empty)<=s);now rewrite total_view)
    (start g l _ R) P ltac:(now rewrite roots)) as [[Z N]|[Z _]]; [|discriminate].
  split;[exact Z|]. intro C. apply N. rewrite total_view. unfold held.
  change (length (filter (run empty ms) (seq 0 (tree_size (S h))))=1).
  remember (S h) as m. rename H into R0.
    assert (P0: tree_size m = S (tree_size m-1)) by (rewrite tree_size_odd;lia).
    rewrite P0 at 1. cbn [seq filter]. rewrite R0. cbn [length].
    assert (Q:forall ls, (forall i, In i ls -> 0<i<tree_size m) ->
                        filter (run empty ms) ls=[]).
    { induction ls as [|u ls IH]; [reflexivity|]. intro F.
      specialize (IH ltac:(intros i I;apply F;now right)).
      specialize (F u (or_introl eq_refl)). cbn [filter].
      destruct (run empty ms u) eqn:X; [apply C in X;lia|exact IH]. }
    rewrite Q; [reflexivity|intros i I;apply in_seq in I;lia].
Qed.
Print Assumptions last_root.
