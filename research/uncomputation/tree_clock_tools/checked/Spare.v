From Coq Require Import List Arith Bool PArith Lia.
Require Import ch22_tree_floors TreeView Fold Crossing Prices Fast Visit Sides Slips9 Six.
Import ListNotations.

(* At the first placement either we already have the required spare room
   or we owe at least one more move after the unrestricted visit. *)
Definition with_spare (g:graph) (l:sheet) s limit bound :=
  forall i j a b t, get g i=Some a -> get g j=Some b ->
    marked a=true -> marked b=true -> S (used a+used b)<=limit ->
    arrived l s i j t -> bound<=S t.

Lemma first_top h s g l v cap :
  valid h s g -> ready g l -> meet g l s v 0 ->
  with_spare g l s cap (S v) ->
  forall ms, legal (tree_size (S h)) (heap_kids (tree_size (S h))) s empty ms ->
  run empty ms 0=true -> held (tree_size (S h)) (run empty ms)<=cap ->
  S v<=length ms.
Proof.
  intros [rep [base step]] R M W ms L H U.
  assert (cut:forall n x y i j t f, rep x i -> rep y j ->
    load (fork false x y)<=s -> arrived l s i j t ->
    trip s (fork false x y) n f -> top f=true -> load f<=cap -> S v<=t+n).
  { induction n as [|n IH];intros x y i j t f X Y C A P F Z;
      destruct (step _ _ X) as (a&G&[D B]&K);
      destruct (step _ _ Y) as (b&E&[O T']&J);
      inversion P as [|p q m z Q N P'];subst;[discriminate|].
    cbn [load one] in C. inversion Q;subst;cbn [load one negb] in N.
    - pose proof (proj1 (M i j a b t G E ltac:(congruence) ltac:(congruence)
        ltac:(lia) A)) as V.
      destruct n;[|lia]. inversion P';subst. cbn [load one negb] in Z.
      pose proof (W i j a b t G E ltac:(congruence) ltac:(congruence) ltac:(lia) A). lia.
    - destruct (K _ ltac:(eassumption) ltac:(lia)) as (k&edge&X').
      destruct (step _ _ X') as (a'&G'&[D' _]&_).
      destruct (proj2 (proj2 (proj2 R i a G)) k edge) as [out _].
      pose proof (carry g l s _ _ _ _ _ _ R G' E ltac:(lia) out A) as A'.
      pose proof (IH _ _ _ _ _ _ X' Y N A' P' F Z). lia.
    - destruct (J _ ltac:(eassumption) ltac:(lia)) as (k&edge&Y').
      destruct (step _ _ Y') as (b'&E'&[O' _]&_).
      destruct (proj2 (proj2 (proj2 R j b E)) k edge) as [out _].
      pose proof (carry g l s _ _ _ _ _ _ R E' G ltac:(lia) out (exchange _ _ _ _ _ A)) as A'.
      pose proof (IH _ _ _ _ _ _ X Y' N (exchange _ _ _ _ _ A') P' F Z). lia. }
  assert (D:held (tree_size (S h)) empty<=s) by (unfold held;rewrite filter_empty;lia).
  exact (cut _ _ _ _ _ _ _ (base 1) (base 2)
    ltac:(change (load (view (S h) 0 empty)<=s);now rewrite total_view)
    (start g l _ R) (to_trip (S h) s empty ms D L)
    ltac:(now rewrite roots) ltac:(now rewrite total_view)).
Qed.

Definition short x :=
  (6 <? length (loads x)) || (9 <=? nth 0 (loads x) 0) || (192 <=? cost x).
Definition short_rates (g:graph) (l:sheet) :=
  every (fun i r=>if marked r then
    match get l i with Some xs=>forallb short xs | None=>false end
    else true) g.
Lemma extra g l i r x : short_rates g l=true -> get g i=Some r ->
  marked r=true -> offers l i x -> short x=true.
Proof.
  intros H R B (xs&X&I). unfold short_rates in H.
  pose proof (every_get _ _ _ _ H R) as A. cbn beta in A. rewrite B,X in A.
  now apply forallb_forall with (x:=x) in A.
Qed.
Lemma spare_price g l : ready g l -> costs g l=true -> short_rates g l=true ->
  with_spare g l 9 8 532.
Proof.
  intros R C P i j a b t I J A B U (x&y&X&Y&K&_&_&F).
  pose proof (proj1 (proj2 (proj2 R i a I)) x X).
  pose proof (proj1 (proj2 (proj2 R j b J)) y Y).
  pose proof (quote_ok _ _ _ _ _ C I A X) as V.
  pose proof (quote_ok _ _ _ _ _ C J B Y) as W.
  pose proof (extra _ _ _ _ _ P I A X) as L.
  pose proof (extra _ _ _ _ _ P J B Y) as M.
  pose proof (different _ _ _ 0 F). pose proof (different _ _ _ 1 F).
  unfold prices in V,W. unfold short in L,M.
  rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff,!orb_true_iff,
    !Nat.leb_le,!Nat.ltb_lt in V,W.
  rewrite !orb_true_iff,!Nat.leb_le,!Nat.ltb_lt in L,M.
  assert (0<length (loads x)) by (destruct (loads x);[cbn [nth] in V|];simpl;lia).
  assert (0<length (loads y)) by (destruct (loads y);[cbn [nth] in W|];simpl;lia).
  lia.
Qed.
Lemma checked_extra : short_rates g5 routes=true.
Proof. vm_compute. reflexivity. Qed.
Definition spare ms := legal 127 (heap_kids 127) 9 empty ms /\
  run empty ms 0=true /\ held 127 (run empty ms)<=8.
Theorem eight_at_finish :
  (forall ms, spare ms -> 532<=length ms) /\ (exists ms, spare ms /\ length ms=532).
Proof.
  split.
  - intros ms (L&H&U).
    exact (first_top _ _ _ _ _ _ l5 labels_ok (together_price _ _ labels_ok rates_ok)
      (spare_price _ _ labels_ok rates_ok checked_extra) ms L H U).
  - exists (reach6_9 ++ [14]). split; [|reflexivity].
    split; [apply start_count;vm_compute;reflexivity|].
    split;vm_compute;[reflexivity|lia].
Qed.
Print Assumptions eight_at_finish.
