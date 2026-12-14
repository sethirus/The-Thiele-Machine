From Coq Require Import List Arith Lia.
Require Import Weave Hills.
Import ListNotations.
Set Implicit Arguments.

Definition below x y := forall i u, peak x i u -> high y i u.
Definition invert M := map (fun n => M-n).
(* Pause either list for a step. At every pair of positions a+(M-b)<=M
   means that the entry a on the first list is at most b on the second. *)
Definition match_up x y := exists M, ceiling M y /\ weave M x (invert M y).

Lemma conflict M y i u j v :
 ceiling M y -> peak y i u -> peak (invert M y) j v ->
 u+j<=M \/ i+v<=M.
Proof.
 induction y as [|a y IH]; intros C A B;[destruct (member A)|].
 unfold invert in B; simpl in B.
 destruct (lower_peak A) as [P|[-> L]].
 - destruct (lower_peak B) as [Q|[-> K]].
   + apply IH;auto. intros t T;apply C;now right.
   + left. pose proof (member A) as U. specialize (C u U).
     specialize (K (M-u) ltac:(change (In (M-u) (invert M (a::y)));apply in_map;exact U)).
     lia.
 - right. pose proof (member B) as V. change (In v (invert M (a::y))) in V.
   apply in_map_iff in V as (t&<-&T). specialize (C t T);specialize (L t T);lia.
Qed.

Lemma peak_match xs y : y<>[] -> below (0::xs) y -> match_up (0::xs) y.
Proof.
 intros N H. destruct (@pick_max y N) as (p&M&q&E&C).
 exists M. split;[exact C|].
 assert (F:compatible M (0::xs) (invert M y)).
 { intros i u j v U V. destruct (H i u U) as (w&W&D).
   pose proof (conflict C W V). lia. }
 assert (L:forall t, In t (0::xs) -> t<=M).
 { intros t T. assert (P:peak (0::xs) 0 t) by (exists [],(0::xs);repeat split;auto;intros;lia).
   destruct (H _ _ P) as (w&W&D). specialize (C w (member W));lia. }
 rewrite E in *. unfold invert in *. rewrite map_app in *. simpl in *.
 apply swap,advance.
 - intros t T;apply in_map_iff in T as (a&<-&_);lia.
 - apply swap. eapply backward;[apply le_n| | |].
   + apply exchange. eapply sub;apply exchange;exact F.
   + intros t T. specialize (L t T);lia.
   + intros t T;change (In t (invert M (M::q))) in T.
     apply in_map_iff in T as (a&<-&_);lia.
Qed.

Lemma across M x z : weave M x z ->
 forall y, z=invert M y -> ceiling M y -> below x y.
Proof.
 induction 1;intros y E C i u P;destruct y as [|c y];simpl in E;try discriminate.
 - destruct y;[|discriminate]. inversion E;subst.
   destruct (lower_peak P) as [Q|[-> L]];[destruct (member Q)|].
   specialize (L a (or_introl eq_refl)). specialize (C c (or_introl eq_refl)).
   eapply loosen with (i:=c) (v:=c);try lia. apply start. intros r [<-|[]];lia.
 - destruct (lower_peak P) as [Q|[-> L]];[eapply IHweave;eassumption|].
   inversion E; subst. pose proof (L a (or_introl eq_refl)).
   assert (B:forall t, In t (c::y) -> i<=t).
   { intros t T. destruct T as [<-|T];[lia|].
     destruct (proj2 (covered H0) (M-t) (or_intror (in_map (fun n=>M-n) _ _ T))) as (r&R&G).
     specialize (L r (or_intror R));lia. }
   eapply loosen with (i:=i) (v:=c);[apply start;exact B|lia|lia].
 - inversion E;subst. apply later. eapply IHweave;[reflexivity| |exact P].
   intros t T;apply C;now right.
Qed.

Theorem matching xs ys :
 below (0::xs) (0::ys) <-> match_up (0::xs) (0::ys).
Proof.
 split;[apply peak_match;discriminate|].
 intros (M&C&W). eapply across;eauto.
Qed.

Theorem universal xs ys :
 exists z, walk (0::xs) (0::ys) z /\
 forall w, walk (0::xs) (0::ys) w -> match_up z w.
Proof.
 destruct (one_walk xs ys) as (z&W&F). exists z;split;auto.
 intros w U. assert (A:exists ts, z=0::ts) by (inversion W;subst;eauto). destruct A as [ts ->]. apply peak_match;
    try (intros ->;inversion U);
    intros i u P; eapply due;[exact U|apply F;exists u;auto].
Qed.
Print Assumptions matching.
Print Assumptions universal.

(* A second merge can use the cheaper profile. The conclusion is about
   scheduling on independent branches, never about transplanting moves
   to a different board. *)
Lemma bill_mono x x' y y' i u :
 below x x' -> below y y' -> bill x y i u -> bill x' y' i u.
Proof.
 intros A B P. destruct P as [k h i t P L T|k h i t Q L T|k h l g i t P Q L T U].
 - destruct (A _ _ P) as (w&W&D). eapply aloneL;[exact W|lia|lia].
 - destruct (B _ _ Q) as (w&W&D). eapply aloneR;[exact W|lia|lia].
 - destruct (A _ _ P) as (w&W&D). destruct (B _ _ Q) as (v&V&E).
   eapply joined;[exact W|exact V|lia|lia|lia].
Qed.

Theorem substitute xs ys x' y' :
 below (0::xs) x' -> below (0::ys) y' ->
 exists z, walk (0::xs) (0::ys) z /\
 forall w, walk x' y' w -> match_up z w.
Proof.
 intros L R. destruct (one_walk xs ys) as (z&W&P). exists z;split;auto.
 intros w U. assert (A:exists ts,z=0::ts) by (inversion W;subst;eauto).
 destruct A as [ts ->]. apply peak_match;[intro;subst;inversion U|].
 intros i u T. eapply due;[exact U|]. eapply bill_mono;[exact L|exact R|].
 apply P. exists u;auto.
Qed.
Print Assumptions substitute.

Theorem third s xs ys zs :
 below (0::xs) (0::ys) ->
 weave s (0::ys) (0::zs) -> weave s (0::xs) (0::zs).
Proof.
 intros L W. pose proof (proj1 (covered W)) as H.
 apply two_lists in W as (Y&Z&F). apply two_lists. repeat split;auto.
 - intros u U. assert (A:peak (0::xs) 0 u).
   { exists [],(0::xs). split;auto. split;[now right|intros;lia]. }
   destruct (L _ _ A) as (v&V&I). destruct (H v (member V)) as (r&_&E). lia.
 - intros i u j v U V. destruct (L _ _ U) as (w&B&T).
   specialize (F i w j v B V). lia.
Qed.
Print Assumptions third.
