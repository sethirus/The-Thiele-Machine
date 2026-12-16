(* What is computed by connecting free components and then taking one
   paid exit? What can be dropped when indexing those components? *)
From Coq Require Import Arith Lia List.
Require Import UniversalCertificationCost.

Section Graph.
Context {X : Type}.
Variable edge : X -> X -> nat -> Prop.

Inductive path : X -> X -> nat -> Prop :=
 | base x : path x x 0
 | cons x y z c n : edge x y c -> path y z n -> path x z (c+n).

Lemma append x y z m n : path x y m -> path y z n -> path x z (m+n).
Proof.
 intros P Q. induction P;[exact Q|].
 rewrite <-Nat.add_assoc. econstructor; eauto.
Qed.

Definition free x y := path x y 0.
Definition seeded x z := free x z \/
  exists a b, free x a /\ edge a b 1 /\ free b z.

Theorem single x z : (exists n, path x z n /\ n<=1) <-> seeded x z.
Proof.
 split.
 - intros [n [P A]]. induction P.
   + left. constructor.
   + destruct c.
     * destruct (IHP ltac:(lia)) as [B|(a&b&B&C&D)].
       -- left. exact (cons _ _ _ _ _ H B).
       -- right. exists a,b. split;[exact (cons _ _ _ _ _ H B)|auto].
     * assert (c=0 /\ n=0) by lia. destruct H0; subst.
       right. exists x,y. split;[constructor|auto].
 - intros [P|(a&b&P&H&Q)].
   + exists 0;auto.
   + exists 1. split;[exact (append _ _ _ _ _ P (cons _ _ _ _ _ H Q))|lia].
Qed.

(* An edge in the quotient uses some representative at each end.
   Availability must transfer to every representative of its source. *)
Context {Y : Type} (project : X -> Y).
Definition link a b c :=
  exists x y, project x=a /\ project y=b /\ edge x y c.
(* A full position admits no placement. Every free neighbour has space.
   In the forest on smaller positions join two such neighbours directly. *)
Variable room : X -> Prop.
Hypothesis room_dec : forall x, {room x}+{~room x}.
Hypothesis descends : forall x y, edge x y 0 -> ~room x -> room y.

Inductive joined : X -> X -> Prop :=
 | same x : room x -> joined x x
 | ordinary x y z : room x -> edge x y 0 -> joined y z -> joined x z
 | shortcut x y w z : room x -> ~room y -> edge x y 0 ->
                       edge y w 0 -> joined w z -> joined x z.

Theorem compress x z : room x -> room z -> (free x z <-> joined x z).
Proof.
 intros A B. split.
 - unfold free. intro P. remember 0 as cost eqn:E.
   assert (pair : (room x -> joined x z) /\
     (~room x -> forall a, room a -> edge a x 0 -> joined a z)).
   { clear A. induction P.
     - split;[apply same|contradiction].
     - assert (c=0 /\ n=0) by lia. destruct H0; subst.
       destruct (IHP eq_refl descends B) as [C D].
       split.
       + intros R. destruct (room_dec y) as [F|F].
         * eapply ordinary; eauto.
         * exact (D F x R H).
       + intros F a R K. eapply shortcut;[exact R|exact F|exact K|exact H|].
         exact (C (descends _ _ H F)). }
   exact (proj1 pair A).
 - clear A B. intro P. induction P.
   + constructor.
   + exact (cons _ _ _ _ _ H0 IHP).
   + exact (cons _ _ _ _ _ H1 (cons _ _ _ _ _ H2 IHP)).
Qed.
End Graph.

Section Projection.
Context {X Y : Type} (edge : X -> X -> nat -> Prop) (project : X -> Y).
Hypothesis transport : forall x x' y c, project x=project x' ->
  edge x y c -> exists y', project y=project y' /\ edge x' y' c.

Theorem quotient x b n : path (link edge project) (project x) b n <->
  exists y, project y=b /\ path edge x y n.
Proof.
 split.
 - intro P. remember (project x) as a eqn:E.
   revert x E. induction P; intros u E.
   + exists u. split;[auto|constructor].
   + destruct H as (p&q&A&B&C).
     destruct (transport p u q c (eq_trans A E) C) as [v [V D]].
     destruct (IHP v (eq_trans (eq_sym B) V)) as [w [W F]].
     exists w. split;[exact W|econstructor;eauto].
 - intros (y&<-&P). induction P;[constructor|].
   econstructor;[exists x,y;auto|exact IHP].
Qed.
End Projection.
Print Assumptions single.
Print Assumptions compress.
Print Assumptions quotient.

(* For a reading certified in the sense of the base system, the one
   paid exit has to be the certification step. A pebble at the root
   need not itself be such a reading, since placement is free. *)
Section Meter.
Variable M : CertificationSystem.
Definition arrow (x y : cs_state M) (k : nat) :=
  exists i, cs_step M x i = y /\ cs_cost M i = k.

Lemma traces x y k : path arrow x y k <->
 exists p, cs_run M p x = y /\ cs_total_cost M p = k.
Proof.
 split.
 - intro P. induction P.
   + exists nil;auto.
   + destruct H as [i [A B]]. destruct IHP as [p [C D]].
     exists (i::p). simpl. rewrite A,B,D;auto.
 - intros [p [<- <-]]. revert x. induction p;intro x.
   + constructor.
   + simpl. econstructor;[exists a; auto|apply IHp].
Qed.

Lemma no_free_rise x y : free arrow x y ->
 cs_cert M x = false -> cs_cert M y = true -> False.
Proof.
 intros P A B. destruct (proj1 (traces x y 0) P) as [p [E D]].
 rewrite <-E in B. pose proof (universal_nfi_any_substrate M p x A B). lia.
Qed.

Theorem priced x y : cs_cert M x = false -> cs_cert M y = true ->
 ((exists p, cs_run M p x = y /\ cs_total_cost M p <= 1) <->
   exists a b, free arrow x a /\ arrow a b 1 /\ free arrow b y /\
               cs_cert M a = false /\ cs_cert M b = true).
Proof.
 intros A B. split.
 - intros (p&E&D).
   assert (R:seeded arrow x y).
   { apply single. exists (cs_total_cost M p). split;[apply traces;exists p;auto|auto]. }
   destruct R as [R|(a&b&P&H&Q)].
   + exfalso. exact (no_free_rise _ _ R A B).
   + exists a,b. repeat split;try assumption.
     * destruct (cs_cert M a) eqn:T;[exfalso;exact (no_free_rise _ _ P A T)|auto].
     * destruct (cs_cert M b) eqn:T;[auto|exfalso;exact (no_free_rise _ _ Q T B)].
 - intros (a&b&P&H&Q&_).
   assert (R:seeded arrow x y) by (right;exists a,b;auto).
   apply single in R. destruct R as [k [S D]].
   apply traces in S. destruct S as [p [E F]]. exists p;split;[exact E|lia].
Qed.
End Meter.
Print Assumptions priced.
