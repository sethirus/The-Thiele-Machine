(* An external input occupies no slot. Once erased it can never return.
   State X includes the whole board and the sign. An operation still
   possible without the input is also possible with it: the lift can
   still be paid even if there is now a free alternative. *)
From Coq Require Import Arith Bool Lia.
Require Import Sink.
Set Implicit Arguments.

Section Outside.
Context {X : Type}.
Variable available absent : X -> X -> nat -> Prop.
Hypothesis keep : forall x y p, absent x y p -> available x y p.

Inductive button : X * bool -> X * bool -> nat -> Prop :=
| use x y p : available x y p -> button (x,true) (y,true) p
| after x y p : absent x y p -> button (x,false) (y,false) p
| erase x : button (x,true) (x,false) 1.

Definition present (s : X * bool) := if snd s then 1 else 0.

Lemma project s z t m : path button s z t m ->
  exists i p, path available (fst s) (fst z) i p /\
    t + present z = i + present s /\ m + present z = p + present s.
Proof.
  intro H. induction H as [s|x y z t m p e tail [i [q [P [T M]]]]].
  - exists 0,0. split; [constructor|lia].
  - destruct e; unfold present in *; cbn in *.
    + exists (S i),(p+q). split; [econstructor; eauto|lia].
    + exists (S i),(p+q). split; [econstructor; eauto|lia].
    + exists i,q. split; [assumption|lia].
Qed.

Lemma append_wipe x y i p : path available x y i p ->
  path button (x,true) (y,false) (S i) (S p).
Proof.
  intro H. induction H.
  - eapply more with (p:=1) (m:=0); [apply erase|constructor].
  - rewrite <- Nat.add_succ_r. econstructor; [apply use; eauto|assumption].
Qed.

Theorem postpone x y t m :
  path button (x,true) (y,false) t m <->
  exists i p, path available x y i p /\ t = S i /\ m = S p.
Proof.
  split.
  - intro H. destruct (project H) as (i & p & P & T & M).
    exists i,p. unfold present in *. cbn in *. split; [exact P|lia].
  - intros (i & p & P & -> & ->). now apply append_wipe.
Qed.

Theorem deadline x y T M :
  (exists t m, path button (x,true) (y,false) t m /\ t <= S T /\ m <= S M) <->
  (exists i p, path available x y i p /\ i <= T /\ p <= M).
Proof.
  split.
  - intros (t & m & H & A & B). apply postpone in H as (i & p & P & E & F).
    exists i,p. split; [assumption|lia].
  - intros (i & p & H & A & B). exists (S i),(S p).
    split; [now apply append_wipe|lia].
Qed.
End Outside.
Print Assumptions postpone.
Print Assumptions deadline.
