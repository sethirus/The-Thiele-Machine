(* One button at a time. In this local view x is the board away from
   that button's square. Neighbours and room for one more depend on x.
   Count only feasible boards for the lower (collision) witnesses. *)
From Coq Require Import Arith Bool Lia.
Require Import Sink.
Set Implicit Arguments.
Section Prices.
Context {A : Type}.
Variable enabled : A -> bool.
Definition toggle (s : A * bool) :=
  if enabled (fst s) then (fst s,negb (snd s)) else s.
Lemma self_inverse s : toggle (toggle s) = s.
Proof. destruct s as [x b]. unfold toggle; simpl. destruct (enabled x) eqn:E; simpl; rewrite E;
       [rewrite negb_involutive|]; reflexivity. Qed.
Definition clear (s : A * bool) := (fst s,false).
Theorem clear_fibre x s :
  clear s = (x,false) <-> s = (x,false) \/ s = (x,true).
Proof. destruct s as [a []]; unfold clear; cbn; intuition congruence. Qed.

Definition put (copy : bool) (s : A * bool * bool) :=
  match s with
  | (x,true,false) => (x,copy,true)
  | _ => s
  end.
Lemma permanent copy x t : snd (put copy (x,t,true)) = true.
Proof. destruct t; reflexivity. Qed.
Theorem exactly_two copy x b r s :
  put copy s = (x,b,r) <->
  (s = (x,b,r) /\ (b = false \/ r = true)) \/
  (s = (x,true,false) /\ b = copy /\ r = true).
Proof.
  destruct s as [[y []] []],copy,b,r; cbn; intuition congruence.
Qed.
Theorem commit_collision copy x :
  (x,true,false) <> (x,copy,true) /\
  put copy (x,true,false) = put copy (x,copy,true).
Proof. destruct copy; split; congruence || reflexivity. Qed.
End Prices.

(* A description independent of the numbering of the vertices. Adding
   relates X to X with one more non-target penny. Its guard tests all
   incoming neighbours on X. The sink is absent from every such list. *)
Section Graph.
Context {B : Type}.
Variable empty : B.
Variable size : B -> nat.
Variable room : nat.
Variable add : B -> B -> Prop.
Variable allowed : B -> B -> Prop.
Variable supported : B -> Prop.
Hypothesis smaller : forall y, y <> empty ->
  exists x, add x y /\ size x < size y.
Hypothesis empty_dec : forall y, {y = empty} + {y <> empty}.
Definition spare x (f : bool) := size x + (if f then 1 else 0) < room.
Definition ready_here x := supported x /\ spare x false.
Definition sides f x y p :=
  (p = 1 /\ add y x) \/
  (p = 0 /\ ((add x y /\ allowed x y /\ spare x f) \/
             (add y x /\ allowed y x /\ spare y f))).
Lemma drops f x y p : sides f x y p -> sides false x y p.
Proof. unfold sides, spare. destruct f; simpl; intuition lia. Qed.
Lemma symmetric f x y : sides f x y 0 -> sides f y x 0.
Proof. unfold sides. intuition congruence. Qed.


Lemma return_empty x :
  exists t m, walk ready_here sides (x,false) (empty,false) t m.
Proof.
  remember (size x) as n eqn:E. revert x E.
  induction n using lt_wf_ind. intros x E.
  destruct (empty_dec x) as [->|D]; [exists 0,0; constructor|].
  destruct (smaller D) as (y & take & lt).
  destruct (H (size y) ltac:(lia) y eq_refl) as (t & m & rest).
  exists (S t),(1+m). eapply more; [apply side; left; split; [reflexivity|exact take]|exact rest].
Qed.

Theorem possible copy :
  (exists t c, job empty ready_here sides copy t c) <->
  (exists d m, reach empty ready_here sides d m).
Proof.
  split.
  - intros (t & c & job_done).
    destruct (cannot_make_answer job_done) as (i & p & r & _). now exists i,p.
  - intros (t & m & x & out). destruct (return_empty x) as (u & n & back).
    exists (t+1+S u),(S (m+1+n)). apply exact_pair. destruct copy.
    + exists x,t,m,(S u),(1+n). split; [assumption|]. split; [|lia].
      eapply more; [apply wipe|exact back].
    + exists x,t,m,u,n. split; [assumption|]. split; [exact back|lia].
Qed.

Theorem graph_clock copy t :
   job empty ready_here sides copy t 1 <->
   exists d, reach empty ready_here sides d 0 /\ 2*d+extra copy <= t.
Proof. apply free_clock; [apply drops|apply symmetric]. Qed.

Theorem graph_offset t c :
   job empty ready_here sides true (S t) c <-> job empty ready_here sides false t c.
Proof. apply copy_offset, drops. Qed.
End Graph.

Print Assumptions self_inverse.
Print Assumptions clear_fibre.
Print Assumptions permanent.
Print Assumptions exactly_two.
Print Assumptions commit_collision.
Print Assumptions possible.
Print Assumptions graph_clock.
Print Assumptions graph_offset.
