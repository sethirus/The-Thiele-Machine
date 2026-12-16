(* Four clocks, using only pages for the forest under the target.
   A page gives the predicate "finite and <= t" for the printed cost.
   Both budgets are upper bounds. No assumption on the order of pivots. *)
From Coq Require Import List Bool Arith Lia.
Require Import Sink.
Import ListNotations.
Set Implicit Arguments.

Section Pages.
Context {A:Type} (edge:A->A->nat->Prop).
Fixpoint page (pivots:list A) (x y:A) (t m:nat) : Prop :=
  match pivots with
  | [] => x=y \/ (1<=t /\ exists p,p<=m /\ edge x y p)
  | z::r => page r x y t m \/
      exists i p j q, page r x z i p /\ page r z y j q /\ i+j<=t /\ p+q<=m
  end.

Lemma direct r x y t m : page [] x y t m -> page r x y t m.
Proof. induction r;auto. intro h;left;auto. Qed.

Lemma realize r x y t m : page r x y t m ->
    exists i p,path edge x y i p /\ i<=t /\ p<=m.
Proof.
  induction r as [|z r ih] in x,y,t,m|-*.
  - intros [->|[ht [p [hp e]]]].
    + exists 0,0. split;[constructor|lia].
    + exists 1,p. split;[|lia].
      rewrite <- (Nat.add_0_r p) at 1. econstructor;[exact e|constructor].
  - intros [a|(i&p&j&q&a&b&u&v)];[apply ih;exact a|].
    destruct (ih _ _ _ _ a) as (k&w&g&lo&ls).
    destruct (ih _ _ _ _ b) as (l&d&h&hi&hs).
    exists (k+l),(w+d). split;[eapply join;eauto|lia].
Qed.

Lemma through r x y z i p j q : In z r ->
  page r x z i p -> page r z y j q -> page r x y (i+j) (p+q).
Proof.
  induction r as [|u r ih] in x,y,z,i,p,j,q|-*;[contradiction|].
  intros k [a|(ta&ma&tb&mb&a&b&ab&cd)] [c|(tc&mc&td&md&c&d&ef&gh)].
  - destruct k as [->|k].
    + right;exists i,p,j,q;auto.
    + left;eauto.
  - right. destruct k as [->|k].
    + exists i,p,td,md;repeat split;auto;lia.
    + exists (i+tc),(p+mc),td,md. split;[eapply ih;eauto|]. split;auto;lia.
  - right. destruct k as [->|k].
    + exists ta,ma,j,q;repeat split;auto;lia.
    + exists ta,ma,(tb+j),(mb+q). split;auto. split;[eapply ih;eauto|lia].
  - right. exists ta,ma,td,md;repeat split;auto;lia.
Qed.

Lemma complete r (all:forall x,In x r) x y t m :
   path edge x y t m -> page r x y t m.
Proof.
  induction 1 as [x|x y z t m p e tr ih].
  - apply direct. now left.
  - change (page r x z (1+t) (p+m)). eapply through;[exact (all y)| |exact ih].
    apply direct. right. split;[lia|exists p;auto].
Qed.
End Pages.

Section Clocks.
Context {A:Type} (boards:list A) (all:forall x,In x boards).
Variable O:A.
Variable ready:A->Prop.
Variable forest:bool->A->A->nat->Prop.
Hypothesis drop:forall f x y p, forest f x y p -> forest false x y p.
Local Notation step := (move ready forest).
Local Notation D := (fun f => page (forest f) boards).

(* Project to the forest. This deletes every earlier visit to the root. *)
Lemma project s z t m : path step s z t m ->
  exists u n,path (forest false) (fst s) (fst z) u n /\ u<=t /\ n<=m.
Proof.
  induction 1 as [x|x y z t m p e tr (u&n&h&lo&ls)].
  - exists 0,0. split;[constructor|lia].
  - destruct e;cbn in *.
    + exists (S u),(p+n). split;[econstructor;[eapply drop;eauto|exact h]|lia].
    + exists u,n;split;auto;lia.
    + exists u,n;split;auto;lia.
    + exists u,n;split;auto;lia.
Qed.

Lemma install f x y t m : path (forest f) x y t m ->
  path step (x,f) (y,f) t m.
Proof. induction 1;[constructor|econstructor;[constructor|];eauto]. Qed.

(* Last placement. If there is a later placement use its cut and
   project this earlier move. Otherwise the whole suffix stays high. *)
Lemma last_cut s z t m : path step s z t m -> snd z=true ->
   (snd s=true /\ path (forest true) (fst s) (fst z) t m) \/
   exists b i p j q, ready b /\ path (forest false) (fst s) b i p /\
       path (forest true) b (fst z) j q /\ i+1+j<=t /\ p+q<=m.
Proof.
  induction 1 as [x|x y z t m v e tr ih]; intro finish.
  - left;split;auto;constructor.
  - destruct (ih finish) as [[high h]|(b&i&p&j&q&r&g&h&lo&ls)].
    + destruct e;cbn in *;try discriminate.
      * subst. left. split;auto. econstructor;eauto.
      * right. exists x,0,0,t,m. repeat split;auto;try constructor;lia.
    + right. destruct (project (@more (A*bool)%type step x y y 0 0 v e (stop step y))) as (k&a&l&lx&u).
      exists b,(k+i),(a+p),j,q. split;auto. split;[eapply join;eauto|]. split;auto;lia.
Qed.

Definition visit T M := exists t m, reach O ready forest t m /\ t<=T /\ m<=M.
Definition clean T M := exists t m, path step (O,false) (O,true) t m /\ t<=T /\ m<=M.
Definition outbound T M := exists b i p,ready b /\ D false O b i p /\ i+1<=T /\ p<=M.
Definition both f ticks T M := exists b i p j q,
  ready b /\ D false O b i p /\ D f b O j q /\ i+ticks+j<=T /\ p+q<=M.

Theorem visit_clock T M : visit T M <-> outbound T M.
Proof.
  split.
  - intros (t&m&[z w]&lo&ls).
    destruct (last_cut w eq_refl) as [[e _]|(b&i&p&j&q&r&g&h&l&u)];[discriminate|].
    exists b,i,p. split;auto. split;[apply complete;auto|lia].
  - intros (b&i&p&r&g&l&u).
    destruct (realize _ _ _ _ _ _ g) as (k&a&h&x&y).
    exists (k+1),(a+0). split;[|lia]. exists b.
    eapply join;[apply install;exact h|]. change (path step (b,false) (b,true) 1 (0+0)).
    econstructor;[apply place;auto|constructor].
Qed.

Theorem clean_clock T M : clean T M <-> both true 1 T M.
Proof.
  split.
  - intros (t&m&w&lo&ls).
    destruct (last_cut w eq_refl) as [[e _]|(b&i&p&j&q&r&g&h&l&u)];[discriminate|].
    exists b,i,p,j,q. split;auto. split;[apply complete;auto|]. split;[apply complete;auto|lia].
  - intros (b&i&p&j&q&r&g&h&l&u).
    destruct (realize _ _ _ _ _ _ g) as (k&a&w&x&y). destruct (realize _ _ _ _ _ _ h) as (d&c&v&z&s).
    exists (k+S d),(a+(0+c)). split;[|lia].
    eapply join;[apply install;exact w|]. econstructor;[apply place;exact r|].
    apply install;exact v.
Qed.

Theorem record_clock copy T M :
  job O ready forest copy T (S M) <-> both false (2+extra copy) T M.
Proof.
  rewrite exact_normal by exact drop. split.
  - intros (b&i&p&j&q&r&g&h&l&u).
    destruct (project g) as (k&a&w&x&y). destruct (project h) as (d&c&v&z&s).
    exists b,k,a,d,c. split;auto.
    split;[apply complete;auto|]. split;[apply complete;auto|lia].
  - intros (b&i&p&j&q&r&g&h&l&u).
    destruct (realize _ _ _ _ _ _ g) as (k&a&w&x&y).
    destruct (realize _ _ _ _ _ _ h) as (d&c&v&z&s).
    exists b,k,a,d,c. split;auto. split;[apply install;auto|]. split;[apply install;auto|lia].
Qed.

Hypothesis turn:forall f x y,forest f x y 0 -> forest f y x 0.
Lemma backwards f x y t : path (forest f) x y t 0 -> path (forest f) y x t 0.
Proof.
  intro h. remember 0 as m eqn:e in h. induction h as [u|u v w k n p a b ih];[constructor|].
  assert (p=0) by lia. subst p. replace (S k) with (k+1) by lia.
  change (path (forest f) w u (k+1) (0+0)). eapply join;[apply ih;lia|].
  change (path (forest f) v u 1 (0+0)). econstructor;[exact (turn a)|constructor].
Qed.

Theorem free_clean T : clean T 0 <->
  exists b i j,ready b /\ D false O b i 0 /\ D true O b j 0 /\ i+1+j<=T.
Proof.
  rewrite clean_clock. split.
  - intros (b&i&p&j&q&r&g&h&l&u). assert (p=0) by lia. assert (q=0) by lia. subst.
    destruct (realize _ _ _ _ _ _ h) as (d&c&v&z&s). assert (c=0) by lia. subst.
    exists b,i,d. split;auto. split;auto. split;[apply complete;auto using backwards|lia].
  - intros (b&i&j&r&g&h&l). destruct (realize _ _ _ _ _ _ h) as (d&c&v&z&s).
    assert (c=0) by lia. subst. exists b,i,0,d,0. split;auto. split;auto.
    split;[apply complete;auto using backwards|lia].
Qed.

Theorem free_record copy T : job O ready forest copy T 1 <->
    exists t, outbound t 0 /\ 2*t+extra copy<=T.
Proof.
  rewrite free_clock by auto. split.
  - intros (t&h&b). exists t. split;auto. apply visit_clock. exists t,0;auto.
  - intros (t&h&b). apply visit_clock in h as (i&p&e&l&u).
    assert (p=0) by lia. subst. exists i;split;auto;lia.
Qed.
End Clocks.
Print Assumptions complete.
Print Assumptions realize.
Print Assumptions visit_clock.
Print Assumptions clean_clock.
Print Assumptions record_clock.
Print Assumptions free_clean.
Print Assumptions free_record.
