(* Sink targets. Split the board into everything else and one occupancy bit.
   Times and prices of paths are exact. Only feasibility uses upper bounds. *)
From Coq Require Import Arith Bool Lia.
Set Implicit Arguments.

Section Paths.
Context {Space : Type}.
Variable edge : Space -> Space -> nat -> Prop.
Inductive path : Space -> Space -> nat -> nat -> Prop :=
| stop x : path x x 0 0
| more x y z t m p : edge x y p -> path y z t m -> path x z (S t) (p+m).

Lemma join x y z t m u n : path x y t m -> path y z u n -> path x z (t+u) (m+n).
Proof.
  intros H R. induction H; simpl; auto.
  rewrite <- Nat.add_assoc. econstructor; eauto.
Qed.
End Paths.

Section Sink.
Context {B : Type}.
Variable empty : B.
Variable ready : B -> Prop.
(* Other carries the target occupancy, source, destination, and mark price.
   A sink cannot be a required predecessor. A free lift reverses a placement. *)
Variable other : bool -> B -> B -> nat -> Prop.
Hypothesis omit : forall f x y p, other f x y p -> other false x y p.
Hypothesis turn : forall f x y, other f x y 0 -> other f y x 0.

Definition board := (B * bool)%type.
Inductive move : board -> board -> nat -> Prop :=
| side f x y p : other f x y p -> move (x,f) (y,f) p
| place x : ready x -> move (x,false) (x,true) 0
| lift x : ready x -> move (x,true) (x,false) 0
| wipe x : move (x,true) (x,false) 1.

Definition walk := path move.
Definition blank : board := (empty,false).
Definition extra (copy : bool) := if copy then 1 else 0.

(* Ignore every touch of the target. Save at least one tick if its bit differs. *)
Lemma erase_target s z t m : walk s z t m ->
  exists u n, walk (fst s,false) (fst z,false) u n /\
    u + (if Bool.eqb (snd s) (snd z) then 0 else 1) <= t /\ n <= m.
Proof.
  intros H. induction H as [x|x y z t m p e tail [u [n [q [time cost]]]]].
  - exists 0,0. rewrite Bool.eqb_reflx. repeat split; constructor.
  - destruct e; cbn in *.
    + exists (S u),(p+n). split.
      * econstructor; [constructor; eapply omit; eauto | exact q].
      * lia.
    + exists u,n. split; [assumption|]. destruct (snd z); cbn in *; lia.
    + exists u,n. split; [assumption|]. destruct (snd z); cbn in *; lia.
    + exists u,n. split; [assumption|]. destruct (snd z); cbn in *; lia.
Qed.

(* Select the first placement and drop every later target move. *)
Lemma first_place s z t m : walk s z t m ->
  snd s = false -> snd z = true ->
  exists b i p j q, ready b /\ walk s (b,false) i p /\ walk (b,false) (fst z,false) j q
       /\ i + 1 + j <= t /\ p + q <= m.
Proof.
  intros H. induction H as [x|x y z t m c e tail IH]; intros A Z; [congruence|].
  destruct e; cbn in A; try discriminate.
  - destruct (IH A Z) as (b & i & r & j & q & ok & pre & post & time & cost).
    exists b,(S i),(p+r),j,q. split; [assumption|]. split.
    + econstructor; [constructor; eassumption|exact pre].
    + split; [exact post|lia].
  - destruct (erase_target tail) as (j & q & post & time & cost).
    exists x,0,0,j,q. split; [assumption|]. split; [constructor|].
    split; [exact post|lia].
Qed.

Variable copy : bool.
Definition state := (board * bool)%type.
Inductive button : state -> state -> nat -> Prop :=
| press s z p r : move s z p -> button (s,r) (z,r) p
| commit x : button ((x,true),false) ((x,copy),true) 1
| idle s p : button s s p.

(* Idle covers ineffective instructions, including repeated commits.
   Removing these only improves both budgets. *)
Lemma peel s z t m : path button s z t m -> snd s = true ->
  exists i p, walk (fst s) (fst z) i p /\ i <= t /\ p <= m.
Proof.
  intros H. induction H as [x|x y z t m c e tail IH]; intro A.
  - exists 0,0. split; [constructor|lia].
  - destruct e; cbn in A; try discriminate.
    + destruct (IH A) as (i & d & rest & time & cost).
      exists (S i),(p+d). split; [econstructor; eauto|lia].
    + destruct (IH A) as (i & r & rest & time & cost).
      exists i,r. split; [assumption|lia].
Qed.

Lemma split_run s z t m : path button s z t m ->
  snd s = false -> snd z = true ->
  exists b i p j q, walk (fst s) (b,true) i p /\ walk (b,copy) (fst z) j q /\
      i + 1 + j <= t /\ p + 1 + q <= m.
Proof.
  intros H. induction H as [x|x y z t m c e tail IH]; intros A Z; [congruence|].
  destruct e.
  - destruct (IH A Z) as (b & i & d & j & q & out & back & time & cost).
    exists b,(S i),(p+d),j,q. split; [econstructor; eauto|]. split; [assumption|lia].
  - destruct (peel tail eq_refl) as (j & q & back & time & cost).
    exists x,0,0,j,q. split; [constructor|]. split; [assumption|lia].
  - destruct (IH A Z) as (b & i & d & j & q & out & back & time & cost).
    exists b,i,d,j,q. split; [assumption|]. split; [assumption|lia].
Qed.

Lemma embed s z i p r : walk s z i p -> path button (s,r) (z,r) i p.
Proof.
  intros H. induction H; [constructor|econstructor; [constructor|]; eauto].
Qed.

Definition job T C := exists t m, path button (blank,false) (blank,true) t m /\
                                  t <= T /\ m <= C.
Definition via T M := exists b i p j q,
  walk blank (b,true) i p /\ walk (b,copy) blank j q /\ i+1+j <= T /\ p+q <= M.
Definition normal T M := exists b i p j q,
  ready b /\ walk blank (b,false) i p /\ walk (b,false) blank j q /\
  i+2+extra copy+j <= T /\ p+q <= M.


Theorem exact_pair T M : job T (S M) <-> via T M.
Proof.
  split.
  - intros (t & m & P & ht & hm).
    destruct (split_run P eq_refl eq_refl) as (b & i & p & j & q & pre & post & time & cost).
    exists b,i,p,j,q. split; [assumption|]. split; [assumption|lia].
  - intros (b & i & p & j & q & pre & post & time & cost).
    exists (i+S j),(p+(1+q)). split; [|lia].
    eapply join; [exact (embed false pre)|]. econstructor; [apply commit|now apply embed].
Qed.

Theorem zero_bill T : ~job T 0.
Proof.
  intros (t & m & P & ht & hm).
  destruct (split_run P eq_refl eq_refl) as (b & i & p & j & q & pre & post & time & cost).
  lia.
Qed.

Theorem exact_normal T M : job T (S M) <-> normal T M.
Proof.
  rewrite exact_pair. split.
  - intros (c & t & m & u & n & pre & post & time & cost).
    destruct (first_place pre eq_refl eq_refl)
      as (b & i & p & j & q & ok & out & rest & ht & hm).
    destruct (erase_target post) as (k & r & back & kt & kr).
    exists b,i,p,(j+k),(q+r). split; [assumption|]. split; [assumption|].
    split; [eapply join; [exact rest|exact back]|]. destruct copy; cbn in *; lia.
  - intros (b & i & p & j & q & ok & out & back & time & cost).
    exists b,(i+1),(p+0),(extra copy + j),q. split.
    + eapply join; [exact out|]. eapply more with (p:=0) (m:=0); [apply place; exact ok|constructor].
    + split; [|lia]. destruct copy; [|exact back].
      change (walk (b,true) blank (S j) (0+q)).
      eapply more with (p:=0) (m:=q); [apply lift; exact ok|exact back].
Qed.


Lemma reverse_move s z : move s z 0 -> move z s 0.
Proof.
  inversion 1; subst; constructor; auto.
Qed.

Lemma free_reverse s z t : walk s z t 0 -> walk z s t 0.
Proof.
  intros H. remember 0 as cost eqn:E in H. induction H.
  - constructor.
  - assert (p = 0 /\ m = 0) as [P M] by lia. subst p m.
    replace (S t) with (t+1) by lia. change (walk z x (t+1) (0+0)).
    eapply join; [now apply IHpath|].
    eapply more with (p:=0) (m:=0); [apply reverse_move; eassumption|constructor].
Qed.

Definition reach i p := exists b, walk blank (b,true) i p.

Lemma finish_reach b i p : ready b -> walk blank (b,false) i p -> reach (S i) p.
Proof.
  intros ok out. exists b. rewrite <- Nat.add_1_r, <- (Nat.add_0_r p).
  eapply join; [exact out|]. eapply more with (p:=0) (m:=0); [constructor; assumption|constructor].
Qed.

Theorem free_clock T :
  job T 1 <-> exists d, reach d 0 /\ 2*d+extra copy <= T.
Proof.
  rewrite (exact_normal T 0). split.
  - intros (b & i & p & j & q & ok & out & back & time & cost).
    assert (p = 0 /\ q = 0) as [P Q] by lia. subst p q.
    destruct (le_dec i j).
    + exists (S i). split; [eapply finish_reach; eauto|lia].
    + exists (S j). split; [eapply finish_reach; [exact ok|now apply free_reverse]|lia].
  - intros (d & [c pre] & time).
    destruct (first_place pre eq_refl eq_refl)
      as (b & i & p & j & q & ok & out & rest & ht & hm).
    assert (p = 0) by lia. subst p. exists b,i,0,i,0.
    split; [assumption|]. split; [assumption|]. split; [now apply free_reverse|lia].
Qed.

Theorem free_ever : (exists t, job t 1) <-> exists d, reach d 0.
Proof.
  split.
  - intros [t H]. apply free_clock in H. destruct H as (d & r & _). now exists d.
  - intros [d H]. exists (2*d+extra copy). apply free_clock. exists d. auto.
Qed.

Theorem paid_return T M R :
  (forall i p, reach i p -> R <= p) -> 0 < R ->
  job T (S M) -> R + 1 <= M.
Proof.
  intros lower pos H. apply exact_normal in H.
  destruct H as (b & i & p & j & q & ok & out & back & time & cost).
  pose proof (lower _ _ (finish_reach ok out)).
  destruct q; [|lia]. pose proof (lower _ _ (finish_reach ok (free_reverse back))). lia.
Qed.


Theorem cannot_make_answer T C :
  job T C -> exists i p, reach i p /\ i < T /\ p < C.
Proof.
  intros (t & m & H & time & cost).
  destruct (split_run H eq_refl eq_refl) as (b & i & p & j & q & pre & post & ht & hm).
  exists i,p. split; [now exists b|lia].
Qed.

End Sink.

Section Compare.
Context {B : Type}.
Variable empty : B.
Variable ready : B -> Prop.
Variable other : bool -> B -> B -> nat -> Prop.
Hypothesis omit : forall f x y p, other f x y p -> other false x y p.
Let settle := job empty ready other.

Theorem copy_offset T C :
   settle true (S T) C <-> settle false T C.
Proof.
  unfold settle. destruct C.
  - split; intros H; apply zero_bill in H; contradiction.
  - rewrite !exact_normal by assumption. unfold normal. cbn.
    split; intros (b & i & p & j & q & ok & out & back & time & cost);
      exists b,i,p,j,q; repeat split; try assumption; lia.
Qed.

Theorem clean_handoff t m :
  walk ready other (empty,false) (empty,true) t m ->
  settle false (t+1) (1+m) /\ settle true (t+2) (1+m).
Proof.
  intros H. assert (A : settle false (t+1) (1+m)).
  { unfold settle. apply (proj2 (exact_pair empty ready other false (t+1) m)).
    exists empty,t,m,0,0. split; [assumption|]. split; [constructor|lia]. }
  split; [exact A|]. replace (t+2) with (S (t+1)) by lia. now apply copy_offset.
Qed.

End Compare.
Print Assumptions exact_pair.
Print Assumptions zero_bill.
Print Assumptions exact_normal.
Print Assumptions copy_offset.
Print Assumptions free_clock.
Print Assumptions free_ever.
Print Assumptions paid_return.
Print Assumptions clean_handoff.
Print Assumptions cannot_make_answer.

Require Import UniversalCertificationCost.
From Coq Require Import List.
(* Project every instruction to one edge, keeping both length and bill. *)
Theorem machine_path (C : CertificationSystem) {B : Type}
    (view : cs_state C -> B) (edge : B -> B -> nat -> Prop)
    (act : forall s i, edge (view s) (view (cs_step C s i)) (cs_cost C i)) s w :
  path edge (view s) (view (cs_run C w s)) (length w) (cs_total_cost C w).
Proof.
  revert s. induction w; intro s; simpl; [constructor|].
  econstructor; [apply act|apply IHw].
Qed.
