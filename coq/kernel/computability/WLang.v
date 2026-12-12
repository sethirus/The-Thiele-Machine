(** WLang: a small structured language over natural-number variables.

    W is the language the universal machine is written in.  Its statements
    add one to a variable, take one from it (stopping at zero), test it for
    zero, loop while it is not zero, and run statements in order.  Each of
    those is a few moves of a Turing machine's head, and WTuring.v compiles
    every W program straight to a finite Turing table.

    Two semantics.  [exec s v v'] is the big-step relation: run from store
    [v], [s] finishes with store [v'].  [wstep] is the small-step machine on
    a list of statements still to run and a store; it is total and
    deterministic, and a configuration with nothing left to run is halted.

    Results (closed):
      exec_deterministic   a statement finishes with at most one store.
      exec_steps           a finished big-step run is a small-step run to
                           the rest of the work.
      steps_exec           a small-step run from one statement to halting
                           is a finished big-step run.
      exec_iff_halts       the two agree exactly: [s] finishes from [v]
                           with [v'] iff the small-step machine halts with
                           [v'].
      wstep_halted_stays   a halted configuration stays put. *)

(* SCOPE NOTE: standalone proof scope.  A programming language and its
   semantics, with no machine and no price; it imports nothing from the
   foundation chain.  It connects to it through WTuring.v, which compiles
   W to the Turing machines of ProperSubsumption.v, and Universal.v, which
   lifts the result to a Thiele machine. *)

From Coq Require Import List Arith.PeanoNat Arith.Wf_nat Lia.
Import ListNotations.

(** * Stores *)

Definition store := nat -> nat.

Definition upd (v : store) (x n : nat) : store :=
  fun y => if Nat.eqb y x then n else v y.

Lemma upd_eq : forall v x n, upd v x n x = n.
Proof. intros. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_neq : forall v x y n, y <> x -> upd v x n y = v y.
Proof. intros. unfold upd. destruct (Nat.eqb_spec y x); [contradiction | reflexivity]. Qed.

(** * Statements *)

Inductive stmt : Type :=
| Skip : stmt
| Inc : nat -> stmt
| Dec : nat -> stmt
| Seq : stmt -> stmt -> stmt
| IfZ : nat -> stmt -> stmt -> stmt
| While : nat -> stmt -> stmt.

(** * Big-step semantics *)

Inductive exec : stmt -> store -> store -> Prop :=
| E_Skip : forall v, exec Skip v v
| E_Inc : forall x v, exec (Inc x) v (upd v x (S (v x)))
| E_Dec : forall x v, exec (Dec x) v (upd v x (pred (v x)))
| E_Seq : forall a b v v1 v2, exec a v v1 -> exec b v1 v2 -> exec (Seq a b) v v2
| E_IfZ_zero : forall x a b v v', v x = 0 -> exec a v v' -> exec (IfZ x a b) v v'
| E_IfZ_pos : forall x a b v v', v x <> 0 -> exec b v v' -> exec (IfZ x a b) v v'
| E_While_done : forall x s v, v x = 0 -> exec (While x s) v v
| E_While_loop : forall x s v v1 v2, v x <> 0 -> exec s v v1 -> exec (While x s) v1 v2 ->
                 exec (While x s) v v2.

Theorem exec_deterministic : forall s v v1 v2, exec s v v1 -> exec s v v2 -> v1 = v2.
Proof.
  intros s v v1 v2 H1. revert v2.
  induction H1; intros w H2; inversion H2; subst; try reflexivity; try contradiction;
    repeat match goal with
    | IH : forall w, exec ?s ?v w -> ?a = w, H : exec ?s ?v ?b |- _ =>
        let E := fresh in pose proof (IH _ H) as E; subst; clear H
    end; auto.
Qed.

(** * Small-step semantics *)

Definition wconf := (list stmt * store)%type.

Definition wstep (c : wconf) : wconf :=
  match fst c with
  | [] => c
  | Skip :: k => (k, snd c)
  | Inc x :: k => (k, upd (snd c) x (S (snd c x)))
  | Dec x :: k => (k, upd (snd c) x (pred (snd c x)))
  | Seq a b :: k => (a :: b :: k, snd c)
  | IfZ x a b :: k => if Nat.eqb (snd c x) 0 then (a :: k, snd c) else (b :: k, snd c)
  | While x s :: k =>
      if Nat.eqb (snd c x) 0 then (k, snd c) else (s :: While x s :: k, snd c)
  end.

Definition wsteps (n : nat) (c : wconf) : wconf := Nat.iter n wstep c.

Definition whalted (c : wconf) : Prop := fst c = [].

Lemma wstep_halted_stays : forall v, wstep ([], v) = ([], v).
Proof. reflexivity. Qed.

Lemma wsteps_halted : forall n v, wsteps n ([], v) = ([], v).
Proof. induction n; intros; unfold wsteps in *; simpl; [reflexivity |]. rewrite IHn. reflexivity. Qed.

Lemma wsteps_add : forall m n c, wsteps (m + n) c = wsteps n (wsteps m c).
Proof.
  unfold wsteps. intros m n c. rewrite Nat.add_comm. apply Nat.iter_add.
Qed.

Lemma wsteps_succ : forall n c, wsteps (S n) c = wsteps n (wstep c).
Proof.
  intros n c. change (S n) with (1 + n). rewrite wsteps_add. reflexivity.
Qed.

(** * From big steps to small steps *)

(** Running statement [s] in front of the work list [k] reaches [k] with the
    finishing store. *)
Lemma wsteps_one : forall c, wsteps 1 c = wstep c.
Proof. reflexivity. Qed.

Theorem exec_steps : forall s v v', exec s v v' ->
  forall k, exists n, wsteps n (s :: k, v) = (k, v').
Proof.
  induction 1; intro k.
  - exists 1. reflexivity.
  - exists 1. reflexivity.
  - exists 1. reflexivity.
  - destruct (IHexec1 (b :: k)) as [n1 H1]. destruct (IHexec2 k) as [n2 H2].
    exists (1 + n1 + n2). rewrite !wsteps_add, wsteps_one. cbn [wstep fst snd].
    rewrite H1. exact H2.
  - destruct (IHexec k) as [n Hn]. exists (1 + n). rewrite wsteps_add, wsteps_one.
    cbn [wstep fst snd]. rewrite (proj2 (Nat.eqb_eq _ _) H). exact Hn.
  - destruct (IHexec k) as [n Hn]. exists (1 + n). rewrite wsteps_add, wsteps_one.
    cbn [wstep fst snd]. rewrite (proj2 (Nat.eqb_neq _ _) H). exact Hn.
  - exists 1. rewrite wsteps_one. cbn [wstep fst snd]. rewrite (proj2 (Nat.eqb_eq _ _) H). reflexivity.
  - destruct (IHexec1 (While x s :: k)) as [n1 Hr1]. destruct (IHexec2 k) as [n2 Hr2].
    exists (1 + n1 + n2). rewrite !wsteps_add, wsteps_one. cbn [wstep fst snd].
    rewrite (proj2 (Nat.eqb_neq _ _) H). rewrite Hr1. exact Hr2.
Qed.

(** * From small steps to big steps *)

(** A run from [s :: k] that empties the work list passes through [k] with a
    store [s] finishes with, and the rest of the run goes on from there. *)
Lemma steps_split : forall n s k v v',
  wsteps n (s :: k, v) = ([], v') ->
  exists m v1, m <= n /\ exec s v v1 /\ wsteps (n - m) (k, v1) = ([], v').
Proof.
  induction n as [n IH] using (well_founded_induction lt_wf).
  intros s k v v' Hrun.
  destruct n as [|n].
  { simpl in Hrun. discriminate. }
  rewrite wsteps_succ in Hrun.
  destruct s as [| x | x | a b | x a b | x b]; cbn [wstep fst snd] in Hrun.
  - exists 1, v. split; [lia |]. split; [constructor |]. simpl. rewrite Nat.sub_0_r. exact Hrun.
  - exists 1, (upd v x (S (v x))). split; [lia |]. split; [constructor |].
    simpl. rewrite Nat.sub_0_r. exact Hrun.
  - exists 1, (upd v x (pred (v x))). split; [lia |]. split; [constructor |].
    simpl. rewrite Nat.sub_0_r. exact Hrun.
  - destruct (IH n ltac:(lia) a (b :: k) v v' Hrun) as [m1 [v1 [Hm1 [Ha Hr1]]]].
    destruct (IH (n - m1) ltac:(lia) b k v1 v' Hr1) as [m2 [v2 [Hm2 [Hb Hr2]]]].
    exists (1 + m1 + m2), v2. split; [lia |]. split; [econstructor; eassumption |].
    replace (S n - (1 + m1 + m2)) with (n - m1 - m2) by lia. exact Hr2.
  - destruct (Nat.eqb_spec (v x) 0) as [Hz | Hz].
    + destruct (IH n ltac:(lia) a k v v' Hrun) as [m [v1 [Hm [Ha Hr]]]].
      exists (S m), v1. split; [lia |]. split; [apply E_IfZ_zero; assumption |].
      replace (S n - S m) with (n - m) by lia. exact Hr.
    + destruct (IH n ltac:(lia) b k v v' Hrun) as [m [v1 [Hm [Hb Hr]]]].
      exists (S m), v1. split; [lia |]. split; [apply E_IfZ_pos; assumption |].
      replace (S n - S m) with (n - m) by lia. exact Hr.
  - destruct (Nat.eqb_spec (v x) 0) as [Hz | Hz].
    + exists 1, v. split; [lia |]. split; [apply E_While_done; assumption |].
      simpl. rewrite Nat.sub_0_r. exact Hrun.
    + destruct (IH n ltac:(lia) b (While x b :: k) v v' Hrun) as [m1 [v1 [Hm1 [Hb Hr1]]]].
      destruct (IH (n - m1) ltac:(lia) (While x b) k v1 v' Hr1) as [m2 [v2 [Hm2 [Hw Hr2]]]].
      exists (1 + m1 + m2), v2. split; [lia |].
      split; [eapply E_While_loop; eassumption |].
      replace (S n - (1 + m1 + m2)) with (n - m1 - m2) by lia. exact Hr2.
Qed.

Theorem steps_exec : forall n s v v', wsteps n ([s], v) = ([], v') -> exec s v v'.
Proof.
  intros n s v v' H.
  destruct (steps_split n s [] v v' H) as [m [v1 [_ [Hs Hr]]]].
  rewrite wsteps_halted in Hr. injection Hr as <-. exact Hs.
Qed.

Theorem exec_iff_halts : forall s v v',
  exec s v v' <-> exists n, wsteps n ([s], v) = ([], v').
Proof.
  intros s v v'. split.
  - intro H. exact (exec_steps s v v' H []).
  - intros [n H]. exact (steps_exec n s v v' H).
Qed.
