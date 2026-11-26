(* SCOPE NOTE: standalone proof scope.  A short check written beside the book: it
   states its machines as definitions on the Coq standard library alone and does
   not import the foundation chain. *)
(** Registers and the lambda calculus, each as a whole state and a rule for
    the next one.

    Chapter one says every machine you can write down as a whole state and a
    rule for the next state has the pencil counter's shape, and that the other ways of
    writing computation down, registers instead of a tape and Church's lambda
    calculus, are each a whole state and a rule for the next one too.  The pencil
    counter's shape is a kind of thing and a move that takes each thing to the
    next ([shape]).  This file writes both down that way and runs each on an
    example.  It doesn't prove they compute what Turing's machine does; the
    book cites that.

      any_whole_state_and_rule_has_page_ones_shape
                                by definition: a whole state and a rule for
                                the next one is the pencil counter's shape.
      registers_add_two_and_three
                                a register machine written this way moves
                                3 into 2 and stops at 5, and a stopped
                                machine stays where it is.
      lambda_takes_a_step, lambda_at_rest_stays
                                the lambda calculus written this way takes
                                one beta step, and a term with no step left
                                stays where it is. *)

From Coq Require Import List Arith.
Import ListNotations.

(** The pencil counter's shape: a kind of thing, and a move to the next thing. *)
Record shape : Type := { thing : Type; next : thing -> thing }.

Theorem any_whole_state_and_rule_has_page_ones_shape :
  forall (S : Type) (rule : S -> S), exists sh : shape, thing sh = S.
Proof. intros S rule. exists {| thing := S; next := rule |}. reflexivity. Qed.

(** ** Registers *)

(** Numbered instructions: add one to a register and go to j; take one from a
    register and go to j, or go to k if it's already zero; stop. *)
Inductive instr : Type := Inc (r j : nat) | DecJz (r j k : nat) | Halt.

Definition get (rs : list nat) (r : nat) : nat := nth r rs 0.

Fixpoint set (rs : list nat) (r v : nat) {struct r} : list nat :=
  match r, rs with
  | 0, [] => [v]
  | 0, _ :: t => v :: t
  | S r', [] => 0 :: set [] r' v
  | S r', h :: t => h :: set t r' v
  end.

(** The whole state is the instruction number and every register.  A stopped
    machine is still somewhere on the next tick: it stays where it is. *)
Definition reg_step (prog : list instr) (st : nat * list nat) : nat * list nat :=
  let (pc, rs) := st in
  match nth_error prog pc with
  | Some (Inc r j) => (j, set rs r (S (get rs r)))
  | Some (DecJz r j k) =>
      match get rs r with 0 => (k, rs) | S n => (j, set rs r n) end
  | _ => (pc, rs)
  end.

Definition registers (prog : list instr) : shape :=
  {| thing := nat * list nat; next := reg_step prog |}.

(** Move register 1 into register 0, one at a time, then stop. *)
Definition add_prog : list instr := [DecJz 1 1 2; Inc 0 0; Halt].

Fixpoint run {S : Type} (f : S -> S) (n : nat) (s : S) : S :=
  match n with 0 => s | S m => run f m (f s) end.

Theorem registers_add_two_and_three :
  run (next (registers add_prog)) 7 (0, [2; 3]) = (2, [5; 0]) /\
  next (registers add_prog) (2, [5; 0]) = (2, [5; 0]).
Proof. split; reflexivity. Qed.

(** ** The lambda calculus *)

(** Terms, with each variable named by how many binders up it points. *)
Inductive term : Type := Var (n : nat) | Lam (b : term) | App (f a : term).

Fixpoint lift (k c : nat) (t : term) : term :=
  match t with
  | Var n => if Nat.ltb n c then Var n else Var (n + k)
  | Lam b => Lam (lift k (S c) b)
  | App f a => App (lift k c f) (lift k c a)
  end.

(** Put s in for variable j, and close the gap the binder leaves. *)
Fixpoint subst (j : nat) (s : term) (t : term) : term :=
  match t with
  | Var n => if Nat.eqb n j then s else if Nat.ltb j n then Var (pred n) else Var n
  | Lam b => Lam (subst (S j) (lift 1 0 s) b)
  | App f a => App (subst j s f) (subst j s a)
  end.

(** One step, leftmost and outermost first; none when no step is left. *)
Fixpoint step1 (t : term) : option term :=
  match t with
  | App (Lam b) a => Some (subst 0 a b)
  | App f a =>
      match step1 f with
      | Some f' => Some (App f' a)
      | None => match step1 a with Some a' => Some (App f a') | None => None end
      end
  | Lam b => match step1 b with Some b' => Some (Lam b') | None => None end
  | Var _ => None
  end.

(** The whole state is the term; a term with no step left stays where it is. *)
Definition lam_next (t : term) : term :=
  match step1 t with Some t' => t' | None => t end.

Definition lambda_calculus : shape := {| thing := term; next := lam_next |}.

Definition ident : term := Lam (Var 0).
Definition const : term := Lam (Lam (Var 1)).

(** The constant function, handed the identity, becomes a function that
    hands back the identity: one beta step. *)
Theorem lambda_takes_a_step :
  next lambda_calculus (App const ident) = Lam ident.
Proof. reflexivity. Qed.

Theorem lambda_at_rest_stays : next lambda_calculus (Lam ident) = Lam ident.
Proof. reflexivity. Qed.

Print Assumptions any_whole_state_and_rule_has_page_ones_shape.
Print Assumptions registers_add_two_and_three.
Print Assumptions lambda_takes_a_step.
Print Assumptions lambda_at_rest_stays.
