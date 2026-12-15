(* SCOPE NOTE: standalone proof scope. The five event policies are external
   terms of the chapter 18 comparison. No machine axiom determines which
   contract an operator uses or requires a fee on a particular vote. *)
(* Chapter 18. The event terms describe only the obligations in the
   copied rules. In particular, a renewed allowance is not a lifetime cap. *)
From Coq Require Import List Bool.
Import ListNotations.

Inductive event := Vote | Store | Quote | Include | CheckCode.
Inductive term := Debit | ForfeitConflict | ForfeitInactivity
                | RenewPerBlock | Lifetime | CheckEvidence.

Definition terms (e : event) : list term :=
  match e with
  | Vote => [ForfeitConflict; ForfeitInactivity]
  | Store => [Debit; RenewPerBlock]
  | Quote | Include | CheckCode => [CheckEvidence]
  end.

Inductive price := Fee | Bond | Budget.
Definition charges (p : price) (t : term) : bool :=
  match p,t with
  | Fee, Debit | Bond, ForfeitConflict | Bond, ForfeitInactivity
  | Budget, Lifetime => true
  | _,_ => false
  end.
Definition priced e p := existsb (charges p) (terms e).

Theorem table_exact : forall e p, priced e p = true <->
  (e = Vote /\ p = Bond) \/ (e = Store /\ p = Fee).
Proof. destruct e, p; cbn; intuition discriminate. Qed.

Definition events := [Vote; Store; Quote; Include; CheckCode].
Definition columns := [Fee; Bond; Budget].
Theorem fifteen :
  length (list_prod events columns) = 15 /\
  filter (fun ep => priced (fst ep) (snd ep)) (list_prod events columns)
    = [(Vote,Bond);(Store,Fee)] /\
  filter (fun e => priced e Fee) events = [Store].
Proof. repeat split; reflexivity. Qed.

(* A different policy on the same observation changes the answer. *)
Theorem scope_matters : forall e, priced e Budget = false /\
  existsb (charges Budget) (Lifetime :: terms e) = true.
Proof. destruct e; split; reflexivity. Qed.
