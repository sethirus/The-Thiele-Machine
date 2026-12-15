(* Chapter 16 through 18. Standalone proof scope, standard library only.
   Keep the hypotheses visible. There is no oracle for program behaviour. *)
From Coq Require Import List Arith Bool.
Import ListNotations.

(* An arbitrary number of successful rounds, even starting with a stale bit.
   Each pair records permission after the passing check and failing write. *)
Definition check (value : nat) (stale : bool) := Nat.even value || stale.
Definition write (value : nat) (valid : bool) := Nat.even value && valid.
Definition check4 := check 4.
Definition write5 := write 5.
Fixpoint rounds (n : nat) (b : bool) : list (bool * bool) :=
 match n with
 | 0 => []
 | S k => let a := check4 b in let z := write5 a in (a,z)::rounds k z
 end.
Theorem reset_rounds n b : rounds n b = repeat (true,false) n.
Proof. revert b; induction n; intros; simpl; [reflexivity|now rewrite IHn]. Qed.

Theorem both_merge : check4 false = check4 true /\ write5 false = write5 true /\
                     write5 (check4 false) <> check4 false.
Proof. repeat split; discriminate. Qed.

Definition even_guard (_ : bool) (v : bool * bool) := negb (snd v).
Definition blind (g : bool -> bool * bool -> bool) :=
 exists f : bool -> bool, forall b v, g b v = f b.
Theorem one_bit :
 ~ blind even_guard /\ ~ blind (fun b v => negb (even_guard b v)) /\
 (forall b, even_guard b (false,false) = even_guard b (true,false)) /\
 (forall b, negb (even_guard b (false,true)) = true).
Proof.
 repeat split; try reflexivity; intros [f H];
 pose proof (H false (false,false)) as A;
 pose proof (H false (false,true)) as B;
 cbv [even_guard snd negb] in A,B; congruence.
Qed.

Section Shortcut.
 Variables X M Y : Type.
 Variables slow quick : X -> Y.
 Variable opens : M -> X -> bool.
 Definition ask (m:M) (x:X) := if opens m x then quick x else slow x.
 Theorem answers :
   (forall m x, opens m x = true -> quick x = slow x) <->
   (forall m x, ask m x = slow x).
 Proof.
  unfold ask; split; intros H m x.
  - destruct (opens m x) eqn:E; [exact (H m x E)|reflexivity].
  - intros E; specialize (H m x); now rewrite E in H.
 Qed.
 Theorem saved_steps (m:M) (x:X) : opens m x = true ->
   1000 - (if opens m x then 1 else 1000) = 999.
 Proof. intros E; now rewrite E. Qed.
End Shortcut.

Section Judge.
 Variables P : Type.
 Variables same : P -> P -> Prop.
 Variables runnable : (P -> P) -> Prop.
 Variable A : P -> Prop.
 Variables pass fail : P.
 Definition flip (d:P -> bool) p := if d p then fail else pass.
 Definition correct (d:P -> bool) p := (d p = true <-> A p).

 (* Even one agreement at one program suffices. We do not require
    syntactic identity, a price, a reading or an equivalence decision. *)
 Theorem mismatch :
  A pass -> ~ A fail ->
  (forall p q, same p q -> (A p <-> A q)) ->
  forall d p, same p (flip d p) -> ~ correct d p.
 Proof.
  intros Y N H d p F C. specialize (H _ _ F).
  unfold correct in C; unfold flip in H.
  destruct (d p); [apply N; now apply H, C|].
  assert (false=true) by (apply C, H; exact Y). discriminate.
 Qed.
 Theorem no_judge :
  (forall f, runnable f -> exists p, same p (f p)) ->
  A pass -> ~ A fail ->
  (forall p q, same p q -> (A p <-> A q)) ->
  ~ exists d, runnable (flip d) /\ forall p, correct d p.
 Proof.
  intros K Y N H [d [R C]]. destruct (K _ R) as [p F].
  exact (mismatch Y N H d p F (C p)).
 Qed.

 (* The single classical case split is explicit. No uniform selection. *)
 Theorem one_card p : A p \/ ~ A p ->
    correct (fun _ => true) p \/ correct (fun _ => false) p.
 Proof. unfold correct. intros [Y|N]; [left|right]; split; intuition discriminate. Qed.
 Theorem choose_person (pick : P -> bool) :
   (forall p, correct (fun _ => pick p) p) -> forall p, correct pick p.
 Proof. exact (fun H => H). Qed.
End Judge.

(* A nontrivial test where every runnable transformation has an agreeing
   card. A correct external verdict exists, and its flip is excluded. *)
Definition constant_card (f:bool -> bool) := forall b, f b = f true.
Theorem two_cards :
 (forall f, constant_card f -> exists b, b = f b) /\
 (forall b, correct bool (fun x => x = true) (fun x => x) b) /\
 ~ constant_card (flip bool true false (fun x => x)).
Proof.
 split; [intros f H; exists (f true); symmetry; apply H|].
 split; [intros b; split; trivial|]. intros H; specialize (H false); discriminate.
Qed.

Theorem hat :
 (forall read : unit -> bool, ~ forall b : bool, read tt = b) /\
 (exists read : bool -> bool, forall b, read b = b).
Proof.
 split.
 - intros read H. pose proof (H true); pose proof (H false); congruence.
 - exists (fun b => b); reflexivity.
Qed.

Require Import UniversalCertificationCost.
(* Repeating the same request can establish permission afresh each round. *)
Definition permission : CertificationSystem.
Proof.
  refine (mk_cert_system bool bool (fun b i => if i then check4 b else write5 b)
    (fun i => if i then 1 else 0) (fun b => b) _).
  intros b []; simpl; auto; discriminate.
Defined.
Theorem repeated_cost n b :
  let w := concat (repeat [true;false] n) in
  cs_total_cost permission w = n /\
  cs_run permission w b = match n with 0 => b | S _ => false end.
Proof.
  revert b. induction n; intros b; simpl; [auto|].
  destruct (IHn false) as [bill finish]. simpl in *. rewrite bill. split; [reflexivity|]. change (cs_run permission (concat (repeat [true;false] n)) false = false). rewrite finish.
  destruct n; auto.
Qed.
