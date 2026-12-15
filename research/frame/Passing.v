(** Chapter 19. The test may be any family of passing events.
    No assumption that passing events are closed under intersection. *)
From Kernel Require Import PointerObservable.

Section Tests.
Context {S : Type} (reach : S -> Prop) (pass : (S -> Prop) -> Prop).

Definition pointer (e : S -> Prop) :=
  pass e /\ forall f, pass f -> forall s, reach s -> e s -> f s.

Theorem agreement e f : pointer e -> pointer f ->
  forall s, reach s -> (e s <-> f s).
Proof.
  intros [Pe He] [Pf Hf] s R. split; [apply (He f Pf s R)|apply (Hf e Pe s R)].
Qed.
End Tests.

Theorem instantiated eco reach e :
  pointer reach (copied_and_relied_on eco reach) e <-> pointer_on eco reach e.
Proof. reflexivity. Qed.

Definition one_dot (e : bool -> Prop) :=
  e = (fun b => b = true) \/ e = (fun b => b = false).

Theorem incomparable :
  ~ exists e, pointer (fun _ => True) one_dot e.
Proof.
  intros [e [[->| ->] H]].
  - discriminate (H _ (or_intror eq_refl) true I eq_refl).
  - discriminate (H _ (or_introl eq_refl) false I eq_refl).
Qed.

(** A full product of slips. Every assignment of local readings
    realizable on individual slips can be combined in the ambient space. *)
Section Slips.
Context {J : Type} (W O : J -> Type) (read : forall j, W j -> O j).
Definition world := forall j, W j.
Definition view (s : world) (j : J) := read j (s j).

Theorem local_view (s t : world) j : s j = t j -> view s j = view t j.
Proof. unfold view. now intros ->. Qed.

Theorem assemble (sources : J -> world) :
  exists w, forall j, view w j = view (sources j) j.
Proof. exists (fun j => sources j j). reflexivity. Qed.
End Slips.

Definition tied (s : bool -> bool) := s true = s false.

Theorem two_slips :
  (exists s, s true = true /\ s false = false) /\
  (forall b, tied (fun _ => b)) /\
  ~ exists s, tied s /\ s true = true /\ s false = false.
Proof.
  split; [exists (fun b => b); auto|].
  split; [reflexivity|]. unfold tied. intros [s [H [A B]]]. congruence.
Qed.

From Kernel Require Import UniversalCertificationCost.
(* Two successful pointer tests cannot disagree on an executable trace. *)
Theorem agreement_on_runs (C : CertificationSystem) start test e f :
  let reachable := fun s => exists w, cs_run C w start = s in
  pointer reachable test e -> pointer reachable test f ->
  forall w, e (cs_run C w start) <-> f (cs_run C w start).
Proof.
  intros R E F w. apply (agreement R test e f E F). exists w. reflexivity.
Qed.
