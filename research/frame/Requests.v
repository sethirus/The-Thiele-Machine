(* Independently pin the exact, unrounded numerators printed in Chapter 16.
   Recover the shortcut counts by counting 999 saved steps per quick ask. *)
From Coq Require Import NArith Lia.
Require Import ch16_twenty_thousand_programs.
Open Scope N_scope.

Definition quick_total (a s:N) := (1000*a - s)/999.
Theorem recover a q : q <= a -> quick_total a (1000*a - 999*q) = q.
Proof.
 intros H. unfold quick_total.
 replace (1000*a-(1000*a-999*q)) with (q*999) by lia.
 now apply N.div_mul.
Qed.

Definition charges (t:tally) :=
 (t_plain t,t_steps1 t,t_steps2 t,t_steps3 t,t_steps4 t).
Theorem before_division :
 charges the_run = (519851000, 519851000-999*179490, 519851000-999*69339,
                      519851000-999*118314, 519851000-999*160061).
Proof. vm_compute; reflexivity. Qed.
Print Assumptions recover.
Print Assumptions before_division.

Require Import UniversalCertificationCost.
(* False denotes the long check. A quick answer costs one step. *)
From Coq Require Import List.
Definition desk : CertificationSystem.
Proof.
  refine (mk_cert_system bool bool (fun _ _ => true)
    (fun quick => if quick then 1%nat else 1000%nat) (fun b => b) _).
  intros s []; simpl; lia.
Defined.
Theorem recover_trace (w : list bool) :
  quick_total (N.of_nat (length w)) (N.of_nat (cs_total_cost desk w)) =
    N.of_nat (length (filter (fun x => x) w)).
Proof.
  assert (H : (length (filter (fun x => x) w) <= length w)%nat /\
    (cs_total_cost desk w + 999 * length (filter (fun x => x) w) = 1000 * length w)%nat).
  { induction w as [|[] w IH]; cbn [filter length cs_total_cost cs_cost desk]; lia. }
  replace (N.of_nat (cs_total_cost desk w)) with
    (1000*N.of_nat (length w) - 999*N.of_nat (length (filter (fun x => x) w))) by lia.
  apply recover. lia.
Qed.
