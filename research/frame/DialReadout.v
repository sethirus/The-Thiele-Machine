(* SCOPE NOTE: standalone proof scope. Local measurements of the real
   two-position states in Chapter 19. A test is any function of the
   reduced table. This statement assigns no thermodynamic cost. *)
From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition table := ((R*R)*(R*R))%type.
(* Joint amplitudes have a common factor 1/sqrt 2. *)
Definition reduce (s:table) : table :=
  let '((a,b),(c,d)) := s in
  (((a*a+b*b)/2,(a*c+b*d)/2), ((c*a+d*b)/2,(c*c+d*d)/2)).
Definition start (sign:R) : table := ((1,0),(sign,0)).
Definition copy (s:table) := let '((a,b),(c,d)) := s in ((a,b),(d,c)).
Definition phase (x:R) : table := ((1/2,x/2),(x/2,1/2)).
Definition wash (r:R) (s:table) :=
  let '((a,b),(c,d)) := s in ((a,r*b),(r*c,d)).
Definition plus_test (s:table) :=
  let '((a,b),(c,d)) := s in (a+b+c+d)/2.

Theorem invisible :
  (forall s, copy (copy s) = s) /\
  copy (start 1) <> copy (start (-1)) /\
  (forall (A:Type) (test:table -> A),
    test (reduce (copy (start 1))) = test (reduce (copy (start (-1))))).
Proof.
  split; [intros [[a b] [c d]]; reflexivity|]. split.
  - unfold copy,start. intro H. inversion H. lra.
  - intros A test. f_equal. unfold reduce, copy, start. f_equal; f_equal; lra.
Qed.

Theorem tables r n :
  Nat.iter n (wash r) (reduce (start 1)) = phase (r^n) /\
  Nat.iter n (wash r) (reduce (start (-1))) = phase (-(r^n)).
Proof.
  induction n as [|n [I J]].
  - unfold reduce,start,phase; simpl. split; f_equal; f_equal; lra.
  - change (wash r (Nat.iter n (wash r) (reduce (start 1))) = phase (r*r^n) /\
            wash r (Nat.iter n (wash r) (reduce (start (-1)))) = phase (-(r*r^n))).
    rewrite I,J. unfold wash, phase. split; f_equal; f_equal; field.
Qed.

Theorem readings r n :
  plus_test (Nat.iter n (wash r) (reduce (start 1))) = (1+r^n)/2 /\
  plus_test (Nat.iter n (wash r) (reduce (start (-1)))) = (1-r^n)/2.
Proof.
  destruct (tables r n) as [A B]. rewrite A,B.
  unfold plus_test, phase. split; lra.
Qed.

Theorem finite_gap r n (H:0 < r <= 1) :
  let p := plus_test (Nat.iter n (wash r) (reduce (start 1))) in
  let q := plus_test (Nat.iter n (wash r) (reduce (start (-1)))) in
  0 <= q /\ q < p /\ p <= 1 /\ p - q = r^n.
Proof.
  destruct (readings r n) as [A B]. rewrite A,B.
  assert (0 < r^n <= 1) by
    (split; [apply pow_lt; lra|clear A B; induction n; simpl; [lra|nra]]).
  lra.
Qed.
Theorem complete :
  wash 0 (reduce (start 1)) = reduce (copy (start 1)) /\
  wash 0 (reduce (start (-1))) = reduce (copy (start (-1))) /\
  reduce (copy (start 1)) = phase 0.
Proof. unfold wash,reduce,start,copy,phase. repeat split; f_equal; f_equal; lra. Qed.
Print Assumptions invisible.
Print Assumptions tables.
Print Assumptions readings.
Print Assumptions finite_gap.
Print Assumptions complete.
