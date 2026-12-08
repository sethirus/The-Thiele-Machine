(* SCOPE NOTE: standalone proof scope. The shifted inverse and trace identities are matrix algebra over the given field. *)
(** In a diagonalizing congruence, compute the inverse of the shifted
    density matrix itself and its trace. B and C need only be invertible.
    In the Hermitian application C is the adjoint of B. The diagonal
    weights then equal squared row norms of the inverse of B. *)
From mathcomp Require Import all_ssreflect all_algebra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.

Module ResolventMatrix.
Section Pencil.
Variable K : fieldType.
Variable n : nat.
Implicit Types (A B C X : 'M[K]_n).
Implicit Types (s : K) (y : 'I_n -> K).

Definition diagonal y := diag_mx (\row_i y i).
Definition pencil A X s := A + s *: X.

Lemma inverse_of_right A B : A *m B = 1%:M -> invmx A = B.
Proof.
move=> eqAB; have [uA _] := mulmx1_unit eqAB.
by rewrite -[in RHS](mul1mx B) -(mulVmx uA) -mulmxA eqAB mulmx1.
Qed.

Lemma diagonal_product y (v : 'I_n -> K) :
  diagonal y *m diagonal v = diagonal (fun i => y i * v i).
Proof. rewrite /diagonal mulmx_diag; congr (diag_mx _); by apply/rowP=> i; rewrite !mxE. Qed.

Lemma diagonal_one : diagonal (fun _ => (1:K)) = 1%:M :> 'M_n.
Proof. by apply/matrixP=> i j; rewrite /diagonal !mxE. Qed.

Lemma pencil_factor B C y s :
  pencil (B *m C) (B *m diagonal y *m C) s =
    B *m diagonal (fun i => 1+s*y i) *m C.
Proof.
have d : diagonal (fun i => 1+s*y i) = 1%:M + s *: diagonal y.
  rewrite -diagonal_one /diagonal; apply/matrixP=> i j.
  by rewrite !mxE; case: (i == j); rewrite /= ?mulr0n ?mulr1n ?mulr0 ?addr0.
by rewrite d mulmxDr mulmxDl mulmx1 -scalemxAr -scalemxAl.
Qed.

Theorem inverse_pencil B C y s :
  B \in unitmx -> C \in unitmx -> (forall i, 1+s*y i != 0) ->
  invmx (pencil (B *m C) (B *m diagonal y *m C) s) =
  invmx C *m diagonal (fun i => (1+s*y i)^-1) *m invmx B.
Proof.
move=> ub uc nonzero; apply: inverse_of_right; rewrite pencil_factor.
rewrite !mulmxA (mulmxK uc) -(mulmxA B) diagonal_product.
have -> : diagonal (fun i => (1 + s * y i) * (1 + s * y i)^-1) = 1%:M.
  rewrite -diagonal_one /diagonal; congr (diag_mx _); by apply/rowP=> i; rewrite !mxE mulfV.
by rewrite mulmx1 mulmxV.
Qed.

Theorem trace_pencil B C y s :
  B \in unitmx -> C \in unitmx -> (forall i, 1+s*y i != 0) ->
  \tr (invmx (pencil (B *m C) (B *m diagonal y *m C) s)) =
  \sum_i (invmx B *m invmx C) i i / (1+s*y i).
Proof.
move=> ub uc nz; rewrite (inverse_pencil ub uc nz) mxtrace_mulC mulmxA mul_mx_diag.
by apply: eq_bigr=> i _; rewrite !mxE.
Qed.
End Pencil.
Import Num.Theory Order.Theory.
Section Weights.
Variable K : numClosedFieldType.
Variable n : nat.
Implicit Types (A B X : 'M[K]_n) (s : K) (i : 'I_n).

Definition adjoint B := map_mx Num.conj_op B^T.
Lemma adjoint_mul A B : adjoint (A *m B) = adjoint B *m adjoint A.
Proof. by rewrite /adjoint trmx_mul map_mxM. Qed.
Lemma adjoint_inv B : adjoint (invmx B) = invmx (adjoint B).
Proof. by rewrite /adjoint trmx_inv map_invmx. Qed.
Lemma adjoint_unit B : (adjoint B \in unitmx) = (B \in unitmx).
Proof. by rewrite /adjoint map_unitmx unitmx_tr. Qed.
Lemma weights_nonnegative B i : 0 <= (B *m adjoint B) i i.
Proof. rewrite mxE; apply: sumr_ge0=> j _; by rewrite /adjoint !mxE mul_conjC_ge0. Qed.
Lemma row_nonzero B i : B \in unitmx -> exists j, B i j != 0.
Proof.
move=> ub; case ex: [exists j, B i j != 0].
  by apply/existsP; rewrite ex.
have none : ~~ [exists j, B i j != 0] by rewrite ex.
have row0B : row i B = 0.
  apply/rowP=> j; rewrite !mxE; apply/eqP.
  by move: none; rewrite negb_exists=> /forallP /(_ j); rewrite negbK.
have h := congr1 (fun M : 'M[K]_n => row i M) (mulmxV ub).
rewrite row_mul row0B mul0mx row1 in h.
move: (congr1 (fun v : 'rV[K]_n => v 0 i) h).
by rewrite !mxE !eqxx /= => /esym /eqP; rewrite oner_eq0.
Qed.
Lemma weights_positive B i : B \in unitmx -> 0 < (B *m adjoint B) i i.
Proof.
move=> ub; have [j neq] := row_nonzero i ub.
rewrite mxE (bigD1 j) //=.
apply: ltr_wpDr; last by rewrite /adjoint !mxE mul_conjC_gt0.
apply: sumr_ge0=> k _; by rewrite /adjoint !mxE mul_conjC_ge0.
Qed.

Definition semidefinite M := forall B i, 0 <= (B *m M *m adjoint B) i i.
Definition definite M := forall B, B \in unitmx -> forall i, 0 < (B *m M *m adjoint B) i i.

Lemma shifted_definite A r : semidefinite A -> 0<r -> definite (A+r%:M).
Proof.
move=> pos rpos B ub i; rewrite mulmxDr mulmxDl mul_mx_scalar -scalemxAl.
rewrite mxE; apply: ltr_wpDl; first exact: (pos B i).
rewrite mxE.
exact: mulr_gt0 rpos (weights_positive i ub).
Qed.

Lemma mode_test B (d : 'I_n -> K) :
  B \in unitmx -> definite (B *m diagonal d *m adjoint B) -> forall i, 0<d i.
Proof.
move=> ub pos i; have uinv : invmx B \in unitmx by rewrite unitmx_inv.
have h := pos (invmx B) uinv i.
rewrite !mulmxA mulVmx // mul1mx adjoint_inv mulmxK ?adjoint_unit // in h.
by move: h; rewrite /diagonal !mxE eqxx mulr1n.
Qed.
End Weights.

Section Congruence.
Variable K : numClosedFieldType.
Variable n : nat.
Implicit Types (A B X : 'M[K]_n) (d : 'I_n -> K).
Lemma adjointK A : adjoint (adjoint A) = A.
Proof. by apply/matrixP=> i j; rewrite /adjoint !mxE conjCK. Qed.

Hypothesis diagonalization : forall A, adjoint A = A ->
 exists (U : 'M[K]_n) d, U \in unitmx /\ U *m adjoint U = 1%:M /\
   A = U *m diagonal d *m adjoint U.

Lemma diagonal_herm d : (forall i, d i \is Num.real) -> adjoint (diagonal d) = diagonal d.
Proof.
move=> reald; rewrite /adjoint /diagonal tr_diag_mx map_diag_mx.
congr (diag_mx _); apply/rowP=> i; rewrite !mxE.
exact: (CrealP (reald i)).
Qed.

Lemma diag_unit d : (forall i, d i != 0) -> diagonal d \in unitmx.
Proof.
move=> nz.
have id : diagonal d *m diagonal (fun i => (d i)^-1) = 1%:M.
  rewrite diagonal_product -diagonal_one /diagonal; congr (diag_mx _).
  by apply/rowP=> i; rewrite !mxE mulfV.
exact: (mulmx1_unit id).1.
Qed.

Lemma positive_factor A : adjoint A = A -> definite A ->
  exists B, B \in unitmx /\ A=B *m adjoint B.
Proof.
move=> herm pos; have [U [d [uU [uadj orig]]]] := diagonalization herm.
have alld : forall i, 0 < d i by apply: mode_test uU _; rewrite -orig.
pose D := diagonal (fun i => sqrtC (d i)).
have hD : adjoint D = D.
  apply: diagonal_herm=> i; apply: ger0_real; rewrite sqrtC_ge0; exact: ltW (alld i).
have uD : D \in unitmx.
  apply: diag_unit=> i; by rewrite sqrtC_eq0 gt_eqF.
have square : D *m D = diagonal d.
  rewrite /D diagonal_product /diagonal; congr (diag_mx _); apply/rowP=> i.
  by rewrite !mxE -expr2 sqrtCK.
exists (U *m D); split; first by rewrite unitmx_mul uU uD.
by rewrite adjoint_mul hD !mulmxA -(mulmxA U D D) square.
Qed.

Theorem common_factors A X : adjoint A=A -> adjoint X=X -> definite A ->
 exists B d, B \in unitmx /\ A = B *m adjoint B /\ X = B *m diagonal d *m adjoint B.
Proof.
move=> hermA hermX pos; have [L [uL defA]] := positive_factor hermA pos.
pose J := invmx L; pose Y := J *m X *m adjoint J.
have hY : adjoint Y=Y by rewrite /Y !adjoint_mul adjointK hermX mulmxA.
have [U [d [uU [isU decY]]]] := diagonalization hY.
exists (L *m U), d; split; first by rewrite unitmx_mul uL uU.
split; first by rewrite adjoint_mul !mulmxA -(mulmxA L U) isU mulmx1.
have Xeq : L *m Y *m adjoint L = X.
  rewrite /Y /J !mulmxA mulmxV // mul1mx adjoint_inv -mulmxA mulVmx ?adjoint_unit //.
  by rewrite mulmx1.
by rewrite -Xeq decY adjoint_mul !mulmxA.
Qed.
End Congruence.

End ResolventMatrix.
Print Assumptions ResolventMatrix.trace_pencil.
Print Assumptions ResolventMatrix.common_factors.
