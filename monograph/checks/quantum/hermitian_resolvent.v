(* SCOPE NOTE: standalone proof scope. The finite-dimensional Hermitian instance uses the spectral theorem to discharge the hypotheses of the matrix calculation. *)
From mathcomp Require Import all_ssreflect all_algebra.
From mathcomp.analysis Require Import forms.
Require Import spectral ch21_matrix_resolvent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory Order.Theory.
Local Open Scope ring_scope.
Import ResolventMatrix.

Section Congruence.
Variable K : numClosedFieldType.
Variable n : nat.
Implicit Types (A B X : 'M[K]_n) (d : 'I_n -> K).
Lemma eigenbasis A : adjoint A = A ->
 exists (U : 'M[K]_n) d, U \in unitmx /\ U *m adjoint U = 1%:M /\
   A = U *m diagonal d *m adjoint U.
Proof.
move=> herm.
have H : A \is hermitian by apply/sesquiP; rewrite expr0 scale1r; exact: esym herm.
have /orthomx_spectralP e := hermitian_normalmx H.
pose P := spectralmx A.
have unitP : P \in unitmx := spectral_unit A.
have hu : invmx P = adjoint P := invmx_unitary (spectral_unitarymx A).
have back : adjoint (invmx P) = P by rewrite hu adjointK.
exists (invmx P), (fun i=>spectral_diag A 0 i); split; first by rewrite unitmx_inv.
split; first by rewrite back mulVmx.
rewrite back; apply: (etrans e); congr (_ *m _ *m _).
congr (diag_mx _); by apply/rowP=> i; rewrite mxE.
Qed.


Theorem hermitian_congruence A X : adjoint A=A -> adjoint X=X -> definite A ->
 exists B d, B \in unitmx /\ A = B *m adjoint B /\ X = B *m diagonal d *m adjoint B.
Proof. exact: (@common_factors _ _ (fun M h => @eigenbasis M h) A X). Qed.
End Congruence.
Print Assumptions hermitian_congruence.

Section Physical.
Variable K : numClosedFieldType.
Variable n : nat.
Implicit Types (A B X U : 'M[K]_n) (s r : K) (i : 'I_n).

Lemma adjoint_add A B : adjoint (A+B)=adjoint A+adjoint B.
Proof. by rewrite /adjoint linearD /= map_mxD. Qed.
Lemma adjoint_sub A B : adjoint (A-B)=adjoint A-adjoint B.
Proof. by rewrite /adjoint linearB /= map_mxB. Qed.
Lemma adjoint_scale s A : adjoint (s *: A) = (s^*) *: adjoint A.
Proof. by rewrite /adjoint linearZ /= map_mxZ. Qed.
Lemma adjoint_scalar r : r \is Num.real -> adjoint (r%:M : 'M[K]_n) = r%:M.
Proof. by move=> realr; rewrite /adjoint tr_scalar_mx map_scalar_mx (CrealP realr). Qed.

Lemma semidefinite_add A B : semidefinite A -> semidefinite B -> semidefinite (A+B).
Proof. move=> posA posB U i; rewrite mulmxDr mulmxDl mxE; exact: addr_ge0 (posA U i) (posB U i). Qed.
Lemma semidefinite_scale s A : 0<=s -> semidefinite A -> semidefinite (s *: A).
Proof. move=> hs pos U i; rewrite -scalemxAr -scalemxAl mxE; exact: mulr_ge0 hs (pos U i). Qed.
Lemma semidefinite_conjugate U A : semidefinite A -> semidefinite (U *m A *m adjoint U).
Proof. move=> pos B i; have h:=pos (B *m U) i; by rewrite adjoint_mul !mulmxA in h *. Qed.

Theorem shifted_modes A X r :
  adjoint A=A -> adjoint X=X -> semidefinite A ->
  semidefinite (A+X) -> semidefinite (A-X) -> 0<r ->
  exists B (y:'I_n -> K), B \in unitmx /\
  (forall i, 0 < (invmx B *m adjoint (invmx B)) i i) /\
  (forall i, -1 < y i < 1) /\
  (forall s, (forall i, 1+s*y i != 0) ->
     \tr (invmx (A + r%:M + s *: X)) =
     \sum_i (invmx B *m adjoint (invmx B)) i i / (1+s*y i)).
Proof.
move=> ha hx pos plus minus hr.
have realr:=ger0_real (ltW hr).
have herm : adjoint (A + r%:M)=A+r%:M by rewrite adjoint_add adjoint_scalar // ha.
have [B [y [ub [base axis]]]] := hermitian_congruence herm hx (shifted_definite pos hr).
exists B,y; split=> //; split; first by move=> i; apply: weights_positive; rewrite unitmx_inv.
have cap (s:K) : definite (A+r%:M+s*:X) -> forall i, 0<1+s*y i.
  rewrite base axis -/(pencil (B *m adjoint B) (B *m diagonal y *m adjoint B) s) pencil_factor; exact: mode_test ub.
split.
  move=> i.
  have hp : definite (A+r%:M+1*:X) by rewrite scale1r addrAC; exact: shifted_definite plus hr.
  have hm : definite (A+r%:M+(-1)*:X).
    rewrite scaleN1r addrAC; exact: shifted_definite minus hr.
  apply/andP; split.
    by rewrite -(ltrD2l 1) addrN; move: (cap _ hp i); rewrite mul1r.
  by move: (cap _ hm i); rewrite mulN1r subr_gt0.
move=> s nz; rewrite base axis; rewrite -/(pencil (B *m adjoint B) (B *m diagonal y *m adjoint B) s).
by rewrite (trace_pencil ub _ nz) ?adjoint_unit // adjoint_inv.
Qed.
End Physical.
Print Assumptions shifted_modes.

Section Phase.
Variable K : numClosedFieldType.
Variable n : nat.
Implicit Types (A B U : 'M[K]_n) (s r : K).
Definition flip U A := U *m A *m adjoint U.
Definition mean U A := (2:K)^-1 *: (A + flip U A).
Definition contrast U A := A-mean U A.
Lemma mode_denominator (s y:K) : -1 <= s <= 1 -> -1 < y < 1 -> 1+s*y != 0.
Proof.
move=> ss yy; have /andP [_ s1]:=ss; have /andP [_ y1]:=yy.
have sr:=ler1_real s1; have yr:=ler1_real (ltW y1).
have sy : `|s*y| < 1.
  have hs : `|s| <= 1 by rewrite real_ler_norml.
  have hy : `|y| < 1 by rewrite real_ltr_norml.
  rewrite normrM; apply: le_lt_trans hy.
  by rewrite -{2}[`|y|]mul1r; apply: ler_wpM2r; rewrite ?normr_ge0.
apply: lt0r_neq0.
have /andP [low _] : -1 < s*y < 1 by rewrite -real_ltr_norml ?realM.
by rewrite -(ltrD2l 1) addrN in low.
Qed.

Lemma mean_twice U A : mean U A+mean U A=A+flip U A.
Proof. by rewrite -mulr2n -scaler_nat /mean scalerKV // pnatr_eq0. Qed.
Lemma mean_plus U A : mean U A+contrast U A=A.
Proof. by rewrite /contrast addrC subrK. Qed.
Lemma mean_minus U A : mean U A-contrast U A=flip U A.
Proof. by rewrite /contrast opprB addrA mean_twice addrC addKr. Qed.

Theorem density_matrix_modes U A r : adjoint A=A -> semidefinite A -> 0<r ->
 exists w y : 'I_n -> K,
 (forall i, 0 < w i) /\ (forall i, -1 < y i < 1) /\
 forall s, -1<=s<=1 ->
 \tr (invmx (mean U A+r%:M+s*:contrast U A))=\sum_i w i/(1+s*y i).
Proof.
move=> ha psd hr.
have flipH : adjoint (flip U A)=flip U A by rewrite /flip !adjoint_mul adjointK ha mulmxA.
have halfpos : 0 <= (2:K)^-1 by rewrite invr_ge0 ler0n.
have keepH : adjoint (mean U A)=mean U A.
  by rewrite /mean adjoint_scale adjoint_add (CrealP (ger0_real halfpos)) ha flipH.
have axisH : adjoint (contrast U A)=contrast U A by rewrite /contrast adjoint_sub ha keepH.
have flipP := semidefinite_conjugate U psd.
have keepP : semidefinite (mean U A) := semidefinite_scale halfpos (semidefinite_add psd flipP).
have plus : semidefinite (mean U A+contrast U A) by rewrite mean_plus.
have minus : semidefinite (mean U A-contrast U A) by rewrite mean_minus.
have [B [y [ub [wt [bounds trace]]]]] := shifted_modes keepH axisH keepP plus minus hr.
exists (fun i => (invmx B *m adjoint (invmx B)) i i), y; split=>//; split=>//.
by move=> s hs; apply: trace=> i; apply: mode_denominator hs (bounds i).
Qed.
End Phase.
Print Assumptions density_matrix_modes.

Section Even.
Variable K:numClosedFieldType.
Variable n:nat.
Implicit Types (A B U:'M[K]_n) (s r:K).

Lemma similarity_trace U A : U \in unitmx ->
   \tr (U *m A *m invmx U) = \tr A.
Proof. by move=> unit; rewrite mxtrace_mulC mulmxA mulVmx // mul1mx. Qed.

Lemma similarity_inverse U A : U \in unitmx ->
 invmx (U *m A *m invmx U) = U *m invmx A *m invmx U.
Proof.
move=> u; case au : (A \in unitmx).
  apply: inverse_of_right.
  by rewrite !mulmxA (mulmxKV u) (mulmxK au) (mulmxV u).
have out : U *m A *m invmx U \notin unitmx by rewrite !unitmx_mul u au.
by rewrite (invmx_out out) (invmx_out (negbT au)).
Qed.

Lemma flip_add U A B : flip U (A+B)=flip U A+flip U B.
Proof. by rewrite /flip mulmxDr mulmxDl. Qed.
Lemma flip_sub U A B : flip U (A-B)=flip U A-flip U B.
Proof. by rewrite /flip mulmxBr mulmxBl. Qed.
Lemma flip_scale U s A : flip U (s*:A) = s*:flip U A.
Proof. by rewrite /flip -scalemxAr -scalemxAl. Qed.
Lemma flip_involution U : adjoint U=U -> U *m U= 1%:M -> involutive (flip U).
Proof. by move=> adj square A; rewrite /flip adj !mulmxA square mul1mx -mulmxA square mulmx1. Qed.

Theorem even_inverse_trace U A r s : adjoint U=U -> U *m U= 1%:M ->
 \tr (invmx (mean U A+r%:M +(-s)*:contrast U A)) =
 \tr (invmx (mean U A+r%:M + s*:contrast U A)).
Proof.
move=> adj square.
have invol := flip_involution adj square.
have uunit:U \in unitmx := (mulmx1_unit square).1.
have uinv : invmx U=U := inverse_of_right square.
have fixmean : flip U (mean U A)=mean U A by rewrite /mean flip_scale flip_add invol addrC.
have negcontrast : flip U (contrast U A)= -contrast U A.
  change (flip U (A-mean U A) = -contrast U A).
  by rewrite flip_sub fixmean -[flip U A](mean_minus U A) addrAC subrr add0r.
have fixscalar : flip U r%:M=r%:M.
  by rewrite /flip adj mul_mx_scalar -scalemxAl square scale_scalar_mx mulr1.
have reflected: flip U (mean U A+r%:M+s*:contrast U A)=mean U A+r%:M+(-s)*:contrast U A.
  by rewrite !flip_add flip_scale fixmean fixscalar negcontrast scalerN scaleNr.
have adjInv : adjoint U = invmx U by rewrite adj uinv.
by rewrite -reflected /flip adjInv (similarity_inverse _ uunit) similarity_trace.
Qed.
End Even.
Print Assumptions even_inverse_trace.

Section InputSpectrum.
Variable K:numClosedFieldType.
Variable n:nat.
Implicit Types (A B U:'M[K]_n) (s r:K).
Definition basis A := invmx (spectralmx A).
Definition level A (i:'I_n) := spectral_diag A 0 i.
Lemma basis_inv A : invmx (basis A) = adjoint (basis A).
Proof.
rewrite /basis invmxK (invmx_unitary (spectral_unitarymx A)).
by rewrite -/(adjoint (adjoint (spectralmx A))) adjointK.
Qed.
Lemma basis_unit A : basis A \in unitmx.
Proof. by rewrite /basis unitmx_inv spectral_unit. Qed.
Lemma decomposition A : adjoint A=A -> A = basis A *m diagonal (level A) *m invmx (basis A).
Proof.
move=> h; have hherm : A \is hermitian by apply/sesquiP; rewrite expr0 scale1r; exact: esym h.
have /orthomx_spectralP he := hermitian_normalmx hherm.
rewrite /basis invmxK; apply: (etrans he); congr (_ *m _ *m _).
congr (diag_mx _); by apply/rowP=> i; rewrite mxE.
Qed.
Lemma level_nonneg A : adjoint A=A -> semidefinite A -> forall i, 0<=level A i.
Proof.
move=> h ps i.
have test U (d:'I_n->K) : U \in unitmx -> semidefinite (U *m diagonal d *m invmx U) ->
  invmx U=adjoint U -> 0<=d i.
  move=> unit positive inv; have t:=positive (invmx U) i.
  rewrite !mulmxA mulVmx // mul1mx adjoint_inv -inv invmxK mulmxKV // in t.
  by move: t; rewrite /diagonal !mxE eqxx mulr1n.
apply: (test _ _ (basis_unit A)); last exact: basis_inv.
by rewrite -(decomposition h).
Qed.
Lemma level_trace A : adjoint A=A -> \tr A=\sum_i level A i.
Proof.
move=> h; rewrite {1}(decomposition h) similarity_trace ?basis_unit //.
by apply: eq_bigr=> i _; rewrite /diagonal !mxE eqxx mulr1n.
Qed.
Lemma scalar_diagonal (v : 'I_n -> K) r : diagonal v + r%:M = diagonal (fun i => v i+r).
Proof.
apply/matrixP=> i j; rewrite /diagonal !mxE; case: (i==j); by rewrite /= ?mulr1n ?mulr0n ?addr0.
Qed.
Lemma diagonal_inverse (d:'I_n->K) : (forall i, d i != 0) ->
 invmx (diagonal d)=diagonal (fun i=>(d i)^-1).
Proof.
move=> nz; apply: inverse_of_right; rewrite diagonal_product -diagonal_one /diagonal.
congr (diag_mx _); by apply/rowP=> i; rewrite !mxE mulfV.
Qed.
Lemma shifted_level_trace A r : adjoint A=A -> semidefinite A -> 0<r ->
 \tr (invmx (A+r%:M))=\sum_i (level A i+r)^-1.
Proof.
move=> h pos hr. have u:=basis_unit A.
have shift : A+r%:M=basis A *m diagonal (fun i=>level A i+r) *m invmx (basis A).
  rewrite -scalar_diagonal mulmxDr mulmxDl -decomposition // mul_mx_scalar -scalemxAl mulmxV // scale_scalar_mx mulr1.
  by [].
rewrite shift similarity_inverse // similarity_trace // diagonal_inverse.
  by apply: eq_bigr=> i _; rewrite /diagonal !mxE eqxx mulr1n.
by move=> i; apply: lt0r_neq0; apply: ltr_wpDl hr; exact: level_nonneg h pos i.
Qed.

Definition output U A s := mean U A + s *: contrast U A.
Lemma output_herm U A s : adjoint A=A -> s \is Num.real -> adjoint (output U A s)=output U A s.
Proof.
move=> h sr.
have hf : adjoint (flip U A)=flip U A by rewrite /flip !adjoint_mul adjointK h mulmxA.
have half : 0<=(2:K)^-1 by rewrite invr_ge0 ler0n.
have hm : adjoint (mean U A)=mean U A.
  by rewrite /mean adjoint_scale adjoint_add (CrealP (ger0_real half)) h hf.
by rewrite /output adjoint_add adjoint_scale (CrealP sr) /contrast adjoint_sub h hm.
Qed.
Lemma mean_sub U A : contrast U A = (2:K)^-1 *: (A-flip U A).
Proof.
have ne2 : (2:K)!=0 by rewrite pnatr_eq0.
apply: (can_inj (scalerK (V:=[lmodType K of 'M[K]_n]) ne2)).
rewrite scalerKV ?pnatr_eq0 // scaler_nat mulr2n /contrast addrACA -opprD mean_twice.
by rewrite opprD addrA addrK.
Qed.
Lemma output_sum U A s : output U A s =
 ((1+s)/2) *: A + ((1-s)/2) *: flip U A.
Proof.
rewrite /output mean_sub /mean !scalerA !scalerBr !scalerDr.
rewrite mulrDl mulrBl !scalerBl !scalerDl !mul1r; by rewrite addrACA.
Qed.
Lemma output_psd U A s : semidefinite A -> -1<=s<=1 -> semidefinite (output U A s).
Proof.
move=> p /andP [sl sh]; rewrite output_sum; apply: semidefinite_add; apply: semidefinite_scale.
- apply: mulr_ge0; last by rewrite invr_ge0 ler0n.
  by rewrite -(lerD2l 1) addrN in sl.
- exact p.
- by apply: mulr_ge0; rewrite ?subr_ge0 ?invr_ge0 ?ler0n.
- exact: semidefinite_conjugate p.
Qed.
End InputSpectrum.

Section Site.
Variable K:numClosedFieldType.
Variable n:nat.
Variable bit : 'I_n -> bool.
Definition sign_entry i : K := if bit i then -1 else 1.
Definition phase_gate := diagonal sign_entry.
Lemma phase_adjoint : adjoint phase_gate = phase_gate.
Proof.
apply/matrixP=> i j; rewrite /phase_gate /adjoint /diagonal !mxE eq_sym.
case: eqP=> [->|ne]; rewrite /= ?mulr0n ?mulr1n ?rmorph0 //.
by rewrite /sign_entry; case: (bit j); rewrite ?rmorphN rmorph1.
Qed.
Lemma phase_square : phase_gate *m phase_gate = 1%:M.
Proof.
rewrite /phase_gate diagonal_product -diagonal_one.
rewrite /diagonal; congr (diag_mx _); apply/rowP=> i; rewrite !mxE.
by rewrite /sign_entry; case: (bit i); rewrite ?mulN1r ?opprK ?mul1r.
Qed.
Lemma phase_conjugates (A:'M[K]_n) i j :
 flip phase_gate A i j = if bit i == bit j then A i j else -(A i j).
Proof.
rewrite /flip phase_adjoint /phase_gate /diagonal mul_diag_mx mul_mx_diag !mxE /sign_entry.
by case: (bit i); case: (bit j); rewrite /= ?mul1r ?mulr1 ?mulN1r ?mulrN1 ?opprK.
Qed.
Lemma site_entries (A:'M[K]_n) (s:K) i j : output phase_gate A s i j =
 if bit i == bit j then A i j else s * A i j.
Proof.
have entries (a b:K) (X Y:'M[K]_n) : (a*:X+b*:Y) i j=a*X i j+b*Y i j by rewrite !mxE.
rewrite output_sum entries phase_conjugates.
have ne2 : (2:K)!=0 by rewrite pnatr_eq0.
case: (bit i == bit j).
- rewrite -mulrDl -mulrDl addrACA subrr addr0.
  have two : (1:K)+1 = 2 by rewrite -mulr2n.
  by rewrite two divff // mul1r.
- rewrite mulrN -mulrBl -mulrBl opprB (addrC s (-1)) addrACA subrr add0r.
  by rewrite -(mulr2n s) -(mulr_natr s 2) mulfK.
Qed.
End Site.
Print Assumptions site_entries.
