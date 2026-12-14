import Bank

/- One application of the full noise layer, including the used and
   waiting wires. Equal reserve indices mean no relative phase there. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open Majority Vote Finset SealedMemory Bank
namespace Round

variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
variable {l m : ℕ}

def put (odd : Odd l) (d : Wire m) (s : Word l) :=
  iso (code odd d s) (fits odd d s)

def packet (odd : Odd l) (d : Wire m) (s : Word l) (ρ : MState (R × Bit)) :=
  ((CPTPMap.id (dIn := R)).prod (put odd d s)) ρ

omit [Nonempty R] in
theorem cells (odd : Odd l) (d : Wire m) (s : Word l) (ρ : MState (R × Bit))
    (x y : R × Wire (l+m)) :
    (packet odd d s ρ).m x y =
      ∑ a : Bit, ∑ b : Bit,
        code odd d s x.2 a * ρ.m (x.1,a) (y.1,b) * star (code odd d s y.2 b) := by
  change (MatrixMap.id R ℂ ⊗ₖₘ MatrixMap.conj (code odd d s)) ρ.m x y = _
  rw [← MatrixMap.congruence_one_eq_id, MatrixMap.conj_kron]
  simp only [MatrixMap.conj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ), sum_mul]
  exact Finset.sum_comm

def shrink (p : Prob) {n : ℕ} (x y : Wire n) : ℝ :=
  ∏ i, if x i = y i then 1 else 1-2*(p:ℝ)

theorem idle (p : Prob) (x y : Wire (l+m))
    (h : (Bank.splitAt l m x).2 = (Bank.splitAt l m y).2) :
    shrink p x y = shrink p (Bank.splitAt l m x).1 (Bank.splitAt l m y).1 := by
  rw [shrink, Fin.prod_univ_add]
  have e (i : Fin m) : x (Fin.natAdd l i) = y (Fin.natAdd l i) := congrFun h i
  simp only [e, if_true, prod_const_one, mul_one]
  rfl

def noiseAll (p : Prob) (n : ℕ) := boxNoise p (List.finRange n)

theorem density (odd : Odd l) (d : Wire m) (p : Prob) (ρ : MState (R × Bit)) :
    (((CPTPMap.id (dIn := R)).prod (noiseAll p (l+m))) (packet odd d ∅ ρ)).m =
      ∑ s ∈ (univ : Word l).powerset, (weight p s : ℂ) • (packet odd d s ρ).m := by
  ext x y
  rw [noiseAll, Vote.layer, mixture]
  change (shrink p x.2 y.2 : ℂ) * _ = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cells]
  let a := Bank.splitAt l m x.2
  let b := Bank.splitAt l m y.2
  have clean (z : Wire l) : Vote.phase ∅ z = 1 := by simp [factors]
  by_cases hx : a.2 = d
  · by_cases hy : b.2 = d
    · dsimp only [a] at hx
      dsimp only [b] at hy
      rw [idle (l := l) (m := m) p _ _ (hx.trans hy.symm), shrink, ← mixture]
      simp only [entry, hx, hy, if_true, clean, Complex.ofReal_one, one_mul, Complex.ofReal_sum,
        Complex.ofReal_mul, sum_mul]
      apply sum_congr rfl
      intro s _
      simp only [mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    · simp [entry, show (Bank.splitAt l m y.2).2 ≠ d from hy]
  · simp [entry, show (Bank.splitAt l m x.2).2 ≠ d from hx]


def score {n : ℕ} (D : CPTPMap (Wire n) Bit) (ρ : MState (Bit × Wire n)) : ℝ :=
  (QuantumMemory.targetRead (pairs Bit)).measure
    (((CPTPMap.id (dIn := Bit)).prod D) ρ) true

theorem exact_score (odd : Odd l) (d : Wire m) (p : Prob) (ρ : MState (Bit × Bit))
    (D : CPTPMap (Wire (l+m)) Bit) :
    score D (((CPTPMap.id (dIn := Bit)).prod (noiseAll p (l+m))) (packet odd d ∅ ρ)) =
      ∑ s ∈ (univ : Word l).powerset, weight p s * score D (packet odd d s ρ) := by
  let G := (CPTPMap.id (dIn := Bit)).prod D
  let F (X : Matrix (Bit × Wire (l+m)) (Bit × Wire (l+m)) ℂ) :=
    (G.map X * (MState.pure (pairs Bit)).m).trace
  have h (x : MState (Bit × Wire (l+m))) : score D x = (F x.m).re := by
    rw [score, QuantumMemory.target_probability, MState.exp_val, HermitianMat.inner_eq_re_trace]
    rfl
  simp_rw [h]
  rw [density]
  simp only [F, map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, zero_mul, sub_zero]

#print axioms cells
#print axioms idle
#print axioms density
#print axioms exact_score
end Round
