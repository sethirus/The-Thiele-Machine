import CornerGain
import CrossGain

/- Evaluate the upper-right corner of the same shifted equation in
   two bases. Uniqueness removes the choice of eigenvectors. -/
noncomputable section
open Matrix ShiftedGain AxesGain TaylorGain CrossGain CornerGain intervalIntegral
open scoped ComplexOrder MatrixOrder
namespace BridgeGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
variable {X Y : Matrix n n ℂ}

def levels (hx : X.PosDef) (hy : Y.PosDef) (s : ℝ) (p : n × n) :=
  line (hx.1.eigenvalues p.1) (hy.1.eigenvalues p.2) s

lemma scale (U V : unitary Mat) (a : ℝ) (T : Mat) :
    cross U V (a • T) = a • cross U V T := by
  simp only [cross, Matrix.mul_smul, Matrix.smul_mul]

lemma entry (hx : X.PosDef) (hy : Y.PosDef) {s r : ℝ} {T Z : Mat}
    (e : (1-s) • (X * Z) + s • (Z * Y) + r • Z = T) (p : n × n) :
    cross (basis hx) (basis hy) T p.1 p.2 =
    (levels hx hy s p + r) • cross (basis hx) (basis hy) Z p.1 p.2 := by
  have add : ∀ A B : Mat, cross (basis hx) (basis hy) (A+B) =
      cross (basis hx) (basis hy) A + cross (basis hx) (basis hy) B := by
    intros; simp only [cross, Matrix.mul_add, Matrix.add_mul]
  rw [← e, add, add, scale, scale, scale, CrossGain.left, CrossGain.right _ _ Z Y,
    spectrum hx, spectrum hy]
  simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
    levels, line, Complex.real_smul]
  push_cast
  ring

theorem logarithm (hx : X.PosDef) (hy : Y.PosDef) (T : Mat) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    MatrixLogGain.logForm (corner T) s (both X Y) =
    ∑ p, weight (cross (basis hx) (basis hy) T) p * Real.log (levels hx hy s p) := by
  let w := weight (cross (basis hx) (basis hy) T)
  have h := pd hx hy
  have hp : ∀ p, 0 < levels hx hy s p :=
    fun _ => pos (hx.eigenvalues_pos _) (hy.eigenvalues_pos _) hs
  have eq : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      MatrixLogGain.kernel (corner T) s t (both X Y) = LogGain.total w (levels hx hy s) t := by
    intro t ht
    have hr := div_pos (sub_pos.mpr ht.2) ht.1
    obtain ⟨Z, e⟩ := onto hs.1 hs.2 hr h.posSemidef (corner T)
    apply mul_left_cancel₀ (pow_pos ht.1 2).ne'
    rw [MatrixLogGain.common _ hs.1 hs.2 ht h e, LogGain.expand _ _ hp t ht,
      pairing, pairing]
    have same : (corner T).toBlocks₁₂ = T := rfl
    unfold w
    rw [same, mass, iso, ← iso (basis hx) (basis hy) T Z.toBlocks₁₂, AxesGain.split _ (cross _ _ _)]
    congr 1
    exact Finset.sum_congr rfl fun p _ =>
      coordinate _ _ _ (add_pos (hp p) hr) (entry hx hy (equation e) p)
  rw [← LogGain.integrate w _ hp]
  have i := MatrixLogGain.integrable (corner T) hs.1 hs.2 h
  have j := LogGain.integrable w _ hp
  exact le_antisymm (integral_mono_on_of_le_Ioo zero_le_one i j fun t ht => (eq t ht).le)
    (integral_mono_on_of_le_Ioo zero_le_one j i fun t ht => (eq t ht).ge)

theorem entries (hx : X.PosDef) (hy : Y.PosDef) (T : Mat) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (1-s) * HessianGain.term (corner T) s (both X Y) =
    ∑ p, weight (cross (basis hx) (basis hy) T) p *
      remainder (hx.1.eigenvalues p.1) (hy.1.eigenvalues p.2) s := by
  have same : (corner T).toBlocks₁₂ = T := rfl
  rw [HessianGain.term, logarithm hx hy T hs, pairing, same,
    ← iso (basis hx) (basis hy) T T, ← mass, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold levels remainder
  ring

def gain (T Z : Mat) := ∫ s in (0:ℝ)..1, (1-s) * HessianGain.term T s Z

theorem bridge (hx : X.PosDef) (hy : Y.PosDef) :
    (applyFn hy g).trace.re - (applyFn hx g).trace.re - pair (applyFn hx slope) (Y-X) =
    gain (corner (Y-X)) (both X Y) := by
  let f := fun (p : n × n) s => weight (cross (basis hx) (basis hy) (Y-X)) p *
    remainder (hx.1.eigenvalues p.1) (hy.1.eigenvalues p.2) s
  have e : gain (corner (Y-X)) (both X Y) = ∫ s in (0:ℝ)..1, ∑ p, f p s := by
    apply integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    exact fun s hs => entries hx hy _ hs
  rw [trace_formula, e, integral_finset_sum (f := f) (fun p _ =>
    ((cont (hx.eigenvalues_pos p.1) (hy.eigenvalues_pos p.2)).intervalIntegrable_of_Icc
      zero_le_one).const_mul _)]
  exact Finset.sum_congr rfl fun i _ => by unfold f; rw [integral_const_mul]

#print axioms entry
#print axioms logarithm
#print axioms entries
#print axioms bridge
end BridgeGain
