import ReadDiagonal
import ReadTensor

/- The old wires disappear. Concavity is needed twice, first on the
   diagonal and then on the entries added by the partial trace. -/
noncomputable section
open Real Finset Matrix AxesGain CornerAxes WireGauge ReadPower SignalPort
open scoped MatrixOrder ComplexOrder Kronecker
namespace ReadDiscard
variable {F R : Type} [Fintype F] [Fintype R] [Nonempty F]
local notation "Left" => Matrix F F ℂ
local notation "Right" => Matrix R R ℂ
local notation "Box" => Matrix (F × R) (F × R) ℂ

theorem average (x : F → ℝ) (pos : ∀ i, 0 ≤ x i) {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    ∑ i, x i ^ r ≤ (Fintype.card F : ℝ)^(1-r) * (∑ i, x i)^r := by
  let m := (Fintype.card F : ℝ)
  have mp : 0 < m := by unfold m; positivity
  have h := ReadDiagonal.concave lo.le hi.le (fun _ => m⁻¹) x
    (fun _ => by positivity) (by simp [m]) pos
  simp only [← mul_sum, mul_rpow (inv_nonneg.mpr mp.le) (sum_nonneg (fun i _ => pos i)),
    inv_rpow mp.le] at h
  rw [inv_mul_le_iff₀ mp] at h
  rw [rpow_sub mp, rpow_one, div_eq_mul_inv, mul_assoc]
  exact h

variable [DecidableEq F] [DecidableEq R]

theorem discard {X : Box} (h : X.PosSemidef) {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    power X r ≤ (Fintype.card F : ℝ)^(1-r) * power (PortPower.discard X) r := by
  have p := discardPos h
  let V := p.isHermitian.eigenvectorUnitary
  let U := ReadTensor.basis (1 : unitary Left) V
  let Y := axes U X
  have e : Y = ((star U : unitary Box) : Box) * X * ((star U : unitary Box) : Box)ᴴ := by
    rw [show ((star U : unitary Box) : Box) = star (U : Box) from rfl,
      ← Matrix.star_eq_conjTranspose, star_star]
    rfl
  have z : Y.PosSemidef := by rw [e]; exact h.mul_mul_conjTranspose_same _
  have a : power Y r = power X r := by rw [e,ReadPower.rotate h.isHermitian]
  have row (j : R) : ∑ i, (Y (i,j) (i,j)).re = p.isHermitian.eigenvalues j := by
    have f : PortPower.discard Y = diagR p.isHermitian.eigenvalues :=
      (ReadTensor.discard V X).trans (axesOf p.isHermitian)
    simpa [PortPower.discard, diagR, Complex.re_sum] using
      congrArg (fun A : Right => (A j j).re) f
  rw [← a,spectral p,mul_sum]
  apply (ReadDiagonal.spread z lo.le hi.le).trans
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_le_sum fun j _ => by
    rw [← row j]
    exact average _ (fun _ => (Complex.nonneg_iff.mp z.diag_nonneg).1) lo hi

theorem replace {X : Box} (h : X.PosSemidef) {D : Left} (d : D.PosSemidef) (U : Box)
    (u : Uᴴ * U = 1) {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    power D r * power X r ≤ (Fintype.card F : ℝ)^(1-r) * power (deliver D U X) r := by
  let V : unitary Box := ⟨U,u,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp u⟩
  have z := discardPos h
  change _ ≤ _ * power ((V : Box) * (D ⊗ₖ PortPower.discard X) * (V : Box)ᴴ) r
  rw [ReadPower.rotate (d.kronecker z).isHermitian,ReadTensor.tensor d z, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (discard h lo hi) (ReadPower.nonneg d _)

end ReadDiscard
#print axioms ReadDiscard.average
#print axioms ReadDiscard.discard
#print axioms ReadDiscard.replace
