import ReadPower

/- Keep the incoming state's spectrum. Diagonalize only after taking the
   partial trace, so the old input may be correlated across the cut. -/
noncomputable section
open Matrix Real Finset AxesGain CornerAxes WireGauge ReadPower
open scoped MatrixOrder ComplexOrder Kronecker
namespace ReadTensor
variable {F R : Type} [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R]
local notation "Left" => Matrix F F ℂ
local notation "Right" => Matrix R R ℂ
local notation "Box" => Matrix (F × R) (F × R) ℂ

def basis (U : unitary Left) (V : unitary Right) : unitary Box :=
  ⟨(U : Left) ⊗ₖ (V : Right), by
    constructor <;>
      rw [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
        ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
    · rw [U.property.1, V.property.1, one_kronecker_one]
    · rw [U.property.2, V.property.2, one_kronecker_one]⟩

theorem axesProduct (U : unitary Left) (V : unitary Right) (D : Left) (Z : Right) :
    axes (basis U V) (D ⊗ₖ Z) = axes U D ⊗ₖ axes V Z := by
  simp only [axes,Unitary.conjStarAlgAut_symm_apply,basis,Matrix.star_eq_conjTranspose,
    conjTranspose_kronecker, ← mul_kronecker_mul]

theorem tensor {D : Left} {Z : Right} (d : D.PosSemidef) (z : Z.PosSemidef) (r : ℝ) :
    power (D ⊗ₖ Z) r = power D r * power Z r := by
  let U := d.isHermitian.eigenvectorUnitary
  let V := z.isHermitian.eigenvectorUnitary
  have e : axes (basis U V) (D ⊗ₖ Z) =
      diagR (fun i => d.isHermitian.eigenvalues i.1 * z.isHermitian.eigenvalues i.2) := by
    rw [axesProduct,axesOf d.isHermitian,axesOf z.isHermitian,diagR,diagR,
      diagonal_kronecker_diagonal]
    simp only [diagR,Complex.ofReal_mul]
  rw [table (d.kronecker z).isHermitian e, table d.isHermitian (axesOf d.isHermitian),
    table z.isHermitian (axesOf z.isHermitian), Fintype.sum_prod_type, sum_mul]
  simp only [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), mul_sum]

theorem discard (V : unitary Right) (X : Box) :
    PortPower.discard (axes (basis (1 : unitary Left) V) X) =
      axes V (PortPower.discard X) := by
  ext j k
  simp only [axes, Unitary.conjStarAlgAut_symm_apply, basis, PortPower.discard,
    Matrix.of_apply,Matrix.mul_apply, Fintype.sum_prod_type, Matrix.star_eq_conjTranspose,
    show ((1 : unitary Left) : Left) = 1 from rfl, conjTranspose_kronecker, conjTranspose_one, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply]
  simp [ite_mul, mul_ite, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

end ReadTensor
#print axioms ReadTensor.axesProduct
#print axioms ReadTensor.tensor
#print axioms ReadTensor.discard
