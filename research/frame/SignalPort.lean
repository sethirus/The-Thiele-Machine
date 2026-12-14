import SignalDelivery
import PortPower

/- Choose which wires to replace by a bijection of the coordinates.
   A signed difference may have arbitrary correlations across the cut. -/
noncomputable section
open Matrix Real SignalDelivery SignalSize PortPower AgeState ShiftedGain Finset
open scoped MatrixOrder ComplexOrder
namespace SignalPort
variable {n m F R : Type} [Fintype n] [Fintype m] [Fintype F] [Fintype R]
local notation "Mat" => Matrix n n ℂ

lemma traceAvg [DecidableEq n] (X : Mat) : avg X = X.trace.re / Fintype.card n := by
  simp [avg,pair]

lemma normalized_eq (X : Mat) : normalized X = sqr X := by
  unfold normalized sqr pair
  rw [← trace_power,Complex.ofReal_re]

lemma reindexAvg [DecidableEq n] [DecidableEq m] (e : m ≃ n) (X : Mat) :
    avg (X.submatrix e e) = avg X := by
  rw [traceAvg,traceAvg,Fintype.card_congr e]
  have z : (X.submatrix e e).trace = X.trace := e.sum_comp (fun i => X i i)
  rw [z]

lemma reindexSize (e : m ≃ n) (X : Mat) : sqr (X.submatrix e e) = sqr X := by
  rw [← normalized_eq, ← normalized_eq, normalized, normalized,Fintype.card_congr e]
  unfold power
  simp only [submatrix_apply]
  congr 1
  have z (j : m) : ∑ i, ‖X (e i) (e j)‖ ^ 2 = ∑ i, ‖X i (e j)‖ ^ 2 :=
    e.sum_comp fun i => ‖X i (e j)‖ ^ 2
  simp_rw [z]
  exact e.sum_comp fun j => ∑ i, ‖X i j‖ ^ 2

omit [Fintype R] in
lemma discardPos {X : AgeChannel.Box F R} (p : X.PosSemidef) :
    (PortPower.discard X).PosSemidef := by
  have e : PortPower.discard X = ∑ a : F, X.submatrix (Prod.mk a) (Prod.mk a) := by
    ext i j
    simp [PortPower.discard,Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ fun _ _ => p.submatrix _

def deliver (D : Matrix F F ℂ) (U X : AgeChannel.Box F R) := U * fresh D X * Uᴴ

theorem reset [DecidableEq F] [DecidableEq R] {D : Matrix F F ℂ} (h : density D)
    (U : AgeChannel.Box F R) (unit : Uᴴ * U = 1) {k : ℕ} (card : Fintype.card F = 2^k) :
    Delivery (deliver D U) (k * log 2) := by
  constructor
  · intro A B
    have e : fresh D (A-B) = fresh D A - fresh D B := by
      ext i j
      simp [fresh, PortPower.discard, Finset.sum_sub_distrib, mul_sub]
    simp only [deliver, e, Matrix.mul_sub, Matrix.sub_mul]
  · intro A p
    exact (h.1.kronecker (discardPos p)).mul_mul_conjTranspose_same U
  · intro A
    rw [traceAvg,traceAvg,deliver,trace_mul_cycle,unit,Matrix.one_mul]
    have e : (fresh D A).trace = D.trace * A.trace := by
      simp only [trace, diag_apply, fresh, Matrix.of_apply, PortPower.discard,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [e,h.2,one_mul]
  · intro A
    have z := PortPower.charge D A U unit
    rw [← normalized_eq, ← normalized_eq, deliver, ← log_pow, exp_log (by positivity)]
    rw [card,Nat.cast_pow,Nat.cast_ofNat] at z
    rw [mul_comm (normalized A)]
    exact z.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (purity h)) (div_nonneg (PortPower.positive A) (by positivity)))

theorem move [DecidableEq n] [DecidableEq m] (e : m ≃ n)
    {D : Matrix m m ℂ → Matrix m m ℂ} {c : ℝ} (d : Delivery D c) :
    Delivery (fun X : Mat => (D (X.submatrix e e)).submatrix e.symm e.symm) c := by
  constructor
  · intro A B
    rw [show (A-B).submatrix e e = A.submatrix e e - B.submatrix e e from rfl, d.sub]
    rfl
  · exact fun p => (d.pos (p.submatrix _)).submatrix _
  · intro A
    rw [reindexAvg, d.trace, reindexAvg]
  · intro A
    rw [reindexSize]
    exact (d.size _).trans_eq (by rw [reindexSize])

end SignalPort
#print axioms SignalPort.reindexAvg
#print axioms SignalPort.reindexSize
#print axioms SignalPort.discardPos
#print axioms SignalPort.reset
#print axioms SignalPort.move
