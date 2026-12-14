import SignError
import ReadStates

/- Shifting and scaling the actual inputs is justified at the port.
   The amount of fresh space may vary from one morning to the next. -/
noncomputable section
open Matrix Real Finset SignalSize SignalDelivery SignalPort SignRecovery WireNoise
  SignDiagonal SignCancel SignContract AgeState WireGauge PortPower
open scoped MatrixOrder ComplexOrder
namespace SignPort
variable {n k : ℕ} {X : Table n}

def port (k : ℕ) (P : Table n → Table n) :=
  ReadDepth.admitted k P ∧ ∀ (t : ℝ) (X), P (t • X) = t • P X

theorem actualPort {F R : Type} [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R]
    [Nonempty F] [Nonempty R] (e : (F × R) ≃ (AllWires.box n).pos)
    {D : Matrix F F ℂ} (d : density D) (U : AgeChannel.Box F R)
    (unit : Uᴴ * U = 1) (card : Fintype.card F = 2^k) :
    port k (fun X : Table n => (deliver D U (X.submatrix e e)).submatrix e.symm e.symm) := by
  refine ⟨(ReadStates.morning e d U unit card le_rfl).1,?_⟩
  intro t A
  have g : fresh D ((t • A).submatrix e e) = t • fresh D (A.submatrix e e) := by
    ext i j
    simp [fresh, PortPower.discard, Complex.real_smul, Finset.mul_sum, mul_left_comm]
  simp only [deliver,g,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem nonneg (x : state X) : 0 ≤ deficit X := by
  let a := x.1.isHermitian.eigenvalues
  have m := x.2
  rw [average _ (axesOf x.1.isHermitian),div_eq_iff (by positivity),one_mul] at m
  have p (i) : a i - 1 ≤ a i * log (a i) := by
    rcases (x.1.eigenvalues_nonneg i).eq_or_lt with z | l
    · simp [a,← z]
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr l)) l.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ l.ne'] at e
    unfold a
    linarith
  have b := sum_le_sum (s := univ) (fun i _ => p i)
  simp only [sum_sub_distrib,a,m,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self] at b
  rw [deficit,table x.1.isHermitian (axesOf x.1.isHermitian)]
  exact div_nonneg b (by positivity)

theorem recordNonneg {d h : ℝ} (a : records X d h) : 0 ≤ h := by
  obtain ⟨_,_,u,_,_,rfl⟩ := a
  exact (nonneg u).trans (le_max_left _ _)

theorem send {q : ℝ} (lo : 0 < q) (hi : q < 1) {P : Table n → Table n}
    (D : port k P) (x : state X) {h : ℝ} (b : deficit X ≤ h) :
    state (P X) ∧ state (noise n q (P X)) ∧ deficit (P X) ≤ h+k*log 2 ∧
      deficit (noise n q (P X)) ≤ q^2*(h+k*log 2) := by
  have p := D.1.1.pos x.1
  have m := (D.1.1.trace X).trans x.2
  have u := (delivery D.1 x.1 x.2).trans (add_le_add b le_rfl)
  exact ⟨⟨p,m⟩,⟨WashLimits.positive (actual n) p lo.le hi.le,
    (SignalSigns.same (actual n) _ _).trans m⟩,u,
    (wash lo hi.le p m).trans (mul_le_mul_of_nonneg_left u (sq_nonneg _))⟩

end SignPort
#print axioms SignPort.actualPort
#print axioms SignPort.nonneg
#print axioms SignPort.recordNonneg
#print axioms SignPort.send
