import SignContract

/- Keep the two witnesses together. The scalar d is half the mean
   absolute size of X. A record of the signs includes their original
   direction, so the next delivery can act on both. -/
noncomputable section
open Matrix Real Finset SignalSize ShiftedGain SignCancel SignBoth WireGauge
  AxesGain CornerAxes SignedReserve
open scoped MatrixOrder ComplexOrder
namespace SignRecovery
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Mat" => Matrix n n ℂ

def state (X : Mat) := X.PosSemidef ∧ avg X = 1

def records (X : Mat) (d h : ℝ) := ∃ G H : Mat,
  state G ∧ state H ∧ X = d • (G-H) ∧ h = max (deficit G) (deficit H)

omit [Nonempty n] in
theorem scale {X : Mat} (x : X.IsHermitian) {t : ℝ} (l : 0 ≤ t) :
    amt (t • X) = t * amt X := by
  have eq : axes x.eigenvectorUnitary (t • X) =
      diagR (fun i => t * x.eigenvalues i) := by
    rw [AxesGain.scale,axesOf x]
    ext i j
    simp [diagR, Matrix.diagonal_apply, Complex.real_smul]
  rw [absolute _ (show (t • X).IsHermitian by rw [IsHermitian,conjTranspose_smul,star_trivial,x.eq]) eq,absolute _ x (axesOf x)]
  simp only [abs_mul, abs_of_nonneg l,← mul_sum,mul_div_assoc]

theorem unit {X : Mat} (h : X.trace.re = Fintype.card n) : avg X = 1 := by
  simp [avg,ShiftedGain.pair,h,Fintype.card_ne_zero]

theorem recover {A B X : Mat} {d e z : ℝ} (a : state A) (b : state B)
    (rep : X = d • (A-B)) (pd : 0 < d) (pe : 0 < e) (val : amt X = 2*e)
    (ca : deficit A ≤ z) (cb : deficit B ≤ z) :
    ∃ h, records X e h ∧ e*h ≤ d*z + d ∧ e*h ≤ d*z+d/2+(d-e) := by
  have tr : avg (A-B) = 0 := by
    rw [avg,rightSub,sub_div]
    exact sub_eq_zero.mpr (a.2.trans b.2.symm)
  have size : amt (A-B) = 2*(e/d) := by
    rw [rep,scale (a.1.isHermitian.sub b.1.isHermitian) pd.le] at val
    rw [← mul_div_assoc,eq_div_iff pd.ne',mul_comm,val]
  have r := div_pos pe pd
  obtain ⟨G,H,g,h,m,l,eq,u,v⟩ := SignBoth.both a.1 b.1 tr r size
  have w := max_le (u.trans (sub_le_sub (add_le_add ca le_rfl) le_rfl))
    (v.trans (sub_le_sub (add_le_add cb le_rfl) le_rfl))
  rw [← mul_max_of_nonneg _ _ r.le] at w
  have s := mul_le_mul_of_nonneg_left w pd.le
  rw [← mul_assoc,mul_div_cancel₀ _ pd.ne'] at s
  have id : X = e • (G-H) := by rw [rep,eq,smul_smul,mul_div_cancel₀ _ pd.ne']
  refine ⟨_,⟨G,H,⟨g,unit m⟩,⟨h,unit l⟩,id,rfl⟩,?_,?_⟩
  · linarith only [s, mul_le_mul_of_nonneg_left (normalize r).1 pd.le]
  · have t := mul_le_mul_of_nonneg_left (normalize r).2 pd.le
    rw [mul_sub,mul_div_cancel₀ _ pd.ne'] at t
    linarith only [s,t]

end SignRecovery
#print axioms SignRecovery.scale
#print axioms SignRecovery.unit
#print axioms SignRecovery.recover
