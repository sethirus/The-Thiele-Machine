import BridgeGain

/- The trace difference with its initial slope subtracted, at fixed
   displacement. In the book the slope vanishes by block symmetry. -/
noncomputable section
open Matrix ShiftedGain TaylorGain CrossGain CornerGain BridgeGain intervalIntegral
open scoped ComplexOrder MatrixOrder
namespace TraceGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem comparison (T : Mat) :
    MonotoneOn (gain T) (MatrixLogGain.D n) ∧
    ConcaveOn ℝ (MatrixLogGain.D n) (gain T) := by
  have hI : ∀ X ∈ MatrixLogGain.D n,
      IntervalIntegrable (fun s => (1-s) * HessianGain.term T s X)
        MeasureTheory.volume 0 1 := by
    intro X hx
    exact ((show ContinuousOn (fun s : ℝ => 1-s) (Set.Icc 0 1) by fun_prop).mul
      (HessianGain.continuous T hx)).intervalIntegrable_of_Icc zero_le_one
  constructor
  · intro X hx Y hy le
    apply integral_mono_on zero_le_one (hI _ hx) (hI _ hy)
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((MatrixLogGain.comparison T hs.1 hs.2).1 hx hy le) (by norm_num : (0:ℝ) ≤ 4)) _
  refine ⟨MatrixLogGain.convex, ?_⟩
  intro X hx Y hy a b ha hb one
  have hm := MatrixLogGain.convex hx hy ha hb one
  simp only [smul_eq_mul, gain]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hI _ hx).const_mul a) ((hI _ hy).const_mul b)]
  apply integral_mono_on zero_le_one
    (((hI _ hx).const_mul a).add ((hI _ hy).const_mul b)) (hI _ hm)
  intro s hs
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
  have m := (MatrixLogGain.comparison T hs.1 hs.2).2.2 hx hy ha hb one
  simp only [smul_eq_mul, HessianGain.term] at m ⊢
  linarith only [m, congrArg (fun z : ℝ => z * pair T T) one]

variable {X Y U V : Matrix n n ℂ}

def excess (hx : X.PosDef) (hy : Y.PosDef) :=
  (applyFn hy g).trace.re - (applyFn hx g).trace.re - pair (applyFn hx slope) (Y-X)

theorem increases (hx : X.PosDef) (hy : Y.PosDef) (hu : U.PosDef) (hv : V.PosDef)
    (fix : Y-X = V-U) (le : X ≤ U) : excess hx hy ≤ excess hu hv := by
  have le' : Y ≤ V := by
    rw [← sub_add_cancel Y X, ← sub_add_cancel V U, fix]
    exact add_le_add_right le _
  unfold excess
  rw [bridge hx hy, bridge hu hv, fix]
  exact (comparison _).1 (pd hx hy) (pd hu hv) (CornerGain.order le le')

theorem concave (hx : X.PosDef) (hy : Y.PosDef) (hu : U.PosDef) (hv : V.PosDef)
    (fix : Y-X = V-U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a+b=1) :
    a * excess hx hy + b * excess hu hv ≤
    excess (MatrixLogGain.convex hx hu ha hb one) (MatrixLogGain.convex hy hv ha hb one) := by
  have e : a • Y + b • V - (a • X + b • U) = V-U := by
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, fix, ← add_smul, one, one_smul]
  have h := (comparison (corner (V-U))).2.2 (pd hx hy) (pd hu hv) ha hb one
  simp only [smul_eq_mul, both, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero] at h
  unfold excess
  rw [bridge hx hy, bridge hu hv, bridge, e, fix]
  exact h

#print axioms comparison
#print axioms increases
#print axioms concave
end TraceGain
