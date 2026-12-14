import ClosedWash

/- Compare the difference and sum *after* applying the same noise.
   The two images need not commute. Their cross term is nonnegative. -/
noncomputable section
open Matrix WireNoise WireGauge ShiftedGain ClosedGain BlockEnergy
open TwoCopies AxesGain CornerAxes
open scoped MatrixOrder ComplexOrder
namespace SignedWash
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem nonnegative {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef) : 0 ≤ pair A B := by
  rw [TestAxes.read (axesOf a.isHermitian) (axesOf b.isHermitian)]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (Complex.normSq_nonneg _) (mul_nonneg (b.eigenvalues_nonneg j)
      (a.eigenvalues_nonneg i))

theorem difference {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef) (d : ℝ) (hd : 0 ≤ d) :
    size d (A-B) ≤ size d (A+B) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hd
  rw [leftSub, rightSub, rightSub, plus, swap (A+B) A, swap (A+B) B, plus, plus]
  linarith only [nonnegative a b, nonnegative b a]

theorem parts {X : Mat} (h : X.IsHermitian) :
    ∃ A B : Mat, A.PosSemidef ∧ B.PosSemidef ∧ X = A-B ∧
      ∀ p, gauge (A+B) p = gauge X p := by
  let U := h.eigenvectorUnitary
  let x := h.eigenvalues
  let a (i : n) := max (x i) 0
  let b (i : n) := max (-x i) 0
  have p := (copied U a (fun i => le_max_right _ _)).1
  have q := (copied U b (fun i => le_max_right _ _)).1
  have d (i : n) : x i = a i - b i := by
    unfold a b
    rcases le_total 0 (x i) with l|l
    · rw [max_eq_left l, max_eq_right (neg_nonpos.mpr l), sub_zero]
    · rw [max_eq_right l, max_eq_left (neg_nonneg.mpr l), zero_sub, neg_neg]
  have s (i : n) : a i + b i = |x i| := by
    unfold a b
    rcases le_total 0 (x i) with l|l
    · rw [max_eq_left l, max_eq_right (neg_nonpos.mpr l), add_zero, abs_of_nonneg l]
    · rw [max_eq_right l, max_eq_left (neg_nonneg.mpr l), zero_add, abs_of_nonpos l]
  have e : axes U (copy U a + copy U b) = diagR (fun i => |x i|) := by
    rw [map_add, copy, copy, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
      diagR, diagR, diagR, diagonal_add]
    simp only [← Complex.ofReal_add, s]
  refine ⟨copy U a, copy U b, p, q, ?_, ?_⟩
  · apply (axes U).injective
    change axes U X = axes U (copy U a - copy U b)
    rw [map_sub, copy, copy, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
    have ex : axes U X = diagR x := axesOf h
    rw [ex, diagR, diagR, diagR, diagonal_sub]
    congr 1
    funext i
    exact_mod_cast d i
  · intro v
    rw [WireGauge.read h, WireGauge.gauge, ← trace_axes U, TraceTotal.rotate (p.add q).isHermitian _ e,
      diagR, trace_diagonal, Complex.re_sum]
    simp only [Function.comp_apply, Complex.ofReal_re, abs_abs, TwoDials.mean]
    rfl

theorem forward (k : ℕ) {X : Table k} (h : X.IsHermitian)
    {q : ℝ} (a : 0 < q) (b : q ≤ 1) :
    gauge (noise k q X) 2 ≤ gauge X (1+q^2) := by
  obtain ⟨A,B,p,r,x,e⟩ := parts h
  have u := WashLimits.positive (actual k) p a.le b
  have v := WashLimits.positive (actual k) r a.le b
  have l := (WashProduct.laws (actual k)).2 q
  have s : noise k q X = noise k q A - noise k q B := by
    rw [x, sub_eq_add_neg, l.sum]
    have neg := l.scale (-1) B
    simpa [sub_eq_add_neg] using congrArg (fun T => noise k q A + T) neg
  have t := ClosedWash.forward k (p.add r) a b
  rw [l.sum, e] at t
  rw [s, two (u.isHermitian.sub v.isHermitian)]
  exact (difference u v _ (by positivity)).trans t

end SignedWash
#print axioms SignedWash.nonnegative
#print axioms SignedWash.difference
#print axioms SignedWash.parts
#print axioms SignedWash.forward
