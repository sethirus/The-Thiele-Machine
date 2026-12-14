import SignCancel

/- Recover both unit-mean signs from the two actual matrices. -/
noncomputable section
open Matrix Real Finset AxesGain CornerAxes SignCancel WireGauge TwoCopies SignalSize
open scoped MatrixOrder ComplexOrder
namespace SignBoth
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "Mat" => Matrix n n ℂ

theorem one {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef)
    {U : unitary Mat} {x : n → ℝ} (diff : axes U (A-B) = diagR x)
    {t : ℝ} (hp : 0 < t) (sz : ∑ i, max (x i) 0 = t * Fintype.card n) :
    ∃ Z : Mat, Z.PosSemidef ∧ Z.trace.re = Fintype.card n ∧
      axes U Z = diagR (fun i => max (x i) 0 / t) ∧
      t*deficit Z ≤ deficit A + 1/2 - t*log t := by
  let y (i : n) := max (x i) 0 / t
  have p := (copied U y (fun i => div_nonneg (le_max_right _ _) hp.le)).1
  have e : axes U (copy U y) = diagR y := StarAlgEquiv.apply_symm_apply _ _
  have m : (copy U y).trace.re = Fintype.card n := by
    rw [← trace_axes U,e,diagR,trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re,y,← Finset.sum_div,sz]
    field_simp
  exact ⟨_,p,m,e,SignCancel.positive a b diff hp p.isHermitian e m⟩

theorem both {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef)
    (zero : avg (A-B) = 0) {t : ℝ} (hp : 0 < t) (ht : amt (A-B) = 2*t) :
    ∃ G H : Mat, G.PosSemidef ∧ H.PosSemidef ∧ G.trace.re = Fintype.card n ∧
      H.trace.re = Fintype.card n ∧ A-B = t • (G-H) ∧
      t*deficit G ≤ deficit A + 1/2 - t*log t ∧
      t*deficit H ≤ deficit B + 1/2 - t*log t := by
  have h := a.isHermitian.sub b.isHermitian
  let U := h.eigenvectorUnitary
  let x := h.eigenvalues
  have d : axes U (A-B) = diagR x := axesOf h
  have rev : axes U (B-A) = diagR (fun i => -x i) := by
    rw [← neg_sub A B,map_neg,d]
    simp [diagR]
  have card : (0:ℝ) < Fintype.card n := by positivity
  rw [average U d,div_eq_zero_iff] at zero
  rw [absolute U h d,div_eq_iff card.ne'] at ht
  have z := zero.resolve_right card.ne'
  have px (i : n) : max (x i) 0 = (|x i| + x i)/2 := by
    rcases le_total 0 (x i) with l|l
    · rw [max_eq_left l,abs_of_nonneg l]; ring
    · rw [max_eq_right l,abs_of_nonpos l]; ring
  have nx (i : n) : max (-x i) 0 = (|x i| - x i)/2 := by
    rcases le_total 0 (x i) with l|l
    · rw [max_eq_right (neg_nonpos.mpr l),abs_of_nonneg l]; ring
    · rw [max_eq_left (neg_nonneg.mpr l),abs_of_nonpos l]; ring
  obtain ⟨G,p,m,e,g⟩ := one a b d hp (by
    simp only [px,← Finset.sum_div,sum_add_distrib,ht,z];ring)
  obtain ⟨H,q,l,f,j⟩ := one b a rev hp (by
    simp only [nx,← Finset.sum_div,sum_sub_distrib,ht,z];ring)
  refine ⟨G,H,p,q,m,l,?_,g,j⟩
  apply (axes U).injective
  change axes U (A-B) = axes U (t • (G-H))
  have sm : axes U (t • (G-H)) = t • axes U (G-H) := by
    simp only [axes,Unitary.conjStarAlgAut_symm_apply, Matrix.mul_smul,Matrix.smul_mul]
  rw [d,sm,map_sub,e,f,diagR,diagR,diagR,diagonal_sub,← diagonal_smul]
  congr 1
  funext i
  have id : x i = t * (max (x i) 0 / t - max (-x i) 0 / t) := by
    rw [px,nx]
    field_simp
    ring
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub, Pi.smul_apply,Pi.sub_apply,
    Complex.real_smul] using congrArg Complex.ofReal id

end SignBoth
#print axioms SignBoth.one
#print axioms SignBoth.both
