import ContinuousGain

/- Add t to both diagonal blocks. The comparison square changes too.
   Let t decrease to zero in the inequality, on both sides at once. -/
noncomputable section
open Matrix ShiftedGain CornerGain SignGain SliceGain ContinuousGain Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace ClosedGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

def size (d : ℝ) (A : Mat) := Real.sqrt (pair A A / d)
def shift (A : Mat) (t : ℝ) := A + (t : ℂ) • (1 : Mat)

omit [DecidableEq n] in
lemma size_sq {d : ℝ} (hd : 0 < d) (A : Mat) : pair A A = d * size d A ^ 2 := by
  have k : 0 ≤ pair A A := (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  rw [size, Real.sq_sqrt (div_nonneg k hd.le), mul_div_cancel₀ _ hd.ne']

omit [Fintype n] in
lemma shifted {A : Mat} (h : A.PosSemidef) {t : ℝ} (ht : 0 < t) : (shift A t).PosDef :=
  PosDef.posSemidef_add h (PosDef.one.smul (Complex.zero_lt_real.mpr ht))

omit [Fintype n] in
lemma joint (A B : Mat) (t : ℝ) :
    both (shift A t) (shift B t) = shift (both A B) t := by
  simp only [shift, both, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
    smul_zero, add_zero]

omit [DecidableEq n] in
lemma present [Nonempty n] {A B : Mat} (h : (both A B).PosDef)
    {d : ℝ} (hd : 0 < d) : 0 < size d A ∧ 0 < size d B := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have l : 0 < A i i := h.diag_pos (i := Sum.inl i)
  have r : 0 < B i i := h.diag_pos (i := Sum.inr i)
  constructor
  · exact Real.sqrt_pos.mpr (div_pos (self_pos (by intro e; simp [e] at l)) hd)
  · exact Real.sqrt_pos.mpr (div_pos (self_pos (by intro e; simp [e] at r)) hd)

lemma strict [Nonempty n] {d : ℝ} (hd : 0 < d) {A B C : Mat}
    (h : (both A B).PosDef) (v : (both A B + ends C Cᴴ).PosDef) :
    total (both A B + ends C Cᴴ) - total (both A B) ≤
      d * (total (tile (size d A) (size d B) (size d C) (size d C)) -
           total (tile (size d A) (size d B) 0 0)) +
      2 * total C - 2*d*BlockGain.g (size d C) := by
  obtain ⟨l,r⟩ := present h hd
  obtain ⟨p,q,e⟩ := FreeCorner.bound (c := size d C) l r (Real.sqrt_nonneg _) hd
    (size_sq hd A) (size_sq hd B) (size_sq hd C) h v
  rw [agrees v, agrees h, agrees q, agrees p, singular_values C]
  exact e

omit [Fintype n] in
lemma cont_shift (A : Mat) : Continuous (shift A) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

omit [DecidableEq n] in
lemma cont_size (d : ℝ) : Continuous (size d : Mat → ℝ) := by
  have k : Continuous (fun X : Mat => Xᴴ * X) :=
    continuous_id.matrix_conjTranspose.mul continuous_id
  exact ((Complex.continuous_re.comp k.matrix_trace).div_const d).sqrt

lemma cont_square (d : ℝ) (A B : Mat) (c : ℂ) :
    Continuous fun t => tile (size d (shift A t)) (size d (shift B t)) c c := by
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> simp [tile] <;> try exact continuous_const
  · exact Complex.continuous_ofReal.comp ((cont_size d).comp (cont_shift A))
  · exact Complex.continuous_ofReal.comp ((cont_size d).comp (cont_shift B))

theorem bound [Nonempty n] {d : ℝ} (hd : 0 < d) {A B C : Mat}
    (h : (both A B).PosSemidef) (v : (both A B + ends C Cᴴ).PosSemidef) :
    total (both A B + ends C Cᴴ) - total (both A B) ≤
      d * (total (tile (size d A) (size d B) (size d C) (size d C)) -
           total (tile (size d A) (size d B) 0 0)) +
      2 * total C - 2*d*BlockGain.g (size d C) := by
  let left t := total (shift (both A B + ends C Cᴴ) t) - total (shift (both A B) t)
  let small (c : ℂ) t := total (tile (size d (shift A t)) (size d (shift B t)) c c)
  let right t := d * (small (size d C) t - small 0 t) + 2 * total C - 2*d*BlockGain.g (size d C)
  have l : Continuous left := (cont.comp (cont_shift _)).sub (cont.comp (cont_shift _))
  have k (c : ℂ) : Continuous (small c) := cont.comp (cont_square d A B c)
  have r : Continuous right :=
    ((continuous_const.mul ((k _).sub (k _))).add continuous_const).sub continuous_const
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), left t ≤ right t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h' := shifted h ht
    rw [← joint] at h'
    have f : both (shift A t) (shift B t) + ends C Cᴴ = shift (both A B + ends C Cᴴ) t := by
      rw [joint, shift, shift, add_right_comm]
    have v' := shifted v ht
    rw [← f] at v'
    have z := strict hd h' v'
    rw [f, joint] at z
    exact z
  have res : left 0 ≤ right 0 :=
    le_of_tendsto_of_tendsto (l.continuousWithinAt.tendsto) (r.continuousWithinAt.tendsto) e
  simpa [left, right, small, shift] using res

end ClosedGain
#print axioms ClosedGain.size_sq
#print axioms ClosedGain.joint
#print axioms ClosedGain.strict
#print axioms ClosedGain.bound
