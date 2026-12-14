import JoinedGain

/- Two matrices with the same Gram matrix differ by a unitary on the left.
   Use a section on the range only. Null vectors go to null vectors, so
   this also covers repeated or zero singular values. -/
noncomputable section
open Matrix AxesGain CrossGain
open scoped ComplexOrder MatrixOrder
namespace CornerAxes
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "E" => EuclideanSpace ℂ n

lemma product (A B : Mat) :
    toEuclideanLin (A * B) = (toEuclideanLin A).comp (toEuclideanLin B) :=
  Matrix.toLpLin_mul_same 2 A B

lemma same_norm {A B : Mat} (e : Aᴴ * A = Bᴴ * B) (x : E) :
    ‖toEuclideanLin A x‖ = ‖toEuclideanLin B x‖ := by
  have k := DFunLike.congr_fun (congrArg toEuclideanLin e) x
  simp only [product, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply] at k
  have h := congrArg (fun z => inner ℂ x z) k
  simp only [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

lemma represent (L : E →ₗᵢ[ℂ] E) :
    ∃ U : unitary Mat, toEuclideanLin (U : Mat) = L.toLinearMap := by
  obtain ⟨U,e⟩ := toEuclideanLin.surjective L.toLinearMap
  refine ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩, e⟩
  apply toEuclideanLin.injective
  rw [Matrix.star_eq_conjTranspose, product, toEuclideanLin_conjTranspose_eq_adjoint, e]
  change (LinearMap.adjoint L.toLinearMap).comp L.toLinearMap = Matrix.toLpLin 2 2 (1 : Mat)
  rw [Matrix.toLpLin_one]
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact L.inner_map_map y x

theorem match_range {A B : Mat} (e : Aᴴ * A = Bᴴ * B) :
    ∃ U : unitary Mat, (U : Mat) * A = B := by
  let f := toEuclideanLin A
  let g := toEuclideanLin B
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have back (y : LinearMap.range f) : f (s y) = y :=
    congrArg Subtype.val (DFunLike.congr_fun hs y)
  let L : LinearMap.range f →ₗᵢ[ℂ] E :=
    { g.comp s with
      norm_map' := by
        intro y
        change ‖g (s y)‖ = ‖y‖
        exact (same_norm e (s y)).symm.trans (congrArg norm (back y)) }
  obtain ⟨U,hU⟩ := represent L.extend
  refine ⟨U, toEuclideanLin.injective ?_⟩
  rw [product,hU]
  apply LinearMap.ext
  intro x
  change L.extend (f.rangeRestrict x : E) = g x
  rw [LinearIsometry.extend_apply]
  change g (s (f.rangeRestrict x)) = g x
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  change ‖toEuclideanLin B _‖ = 0
  rw [← same_norm e, map_sub, back]
  change ‖f x - f x‖ = 0
  rw [sub_self, norm_zero]

def diagR (u : n → ℝ) : Mat := diagonal fun i => ↑(u i)

omit [Fintype n] in
lemma adj (u : n → ℝ) : (diagR u)ᴴ = diagR u := by
  simp [diagR, diagonal_conjTranspose]

def sv (C : Mat) (i : n) :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i)

theorem choose_axes (C : Mat) :
    ∃ U V : unitary Mat, cross U V C = diagR (sv C) := by
  have h := posSemidef_conjTranspose_mul_self C
  let V := h.isHermitian.eigenvectorUnitary
  let u i := Real.sqrt (h.isHermitian.eigenvalues i)
  have spec : axes V (Cᴴ * C) = diagR (h.isHermitian.eigenvalues) := by
    have eq := congrArg (axes V) h.isHermitian.spectral_theorem
    unfold V axes at eq ⊢
    rw [StarAlgEquiv.symm_apply_apply] at eq
    exact eq
  have e : (diagR u)ᴴ * diagR u = (C * (V : Mat))ᴴ * (C * (V : Mat)) := by
    rw [adj, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (V : Mat)ᴴ Cᴴ,
        ← Matrix.star_eq_conjTranspose (V : Mat)]
    change diagR u * diagR u = axes V (Cᴴ * C)
    rw [spec, diagR, diagonal_mul_diagonal, diagR]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  obtain ⟨U,he⟩ := match_range e
  refine ⟨U,V,?_⟩
  change cross U V C = diagR u
  rw [cross, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, U.property.1, Matrix.one_mul]

lemma norm_sq (u : n → ℝ) : ShiftedGain.pair (diagR u) (diagR u) = ∑ i, u i ^ 2 := by
  rw [ShiftedGain.pair, adj, diagR, diagonal_mul_diagonal, trace_diagonal]
  simp [Complex.re_sum, pow_two]

end CornerAxes
#print axioms CornerAxes.same_norm
#print axioms CornerAxes.represent
#print axioms CornerAxes.match_range
#print axioms CornerAxes.choose_axes
#print axioms CornerAxes.norm_sq
