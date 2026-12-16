import DeskShape

/- Fixed-policy rational solutions on the reachable states. Off the support
   choose retention, which contributes only zero to the response. -/
noncomputable section
open Filter DeskPolicy DeskDiscount DeskRational DeskRate DeskWave Real Finset Matrix Polynomial
open scoped Topology
namespace DeskResolvent
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def unit (y : S) : ℝ := if seed D f k y = 0 then 0 else 1

def trim (p : S → Option I) (y : S) :=
  if seed D f k y = 0 then none else p y

def mat (p : S → Option I) := table f k (trim D f k p)

def response (p : S → Option I) (b : ℝ) (y : S) :=
  (((mat D f k p).charmatrix.adjugate *ᵥ (fun x => C (unit D f k x))) y).eval b /
    (mat D f k p).charpoly.eval b

theorem source (a : ℝ) (ha : 1 ≤ a) (p : S → Option I) :
    ∀ᶠ b in 𝓝[>] a, let w := response D f k p b
      (∀ y, seed D f k y = 0 → w y = 0) ∧
      ∀ y, b * w y = pick f k y (trim D f k p y) w + unit D f k y := by
  let M := mat D f k p
  have nonzero : ∀ᶠ b in 𝓝[>] a, M.charpoly.eval b ≠ 0 := by
    rcases DeskRational.sign a _ M.charpoly_monic.ne_zero with h|h
    · exact h.mono fun _ t => t.ne'
    · exact h.mono fun _ t => t.ne
  filter_upwards [nonzero,self_mem_nhdsWithin] with b nz hb
  let w := response D f k p b
  let T := Matrix.scalar S b - M
  have eq : w = (M.charpoly.eval b)⁻¹ • (T.adjugate *ᵥ unit D f k) := by
    funext y
    have aux : M.charmatrix.map (evalRingHom b) = T := by
      unfold T
      ext i j
      obtain rfl | hij := eq_or_ne i j <;> simp [*]
    change evalRingHom b ((M.charmatrix.adjugate *ᵥ _) y) / _ = _
    rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply,RingHom.map_adjugate,
      RingHom.mapMatrix_apply,aux,show evalRingHom b ∘ (fun y => C (unit D f k y)) =
        unit D f k by ext; simp,div_eq_inv_mul]
    rfl
  have solve : T *ᵥ w = unit D f k := by
    rw [eq,mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,
      show T.det = M.charpoly.eval b from (eval_charpoly _ _).symm,
      inv_smul_smul₀ nz]
  have hits (y) : b * w y = pick f k y (trim D f k p y) w + unit D f k y := by
    unfold T at solve
    rw [sub_mulVec,scalar_apply,← smul_one_eq_diagonal,smul_mulVec,one_mulVec] at solve
    have h : b * w y - (table f k (trim D f k p) *ᵥ w) y = _ := congrFun solve y
    rw [readRow] at h
    exact sub_eq_iff_eq_add'.mp h
  refine ⟨fun y z => ?_,hits⟩
  have x := hits y
  simp [trim,unit,z,pick] at x
  have pb : 1 < b := ha.trans_lt hb
  exact (mul_eq_zero.mp (show (b-1) * w y = 0 by linarith)).resolve_left (by linarith)

theorem comparison (pos : ∀ i, 0 < k i) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) {b : ℝ} (hb : exp c < b)
    (p : S → Option I) (x z : S → ℝ)
    (off : ∀ y, seed D f k y = 0 → x y ≤ z y)
    (localLe : ∀ y, seed D f k y ≠ 0 →
      b * x y - pick f k y (p y) x ≤ b * z y - pick f k y (p y) z) :
    ∀ y, x y ≤ z y := by
  have bp := (Real.one_le_exp_iff.mpr (DeskRate.nn D f k e)).trans_lt hb
  obtain ⟨v,lo,pay⟩ := (DeskThreshold.finite D f k b pos start bp e).mpr
    ((lt_log_iff_exp_lt ((exp_pos _).trans hb)).mpr hb)
  have pv (y) : 0 ≤ v y := (Nat.cast_nonneg _).trans (lo y)
  have active (y) (bad : z y < x y) : 0 < seed D f k y :=
    lt_of_le_of_ne (Nat.cast_nonneg _) fun h => (not_lt_of_ge (off y h.symm)) bad
  by_contra! bad
  obtain ⟨t,ht⟩ := bad
  let r (y) := (x y - z y) / v y
  obtain ⟨y,_,best⟩ := exists_max_image univ r ⟨t,mem_univ _⟩
  have rp : 0 < r y := (div_pos (sub_pos.mpr ht) ((active t ht).trans_le
    (lo t))).trans_le (best t (mem_univ _))
  have xy : z y < x y := by
    by_contra! no
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) (pv y))) rp
  have live := active y xy
  have same : r y * v y = x y - z y := div_mul_cancel₀ _ (live.trans_le (lo y)).ne'
  have le (s) : x s ≤ z s + r y * v s := by
    by_cases more : z s < x s
    · exact sub_le_iff_le_add'.mp ((div_le_iff₀ ((active s more).trans_le
        (lo s))).mp (best s (mem_univ _)))
    exact (le_of_not_gt more).trans (le_add_of_nonneg_right (mul_nonneg rp.le (pv _)))
  have sub := orderRow f k y (p y) le
  rw [combine,multiply] at sub
  have strict : pick f k y (p y) v < b * v y := by
    cases p y with
    | none => exact lt_mul_of_one_lt_left (live.trans_le (lo y)) bp
    | some i =>
      have w := (div_le_iff₀ (by exact_mod_cast pos i : (0:ℝ) < k i)).mpr (pay i y)
      exact w.trans_lt (sub_lt_self _ live)
  have gap := mul_lt_mul_of_pos_left strict rp
  linarith only [localLe y live.ne',sub,gap,congrArg (b * ·) same]

end DeskResolvent
#print axioms DeskResolvent.source
#print axioms DeskResolvent.comparison
