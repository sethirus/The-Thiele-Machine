import MeanGain

/- The trace comparison for a positive block matrix in axes in
   which the corner has nonnegative diagonal entries. -/
noncomputable section
open Matrix CornerGain SignGain SliceGain MeanGain ShiftedGain
open scoped ComplexOrder MatrixOrder
namespace JoinedGain
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

omit [DecidableEq ι] in
lemma transfer {X Y : ι → ℂ} {x y u : ι → ℝ} {r : ℝ}
    (ex : (fun i => (x i : ℂ)) = X) (ey : (fun i => (y i : ℂ)) = Y)
    (s : ∀ i, (tile (X i) (Y i) 0 0).PosDef)
    (t : ∀ i, (tile (X i) (Y i) (u i) (u i)).PosDef)
    (le : r ≤ ∑ i, (G (t i) - G (s i))) :
    ∃ (p : ∀ i, (tile (x i) (y i) 0 0).PosDef)
      (q : ∀ i, (tile (x i) (y i) (u i) (u i)).PosDef),
      r ≤ ∑ i, (G (q i) - G (p i)) := by
  subst X Y
  exact ⟨s,t,le⟩

theorem bound {A B : Mat} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (mass : ∑ i, u i ^ 2 = d*c^2)
    (left : pair A A = d*a^2) (right : pair B B = d*b^2)
    (h : (both A B).PosDef)
    (v : (both A B + ends (diagonal fun i => ↑(u i)) (diagonal fun i => ↑(u i))).PosDef) :
    ∃ (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef),
      G v - G h ≤ d*(G q-G p) + 2*(∑ i, BlockGain.g (u i)) - 2*d*BlockGain.g c := by
  rcases hc.eq_or_lt with zero | pos
  · subst c
    have all : ∀ i, u i = 0 := by
      rw [zero_pow (by decide), mul_zero] at mass
      intro i
      have e := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp mass
      exact sq_eq_zero_iff.mp (e i (Finset.mem_univ i))
    have p : (tile a b 0 0).PosDef := by
      rw [show tile a b 0 0 = diagonal (fun i : Bool => if i then (b : ℂ) else a) by
            ext i j; cases i <;> cases j <;> simp [tile, diagonal], posDef_diagonal_iff]
      intro i
      cases i
      · exact Complex.zero_lt_real.mpr ha
      · exact Complex.zero_lt_real.mpr hb
    refine ⟨p, by simpa using p, ?_⟩
    simp [all, ends, BlockGain.g]
  · let x i := (A i i).re
    let y i := (B i i).re
    have ex : (fun i => (x i : ℂ)) = A.diag := by
      funext i
      exact congrFun h.isHermitian.coe_re_diag (Sum.inl i)
    have ey : (fun i => (y i : ℂ)) = B.diag := by
      funext i
      exact congrFun h.isHermitian.coe_re_diag (Sum.inr i)
    have l : ∑ i, x i ^ 2 ≤ d*a^2 := (diagonal_size A).trans_eq left
    have r : ∑ i, y i ^ 2 ≤ d*b^2 := (diagonal_size B).trans_eq right
    obtain ⟨s,t,e⟩ := reduction (fun i => ↑(u i)) (fun i => ↑(u i)) h v
    obtain ⟨s',t',e'⟩ := transfer (u := u) ex ey s t e
    obtain ⟨p,q⟩ := comparison ha.le hb.le pos hd x y u hu mass l r t'
    exact ⟨p,q,e'.trans (WeightedGain.combine ha.le hb.le pos hd x y u hu mass l r p q s' t')⟩

end JoinedGain
#print axioms JoinedGain.transfer
#print axioms JoinedGain.bound
