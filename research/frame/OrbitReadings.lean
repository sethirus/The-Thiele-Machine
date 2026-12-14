import Fresh
import OrbitReserve

/- Read an arbitrary group measurement on the actual pair with its
   safe bit replaced by a fair bit. Recover both charges on the page,
   including missing entries. State the residual spectral obligations
   without a bound on entropy, mass or time in the hypotheses. -/
noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace MatrixMap
open QuantumMemory SealedMemory PairTest Signed OrbitReserve Spill Real HermitianMat
namespace ReadWeights
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def pour (n : ℕ) :=
  Fresh.pour Safe (Wire n) (MState.uniform (d := Safe))

theorem twice (x : MState (Safe × Wire n)) :
    (2:ℝ) • (pour n x).M = Margin.W x := by
  apply HermitianMat.ext
  ext ⟨i,s⟩ ⟨j,t⟩ : 1
  rw [mat_smul, Matrix.smul_apply, MState.mat_M, pour, Fresh.apply]
  have u : (MState.uniform (d := Safe)).m i j = if i = j then (1/2 : ℂ) else 0 := by
    change Matrix.diagonal (fun _ => ((1 / (Fintype.card Safe : ℝ) : ℝ) : ℂ)) i j = _
    simp [Matrix.diagonal_apply]
  rw [u]
  simp only [Margin.W,kronecker_mat,MState.mat_M,mat_one,Matrix.kroneckerMap_apply,
    Matrix.one_apply, Complex.real_smul]
  by_cases r : i = j <;> simp [r]; ring_nf; rfl

omit [DecidableEq D] in
theorem pointwise (x : MState (Safe × Wire n)) (M : POVM D (Safe × Wire n)) (i : D) :
    |⟪M.mats i, pt x⟫| ≤ 2 * (M.measure (pour n x) i : ℝ) := by
  change _ ≤ 2 * ⟪M.mats i,(pour n x).M⟫
  rw [← real_inner_smul_right,twice]
  obtain ⟨_,h,k⟩ := Margin.both x safe_two
  have a := HermitianMat.inner_ge_zero (M.nonneg i) h
  have b := HermitianMat.inner_ge_zero (M.nonneg i) k
  rw [inner_add_right] at a
  rw [inner_sub_right] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem read (x : MState (Safe × Wire n)) (M : POVM D (Safe × Wire n)) :
    (∑ i, PairLaw.term (M.measure (pour n x) i)
      (M.measure (pour n (pinching_map (Fresh.soap Safe (Wire n)) x)) i)) ≤ coherence x := by
  let y := pinching_map (Fresh.soap Safe (Wire n)) x
  let a := M.measure (pour n x)
  let b := M.measure (pour n y)
  have h : qRelativeEnt (MState.ofClassical (M.measure (pour n x)))
      (MState.ofClassical (M.measure (pour n y))) ≤ qRelativeEnt (pour n x) (pour n y) := by
    simpa only [← POVM.measureDiscard_apply] using
      (sandwichedRenyiEntropy_DPI_eq_one (pour n x) (pour n y) M.measureDiscard)
  have g := h.trans (sandwichedRenyiEntropy_DPI_eq_one x y (pour n))
  have e := EReal.coe_ennreal_le_coe_ennreal_iff.mpr g
  have u : (qRelativeEnt (MState.ofClassical a) (MState.ofClassical b)).toEReal ≤
      ((coherence x : ℝ) : EReal) := by
    unfold coherence TickBudget.coherence
    rw [erased_all]
    exact e.trans_eq (coherence_cost x _)
  have supp : (MState.ofClassical b).M.ker ≤ (MState.ofClassical a).M.ker := by
    by_contra k
    have bad : qRelativeEnt (MState.ofClassical a) (MState.ofClassical b) = ⊤ := by
      unfold qRelativeEnt SandwichedRelRentropy
      rw [dif_pos (zero_lt_one : (0:ℝ)<1),dif_neg k]
    rw [bad] at u
    exact EReal.coe_ne_top _ (top_unique u)
  rw [qRelativeEnt_ker supp,MState.coe_ofClassical,MState.coe_ofClassical,
    MatrixReadings.diag_inner] at u
  exact EReal.coe_le_coe_iff.mp u
#print axioms twice
#print axioms pointwise
#print axioms read
end ReadWeights

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace MatrixMap
open QuantumMemory SealedMemory PairTest Signed OrbitReserve Spill Real HermitianMat ReadWeights
namespace ReadDrawers
variable {n : ℕ} {D : Type} [Fintype D]

def pureSign (M : POVM D (Safe × Wire n)) (X : H (Safe × Wire n)) :=
  ∀ i, ⟪M.mats i,X⁻⟫ = 0 ∨ ⟪M.mats i,X⁺⟫ = 0

theorem mass (M : POVM D (Safe × Wire n)) (X : H (Safe × Wire n)) (h : pureSign M X) :
    (∑ i, max (-⟪M.mats i,X⟫) 0) = X⁻.trace := by
  have e (i : D) : max (-⟪M.mats i,X⟫) 0 = ⟪M.mats i,X⁻⟫ := by
    have b : ⟪M.mats i,X⟫ = ⟪M.mats i,X⁺⟫ - ⟪M.mats i,X⁻⟫ := by
      rw [← inner_sub_right, HermitianMat.posPart_add_negPart]
    rw [b]
    rcases h i with g|g
    · rw [g,sub_zero,max_eq_right (neg_nonpos.mpr (inner_ge_zero (M.nonneg i) X.posPart_nonneg))]
    · rw [g,zero_sub,neg_neg,max_eq_left (inner_ge_zero (M.nonneg i) X.negPart_nonneg)]
  simp_rw [e]
  rw [← sum_inner,M.normalized,real_inner_comm,inner_one]

variable {k : ℕ} {d : Fin k → ℕ}
abbrev Cells (d : Fin k → ℕ) := Σ i, Fin (d i)
variable (M : POVM (Cells d) (Safe × Wire n))
  (r : ∀ i, OrbitMap.Action n (Fin (d i))) (x y : MState (Safe × Wire n))

def signed (i : Fin k) (j : Fin (d i)) := ⟪M.mats ⟨i,j⟩,pt x⟫
def ref (i : Fin k) (j : Fin (d i)) : ℝ := M.measure (pour n x) ⟨i,j⟩

theorem build (p : Prob) (before : pureSign M (pt x)) (after : pureSign M (pt y))
    (channel : ∀ i, signed M y i = Piles.after (r i) p (signed M x i))
    (mix : ∀ i, ⟪M.mats ⟨i,(r i).point⟩,(layer n PairTest.fair).act (pt x)⟫ =
      (∑ m, signed M x i ((r i).run m (r i).point)) * Chance.fair n)
    (average : ∀ i j, ref M (pinching_map (Fresh.soap Safe (Wire n)) x) i j =
      (∑ m, ref M x i ((r i).run m j)) * Chance.fair n) : rows p x y := by
  have w (i : Fin k) : 0 ≤ total (signed M x i) := by
    apply PositiveDay.covers (r i) _ (r i).point
    rw [← mix]
    exact inner_ge_zero (M.nonneg _) (PairTest.wash x)
  let a (i : Fin k) : Weights n (d i) :=
    ⟨r i,signed M x i,ref M x i,fun j => pointwise x M ⟨i,j⟩, w i⟩
  refine ⟨k,d,a,?_,?_,?_,?_⟩
  · have b := mass M (pt x) before
    rw [Fintype.sum_sigma] at b
    exact b
  · have b := mass M (pt y) after
    rw [Fintype.sum_sigma] at b
    change (∑ i, total (minus (Piles.after (r i) p (signed M x i)))) = _
    simp_rw [← channel]
    exact b
  · have b : (∑ j, (M.measure (pour n x) j : ℝ)) = 1 := (M.measure (pour n x)).2
    rw [Fintype.sum_sigma] at b
    exact b
  · have b := ReadWeights.read x M
    rw [Fintype.sum_sigma] at b
    have c (i : Fin k) (j : Fin (d i)) :
        (M.measure (pour n (pinching_map (Fresh.soap Safe (Wire n)) x)) ⟨i,j⟩ : ℝ) = washed (a i) j :=
      (average i j).trans (PositiveDay.wash (r i) _ j)
    simp_rw [c] at b
    exact b
#print axioms mass
#print axioms build
end ReadDrawers
