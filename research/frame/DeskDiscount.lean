import DeskSpectrum

/- Discounted sheets include the retention row, even at critical rate.
   One stationary choice realizes these equations arbitrarily close
   to the boundary. No such restriction is made on the actual counts. -/
noncomputable section
open OutsideRoom DeskRate DeskThreshold DeskPolicy Finset Real Filter
open scoped Topology
namespace DeskDiscount
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def pick (y : S) (i : Option I) (w : S → ℝ) :=
  match i with
  | none => w y
  | some a => row f k y (some a) w

def Solves (b : ℝ) (p : S → Option I) (w : S → ℝ) :=
  (∀ s, 0 ≤ w s) ∧ (∀ s, seed D f k s = 0 → w s = 0) ∧
  ∀ y, b * w y = pick f k y (p y) w + seed D f k y ∧
    ∀ i, pick f k y i w ≤ pick f k y (p y) w

theorem solve (pos : ∀ a, 0 < k a) {b : ℝ} (bp : 1 < b)
    (test : Test D f k (Fintype.card S) b) :
    ∃ p w, Solves D f k b p w := by
  obtain ⟨v,lo,supp,eq⟩ := DeskPolicy.fixed D f k bp pos test
  have pb : 0 < b := by linarith
  let g := 1 + 1/(b-1)
  have bg : 1 ≤ g := le_add_of_nonneg_right (div_nonneg zero_le_one (sub_nonneg.mpr bp.le))
  have pg : 0 < g := by linarith
  let F (x : S → ℝ) (y : S) := (max (x y) (best f k y x) + seed D f k y) / b
  have m : Monotone F := fun x z xz y => div_le_div_of_nonneg_right
    (add_le_add_left (max_le_max (xz y) (mono f k y xz)) _) pb.le
  let U := {z : S → ℝ | 0 ≤ z ∧ F z ≤ z}
  let z := fun s => v s * g
  have nn (y : S) : 0 ≤ seed D f k y := Nat.cast_nonneg _
  have hz : z ∈ U := by
    refine ⟨fun s => mul_nonneg ((nn s).trans (lo s)) pg.le, fun y => ?_⟩
    dsimp only [F]
    rw [div_le_iff₀ pb,← le_sub_iff_add_le]
    dsimp only [z]
    rw [scale f k y v g pg.le]
    apply max_le
    · have gi : g * (b - 1) = b := by
        unfold g
        rw [add_mul,div_mul_cancel₀ _ (by linarith : b-1 ≠ 0)]
        ring
      have h := (lo y).trans (le_mul_of_one_le_right ((nn y).trans (lo y)) bp.le)
      rw [← gi] at h
      linarith
    · have h := (div_le_iff₀ pb).mp ((le_max_right _ _).trans_eq
        (show max _ ((best f k y v + seed D f k y) / b) = v y from congrFun eq y))
      linarith [mul_le_mul_of_nonneg_right h pg.le,le_mul_of_one_le_right (nn y) bg]
  let w := sInf U
  have low : 0 ≤ w := le_csInf ⟨z,hz⟩ (fun _ h => h.1)
  have le (x) (hx : x ∈ U) : w ≤ x := csInf_le ⟨0,fun _ h => h.1⟩ hx
  have left : F w ≤ w := le_csInf ⟨z,hz⟩ (fun x hx => (m (le x hx)).trans hx.2)
  have fx : w = F w := le_antisymm (le _ ⟨fun s =>
    div_nonneg (add_nonneg ((low s).trans (le_max_left ..)) (nn s)) pb.le,m left⟩) left
  have hit (y) : ∃ i, pick f k y i w = max (w y) (best f k y w) := by
    rcases le_total (best f k y w) (w y) with h|h
    · exact ⟨none,(max_eq_left h).symm⟩
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => row f k y i w)
    change best f k y w = row f k y i w at hi
    rw [max_eq_right h]
    cases i with
    | none => exact ⟨none,le_antisymm h (hi.trans_le (low y))⟩
    | some a => exact ⟨some a,hi.symm⟩
  choose p hp using hit
  refine ⟨p,w,low,fun s d => le_antisymm ((le z hz s).trans_eq
    (by simp [z,supp s d])) (low s),fun y => ?_⟩
  rw [hp]
  constructor
  · rw [mul_comm,← eq_div_iff pb.ne']
    exact congrFun fx y
  · rintro (_|a)
    · exact le_max_left _ _
    · exact (le_sup' (fun j => row f k y j w) (mem_univ (some a))).trans (le_max_right _ _)

theorem recurring (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) :
    ∃ p, ∃ᶠ b in 𝓝[>] (exp c), ∃ w, Solves D f k b p w := by
  classical
  apply frequently_exists.mp
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with b hb
  change exp c < b at hb
  have bp := (Real.one_le_exp_iff.mpr (DeskRate.nn D f k e)).trans_lt hb
  exact solve D f k pos bp ((DeskThreshold.finite D f k _ pos start bp e).mpr
    ((lt_log_iff_exp_lt ((exp_pos _).trans hb)).mpr hb))

end DeskDiscount
#print axioms DeskDiscount.solve
#print axioms DeskDiscount.recurring
