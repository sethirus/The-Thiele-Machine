import WidthLaw

/- Minimum positive widths. The placeholder at an infeasible horizon
   is never used in either limit. -/
noncomputable section
open Filter Real Majority WidthLaw FairWidth
open scoped Topology
namespace WidthLimit

def least (P : ℕ → ℕ → Prop) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, 0 < n ∧ P t n then Nat.find h else 0

theorem attained {P : ℕ → ℕ → Prop} {l t : ℕ} (pos : 0 < l) (ok : P t l) :
    0 < least P t ∧ P t (least P t) ∧ least P t ≤ l := by
  classical
  have h : ∃ n, 0 < n ∧ P t n := ⟨l,pos,ok⟩
  rw [least,dif_pos h]
  exact ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,Nat.find_min' h ⟨pos,ok⟩⟩

theorem leading {p : Prob} {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (target : δ < 1/2) (P : ℕ → ℕ → Prop)
    (which : P = bell p δ ∨ P = pair p δ) :
    Tendsto (fun t => (least P t:ℝ) / center p t) atTop (𝓝 1) := by
  obtain ⟨bp,bl⟩ := base_range hp half
  have pos : 0 < price p := neg_pos.mpr (log_neg bp bl)
  have inf : Tendsto (center p) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const pos
  have roots : Tendsto (fun t => √(center p t/δ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (inf.atTop_div_const dp)
  let A := 2*drift p/(δ*price p)
  let B := max 0 (log ((1/2-δ)/(δ/2))) / price p
  let C := 2 - log (1/2-δ)/price p
  have lo : Tendsto (fun t => 1 - A/√(center p t/δ) - B/center p t) atTop (𝓝 1) := by
    have l := (tendsto_const_nhds (x := (1:ℝ))).sub (roots.const_div_atTop A)
    simpa using l.sub (inf.const_div_atTop B)
  have hi : Tendsto (fun t => 1 + C/center p t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (inf.const_div_atTop C)
  have both : ∀ᶠ t in atTop,
      1 - A/√(center p t/δ) - B/center p t ≤ (least P t:ℝ)/center p t ∧
      (least P t:ℝ)/center p t ≤ 1+C/center p t := by
    filter_upwards [eventually_gt_atTop 0, inf.eventually (eventually_gt_atTop 0)]
      with t tp cp
    obtain ⟨l,o,h,b,_,q⟩ := together hp half dp target tp
    have ok : P t l := by rcases which with rfl|rfl <;> assumption
    obtain ⟨np,now,upper⟩ := attained o.pos ok
    have e : bell p δ t (least P t) ∨ pair p δ t (least P t) := by
      rcases which with rfl|rfl
      · exact Or.inl now
      · exact Or.inr now
    have f := lower hp half dp target np tp e
    have rp : 0 < √(center p t/δ) := by positivity
    constructor
    · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right f cp.le)
      have sq : center p t = √(center p t/δ)^2 * δ := by
        rw [sq_sqrt (by positivity),div_mul_cancel₀ _ dp.ne']
      unfold floorWidth A B
      field_simp
      linear_combination -2 * drift p * sq
    · rw [div_le_iff₀ cp,add_mul,div_mul_cancel₀ _ cp.ne']
      unfold C
      have e : (least P t:ℝ) ≤ l := by exact_mod_cast upper
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (both.mono fun _ h => h.1)
    (both.mono fun _ h => h.2)

#print axioms attained
#print axioms leading
end WidthLimit
