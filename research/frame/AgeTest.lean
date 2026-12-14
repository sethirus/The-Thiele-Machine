import AgeStart

/- Give the final observer all wires. The two sets of possible gaps
   agree, including randomized questions about the outgoing wires. -/
noncomputable section
open Matrix Finset Filter AgeNoise AgeState
open scoped ComplexOrder Topology
namespace AgeTest
variable {S : Type} [DecidableEq S] [Fintype S]
def effect (E : Matrix S S ℂ) := E.PosSemidef ∧ (1 - E).PosSemidef
def coin (f : S → ℝ) := ∀ i, f i ∈ Set.Icc (0:ℝ) 1
def yes (E M : Matrix S S ℂ) := (E * M).trace.re
def expectation (p f : S → ℝ) := ∑ i, p i * f i

omit [Fintype S] in
theorem limits {E : Matrix S S ℂ} (h : effect E) : coin (diagLaw E) := by
  intro i
  have u := (Complex.nonneg_iff.mp (h.2.diag_nonneg (i := i))).1
  simp only [sub_apply,one_apply_eq,Complex.sub_re,Complex.one_re] at u
  exact ⟨(Complex.nonneg_iff.mp h.1.diag_nonneg).1,sub_nonneg.mp u⟩

omit [Fintype S] in
theorem realize {f : S → ℝ} (h : coin f) : effect (classical f) := by
  have e : (1 : Matrix S S ℂ)-classical f = classical (fun i => 1-f i) := by
    ext i j
    by_cases t : i=j <;> simp [classical,t]
  unfold effect
  rw [e]
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i => by simpa using (h i).1
  · exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i).2,rfl⟩

theorem observable (p : S → ℝ) (E : Matrix S S ℂ) :
    yes E (classical p) = expectation p (diagLaw E) := by
  simp [yes,expectation,trace,Matrix.diag,classical,diagLaw,mul_comm]

theorem gap (p v : S → ℝ) (ε : ℝ) :
    (∀ E, effect E → |yes E (classical p)-yes E (classical v)| ≤ ε) ↔
    ∀ f, coin f → |expectation p f-expectation v f| ≤ ε := by
  simp only [observable]
  constructor
  · intro h f e
    have a : diagLaw (classical f) = f := by funext i; simp [diagLaw,classical]
    simpa only [a] using h (classical f) (realize e)
  · exact fun h E e => h _ (limits e)

theorem read_limit {M : ℕ → Matrix S S ℂ} {p : S → ℝ}
    (h : ∀ a b, Tendsto (fun n => M n a b) atTop (𝓝 (classical p a b)))
    (E : Matrix S S ℂ) :
    Tendsto (fun n => yes E (M n)) atTop (𝓝 (expectation p (diagLaw E))) := by
  rw [← observable]
  apply Complex.continuous_re.continuousAt.tendsto.comp
  exact tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ fun j _ =>
    (h j i).const_mul (E i j))

#print axioms limits
#print axioms observable
#print axioms gap
end AgeTest
