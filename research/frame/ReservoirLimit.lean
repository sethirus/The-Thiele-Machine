import TwoBudgets

/- Scalar part of RESERVOIR-LIMIT. The hypotheses in 'ceiling' are
   one-step smoothing and one-step loss. This does not certify the
   matrix inequalities from which they must be derived. -/
noncomputable section
open Real
namespace ReservoirLimit

def reserve (h supply : ℕ → ℝ) (t : ℝ) (i : ℕ) :=
  (h i + supply i)/(1-t)

theorem charge {t : ℝ} (ht : t < 1) (h supply : ℕ → ℝ) (i : ℕ)
    (smooth : h (i+1) ≤ t * (h i + (supply i - supply (i+1)))) :
    h i + (supply i - supply (i+1)) ≤
      reserve h supply t i - reserve h supply t (i+1) := by
  unfold reserve
  rw [← sub_div, le_div_iff₀ (by linarith : 0 < 1-t)]
  linarith

theorem ceiling {T : ℕ} (pos : 0 < T) (dist h supply : ℕ → ℝ)
    {A B t : ℝ} (a : 0 < A) (b : 0 ≤ B) (ht : t < 1)
    (start : dist 0 ≤ 1) (finish : 0 ≤ dist T)
    (smooth : ∀ i < T, h (i+1) ≤ t * (h i + (supply i - supply (i+1))))
    (loss : ∀ i < T, A * exp (-B * (h i + (supply i - supply (i+1)))) ≤
        dist i - dist (i+1)) :
    T * log (A*T) ≤ B/(1-t) * ((supply 0 - supply T) + h 0 - h T) := by
  have z := TwoBudgets.logarithmic T pos (fun i => dist i/2)
    (reserve h supply t) (A/2) B (by positivity) (by dsimp; linarith)
  have l : ∀ i < T, A/2 * exp (-B * (reserve h supply t i -
      reserve h supply t (i+1))) ≤ dist i/2 - dist (i+1)/2 := by
    intro i hi
    have e := exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (charge ht h supply i (smooth i hi)) (neg_nonpos.mpr b))
    linarith [mul_le_mul_of_nonneg_left e a.le, loss i hi]
  specialize z l
  rw [show 2 * (A/2) = A by ring] at z
  refine z.trans_eq ?_
  unfold reserve
  ring

def theta (q : ℝ) := 2*q^2/(1+q^2)
def other (q p : ℝ) := 1-q^2/(1-p)
def rate (q p : ℝ) := q^2/(1-p-q^2) / (1-theta q)
def old (q : ℝ) := q*(1+q^2)/((1-q)*(1-q^2))

theorem admissible {p q : ℝ} (lo : 0 < q) (_hi : q < 1)
    (pos : 0 < p) (cap : p < 1-q^2) :
    theta q < 1 ∧ p < 1 ∧ 0 < other q p ∧ other q p < 1 ∧
    q^2 = (1-p)*(1-other q p) ∧
    rate q p = ((1-other q p)/other q p)/(1-theta q) := by
  have pp : 0 < 1-p := by nlinarith
  have d : 0 < 1-p-q^2 := by linarith
  unfold other rate
  refine ⟨?_, by linarith, ?_, ?_, ?_, ?_⟩
  · unfold theta
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [sub_pos, div_lt_iff₀ pp]
    linarith
  · exact sub_lt_self _ (by positivity)
  · field_simp
    ring
  · congr 1
    rw [sub_sub_cancel]
    rw [show 1 - q^2/(1-p) = (1-p-q^2)/(1-p) by field_simp]
    field_simp

theorem sharper {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    rate q 0 = old q * (q/(1+q)) ∧ rate q 0 < old q/2 := by
  have t : 0 < 1-q := by linarith
  have a : 0 < 1-q^2 := by nlinarith
  have b : 0 < 1+q := by positivity
  have eq : rate q 0 = old q * (q/(1+q)) := by
    unfold rate theta old
    rw [sub_zero, show 1 - 2*q^2/(1+q^2) = (1-q^2)/(1+q^2) by field_simp; ring]
    field_simp
    ring
  refine ⟨eq, ?_⟩
  rw [eq, div_eq_mul_one_div (old q) 2]
  apply mul_lt_mul_of_pos_left _ (by unfold old; positivity)
  rw [div_lt_iff₀ b]
  linarith

#print axioms charge
#print axioms ceiling
#print axioms admissible
#print axioms sharper
end ReservoirLimit

namespace ReservoirLimit

theorem continuous {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    ContinuousAt (rate q) 0 := by
  unfold rate
  have ne : 1 - (0:ℝ) - q^2 ≠ 0 := by nlinarith
  have arg : ContinuousAt (fun p : ℝ => 1-p-q^2) 0 := by fun_prop
  exact (continuousAt_const.div arg ne).div_const _

theorem finite :
    theta (1/2) = 2/5 ∧ rate (1/2) (1/16) = 20/33 ∧ old (1/2) = 5/3 ∧
    (2+16+2*(4/11)*3+(20/33)*(64 + (128/3+4)/(2^59)) : ℝ) < 59 := by
  norm_num [theta, rate, old]

#print axioms continuous
#print axioms finite
end ReservoirLimit
