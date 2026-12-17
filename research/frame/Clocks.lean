import Lean.Util.CollectAxioms
import Schedule
import Lifetime

noncomputable section
open Majority Real Alarm PairTest
namespace Clocks

def scale (p : Prob) := 2*Uniform.K p*log 2

theorem limit {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    {n : ℕ} (hn : 1 < (n:ℝ)) (large : -4*log (2*(1/4:ℝ)) ≤ log n)
    (a : ℕ → Card) {t : ℕ} (room : used a t ≤ n * log 2) (ok : errors p a t ≤ 1/2) :
    (t:ℝ) ≤ max 2 (8*scale p) * n / log n := by
  have k := (Uniform.ranges hp half).2.2.2.2
  have b : 0 ≤ scale p := by unfold scale; positivity
  rcases Nat.eq_zero_or_pos t with h|pos
  · rw [h,Nat.cast_zero]
    exact div_nonneg (mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
      (Nat.cast_nonneg _)) (log_pos hn).le
  apply TwoBudgets.upper (Nat.cast_nonneg _) hn (by norm_num : (0:ℝ) < 1/4) b large
  rw [show 2*(1/4:ℝ)*t = t/2 by ring]
  refine le_trans (Alarm.clock hp half a pos ok) ?_
  have e := mul_le_mul_of_nonneg_left room (show 0 ≤ 2*Uniform.K p by positivity)
  unfold scale at *
  linarith

theorem common {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    {δ : ℝ} (dp : 0 < δ) (target : δ < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ l : ℕ, ∃ odd : Odd l,
        let t := n/l
        c*n/log n ≤ t ∧ used (fun _ => block odd) t ≤ n*log 2 ∧
        errors p (fun _ => block odd) t ≤ 1/2-δ ∧
        1+t*(l-1) ≤ n ∧ Attain.can p n t (1/2+δ)) ∧
      (∀ (a : ℕ → Card) (t : ℕ), used a t ≤ n * log 2 → errors p a t ≤ 1/2-δ →
        (t:ℝ) ≤ C*n/log n) ∧
      ∀ (t : ℕ) (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
        (Λ : CPTPMap (Wire n) Safe), (∀ j, (Φ j).map 1 = 1) →
        1/2 + δ ≤ readout p Φ (Joined.start enc) Λ t → (t:ℝ) ≤ C*n/log n := by
  obtain ⟨c,cp,N,low⟩ := Schedule.both hp half target
  obtain ⟨_,D,_,pd,M,high⟩ := Lifetime.order p hp half dp target
  obtain ⟨L,hl⟩ := exists_nat_gt (max 1 (exp (-4*log (2*(1/4:ℝ)))))
  let B := max 2 (8*scale p)
  refine ⟨c,max D B,cp,pd.trans_le (le_max_left _ _),max (max N M) L,?_⟩
  intro n hn
  obtain ⟨i,j⟩ := max_le_iff.mp hn
  obtain ⟨u,v⟩ := max_le_iff.mp i
  obtain ⟨np,k⟩ := max_lt_iff.mp (hl.trans_le (Nat.cast_le.mpr j))
  have e : -4*log (2*(1/4:ℝ)) ≤ log n := by
    rw [← exp_le_exp,exp_log (show 0 < (n:ℝ) by linarith)]
    exact k.le
  have enlarge (b : ℝ) (le : b ≤ max D B) : b*n/log n ≤ max D B*n/log n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)) (log_pos np).le
  refine ⟨low n u,?_,?_⟩
  · intro a t room ok
    exact (limit hp half np e a room (show errors p a t ≤ 1/2 by linarith)).trans
      (enlarge B (le_max_right _ _))
  · intro t enc Φ Λ h z
    exact ((high n v).2 t enc Φ Λ h z).trans (enlarge D (le_max_left _ _))
#print axioms limit
#print axioms common
end Clocks

-- Trace each ceiling separately. A single use in a combined theorem
-- would not show whether the other application still used the law.
open Lean in
run_cmd do
  let env ← getEnv
  for (result, dependencies) in [
      (``Clocks.common, [``Schedule.both, ``Clocks.limit, ``Lifetime.order]),
      (``Clocks.limit, [``Alarm.clock]),
      (``Alarm.clock, [``TwoBudgets.logarithmic]),
      (``Lifetime.order, [``Charge.upper]),
      (``Charge.upper, [``Joined.upper]),
      (``Joined.upper, [``Joined.ceiling]),
      (``Joined.ceiling, [``TwoBudgets.logarithmic])] do
    let (_, proof) := ((CollectAxioms.collect result).run env).run {}
    for dep in dependencies do
      unless proof.visited.contains dep do
        throwError "missing application of {dep} in {result}"
