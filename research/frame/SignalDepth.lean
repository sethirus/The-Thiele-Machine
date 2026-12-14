import SignalWindow
import SuffixRate

/- Separate the number of earlier wires k from the size n+1 of the
   box. Even n and the whole schedule can depend on the trial length. -/
noncomputable section
open Real Finset SignalEcho SignalChain SignalSize SignalDelivery WireNoise
  PortHistory ReservoirLimit
namespace SignalDepth

def allowance (q : ℝ) := theta q * log 2 / (1 - theta q)
def price (q ε p : ℝ) := SignalStep.charge ε p ((1-other q p)/other q p)

def separates (q ε : ℝ) (k T : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (X Y : ℕ → Table n) (D : ℕ → Table n → Table n),
    History n q (k * log 2) X ∧ History n q (k * log 2) Y ∧
    (∀ i < T, Delivery (D i) (w i * log 2)) ∧
    ε < amt (trajectory n q D (SignalEcho.half (X 0) - SignalEcho.half (Y 0)) T)

theorem uneven {q ε p : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (hp : 0 < p) (cap : p < 1-q^2) {k T : ℕ} (t : 0 < T) {w : ℕ → ℕ}
    (h : separates q ε k T w) :
    T * log (price q ε p * T) ≤ rate q p *
      (((∑ i ∈ range T, w i : ℕ) : ℝ) * log 2 + allowance q * k + -(2 * log ε)) := by
  obtain ⟨n,X,Y,D,x,y,d,f⟩ := h
  let s (i : ℕ) := -((∑ j ∈ range i, w j : ℕ) : ℝ) * log 2
  have tick (i : ℕ) : s i - s (i+1) = w i * log 2 := by
    simp only [s,sum_range_succ,Nat.cast_add]
    ring
  have a := SignalWindow.ceiling t lo hi hp cap (by positivity) ep x y D s
    (fun i l => by rw [tick]; exact d i l) f
  unfold price
  apply a.trans_eq
  simp only [s,sum_range_zero,Nat.cast_zero,budget,allowance]
  ring

-- W is any proposed lower bound. The witnesses need not be simultaneous.
def depth (q ε : ℝ) (k W : ℕ) : Prop :=
  ∀ T : ℕ, 0 < T → T < W → ∃ w, (∑ i ∈ range T, w i) ≤ k*T ∧ separates q ε k T w

theorem trial {q ε p : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (hp : 0 < p) (cap : p < 1-q^2) {k W T : ℕ} (h : depth q ε k W)
    (t : 0 < T) (lt : T < W) :
    T * log (price q ε p * T) ≤ rate q p *
      (k*T*log 2 + allowance q * k + -(2 * log ε)) := by
  obtain ⟨w,b,f⟩ := h T t lt
  have ht := (admissible lo hi hp cap).1
  have r : 0 ≤ rate q p := by
    unfold rate
    exact div_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  have m : ((∑ i ∈ range T, w i : ℕ) : ℝ) ≤ k*(T : ℝ) := by exact_mod_cast b
  exact (uneven lo hi ep hp cap t f).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right m (by positivity)) _) _) r)

theorem uniform {q ε c : ℝ} (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (e : ε < 1)
    (above : q^2*(1+q^2)/(1-q^2)^2 < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ W : ℕ, 0 < W → depth q ε k W →
      log W / log 2 / k ≤ c := by
  have eq : rate q 0 = q^2*(1+q^2)/(1-q^2)^2 := by
    have a : 0 < 1-q^2 := by nlinarith
    unfold rate theta
    rw [sub_zero, show 1 - 2*q^2/(1+q^2) = (1-q^2)/(1+q^2) by field_simp; ring]
    field_simp
  have valid (p : ℝ) (hp : 0 < p) (cap : p < 1-q^2) :
      0 < price q ε p ∧ 0 ≤ allowance q ∧ 0 ≤ -(2 * log ε) := by
    have a := (admissible lo hi hp cap).1
    refine ⟨by unfold price SignalStep.charge; positivity, ?_, by linarith [log_neg ep e]⟩
    exact div_nonneg (mul_nonneg (by unfold theta; positivity) (by positivity)) (by linarith)
  obtain ⟨K,b⟩ := SuffixRate.uniform lo hi (eq.trans_lt above)
    (price q ε) (fun _ => allowance q) (fun _ => -(2 * log ε)) valid
  exact ⟨K,fun k hk W hw h => b k hk W hw (fun _ t l _ hp cap => trial lo hi ep hp cap h t l)⟩

end SignalDepth
#print axioms SignalDepth.uneven
#print axioms SignalDepth.trial
#print axioms SignalDepth.uniform
