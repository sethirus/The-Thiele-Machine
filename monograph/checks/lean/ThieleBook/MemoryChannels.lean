import ThieleBook.PhaseKraus
import QuantumInfo.Finite.CPTPMap

noncomputable section
open scoped BigOperators Matrix

namespace QuantumMemory
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A density whose equal diagonal weights name precisely the same record. -/
private def totalLabel (l : A → ℕ) : ℝ := ∑ i, ((l i : ℝ)+1)
private theorem total_pos [Nonempty A] (l : A → ℕ) : 0 < totalLabel l :=
  Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty

def labels [Nonempty A] (l : A → ℕ) : ProbDistribution A :=
  ProbDistribution.mk' (fun i => ((l i : ℝ)+1) / totalLabel l)
    (fun _ => div_nonneg (by positivity) (total_pos l).le) (by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (total_pos l).ne')

theorem labels_eq [Nonempty A] (l : A → ℕ) (i j : A) : labels l i = labels l j ↔ l i=l j := by
  constructor
  · intro h
    have a := congrArg (fun x : Prob => (x : ℝ)) h
    change ((l i:ℝ)+1) / totalLabel l = ((l j:ℝ)+1) / totalLabel l at a
    have eq := (div_left_inj' (total_pos l).ne').mp a
    exact_mod_cast add_right_cancel eq
  · intro e
    apply Subtype.ext
    change ((l i:ℝ)+1)/_ = ((l j:ℝ)+1)/_
    rw [e]

def phase (p : Prob) (b : A → Bool) : CPTPMap A A :=
  CPTPMap.of_kraus_CPTPMap (PhaseKraus.kraus p b) (PhaseKraus.complete p b)

theorem phase_entries (p : Prob) (b : A → Bool) (ρ : MState A) (i j : A) :
    (phase p b ρ).m i j =
      (if b i=b j then 1 else ((1-2*(p:ℝ):ℝ):ℂ)) * ρ.m i j := by
  change (MatrixMap.of_kraus (PhaseKraus.kraus p b) (PhaseKraus.kraus p b) ρ.m) i j = _
  simpa only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk] using
    PhaseKraus.entries p b ρ.m i j

end QuantumMemory

/-- info: 'QuantumMemory.phase_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.phase_entries

/-- info: 'QuantumMemory.labels_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantumMemory.labels_eq
