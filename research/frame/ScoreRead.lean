import ScoreRun
import OldFixed

/- The score is a legal measurement of the actual output. No access
   to the ballot before noise, or to its past, is required. -/
noncomputable section
open Filter Matrix ScoreGate ScoreRun ScoreFaces AgeNoise AgeState AgeTest
open scoped Topology
namespace ScoreRead

def score (s : State) := question both (observe AgeKernel.read) s.2
def reader : Device := classical score

theorem legal : effect reader := by
  apply realize
  intro s
  apply AgeGap.legal
  have a := AgeCoins.valid (chars s.2.1)
  rw [ScoreFaces.length] at a
  exact ⟨by omega,by cases ScoreGate.choose both s.2 <;> decide⟩

theorem prepared : ∃ M : Device, density M := by
  let s := wires.symm (fun _ => false)
  let p (a : State) : ℝ := if a = s then 1 else 0
  have h : coin p := fun i => by by_cases e : i = s <;> simp [p,e,Set.mem_Icc]
  exact ⟨classical p, (realize h).1, by simp [classical,trace,Matrix.diag,p,apply_ite Complex.ofReal]⟩

def reads (h : ℕ → Feed) (b : Bool) (n : ℕ) (a : ℝ) :=
  ∀ M : ℕ → Device, (∀ t, density (M t)) →
    Tendsto (fun t => yes reader ((inputs b n).foldl
      (fun X z => AgeChannel.tick q wires gate z X)
      (AgeStart.history wires gate q t h (M t)))) atTop (𝓝 a)

theorem measured (h : ℕ → Feed) (b : Bool) (n : ℕ) :
    reads h b n (walk b (n+1) (observe AgeKernel.read)) := by
  obtain ⟨p,a,t⟩ := AgeEnd.continuations wires gate (q := q) (by unfold q; norm_num)
    (by unfold q; norm_num) h
  intro M law
  have e : diagLaw reader = score := by funext s; simp [diagLaw,reader,classical]
  have k := t M law (inputs b n) reader
  rw [e] at k
  rw [← simulate b n p a]
  exact k

theorem from_score (n L : ℕ) (time : n+1 = L)
    (gap : 11/1000 < walk true L (observe AgeKernel.read) -
      walk false L (observe AgeKernel.read)) :
    (suffix n).length = L ∧
    ∀ h j : ℕ → Feed, ∃ u v, reads h true n u ∧
      reads j false n v ∧ 11/1000 < u-v := by
  subst L
  exact ⟨by simp [suffix],fun h j =>
    ⟨_,_,measured h true n,measured j false n,gap⟩⟩

theorem separation :
    Fintype.card (AgeLayout.Input 15 0) = 17 ∧
    Fintype.card (AgeLayout.Input 15 0 ⊕ (Fin 15 ⊕ Fin 15)) = 47 ∧
    (let U := AgeNoise.unit gate
     Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
    (∃ M : Device, density M) ∧ effect reader ∧
    (suffix 31999999999).length = 32000000000 ∧
    ∀ h j : ℕ → Feed, ∃ u v, reads h true 31999999999 u ∧
      reads j false 31999999999 v ∧ 11/1000 < u-v := by
  exact ⟨size.1,size.2,AgeNoise.unitary gate,prepared,legal,
    (from_score 31999999999 32000000000 (by decide) ScoreFaces.long_read).1,
    (from_score 31999999999 32000000000 (by decide) ScoreFaces.long_read).2⟩

#print axioms legal
#print axioms prepared
#print axioms measured
#print axioms separation
end ScoreRead
