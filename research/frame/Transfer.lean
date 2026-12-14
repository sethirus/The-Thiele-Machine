import Uniform
import Charge

/- Apply the reverse comparison and the cut to one actual transition,
   before using any capacity bound for the whole run. -/
noncomputable section
open scoped ComplexOrder
open SealedMemory PairTest Joined Real
namespace Transfer
variable {n : ℕ}

theorem spill {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    {δ : ℝ} (dp : 0 < δ)
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (enc : CPTPMap Safe (Wire n))
    (Λ : CPTPMap (Wire n) Safe) {j t : ℕ} (before : j < t)
    (endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ t) :
    A δ (Uniform.K p) * exp (-B δ (Uniform.K p) * coherence (run p Φ (start enc) j)) ≤
      mass p Φ (start enc) j - mass p Φ (start enc) (j+1) :=
  payment Φ enc Λ (Uniform.one hp half _) (Charge.paid dp) dp
    (Uniform.ranges hp half).2.2.2.2.le before endtest
#print axioms spill
end Transfer
