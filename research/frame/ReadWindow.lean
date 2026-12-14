import ReadStretch
import BackwardsRead

/- Charge each delivery by how far it is from the end of its own block.
   The discount may change with both the time and the age. -/
noncomputable section
open Real Finset WireNoise SignalChain SignalSize SignalDelivery PortHistory
  ReservoirLimit ReadAllowance ReadPair ReadBlock ReadStretch
namespace ReadWindow
variable {n : ℕ}

def bill (q ε p b : ℝ) (t : ℕ) (c : ℕ → ℕ → ℝ) (j : ℕ) :=
  (∑ i ∈ range (t+1), c (j*(t+1)+i) (t-i)) +
    last q p t * extra ε (budget (theta q) b)

theorem segment {q ε p b : ℝ} (lo : 0 < q) (hi : q < 1)
    (hp : 0 < p) (cap : p < 1-q^2) (ep : 0 < ε)
    {P : ℕ → Table n → Table n} {T : ℕ} (d : ∀ i < T, Delivery (P i) b)
    {X : Table n} (x : ready X (budget (theta q) b))
    (live : ε ≤ amt (trajectory n q P X T))
    {c : ℕ → ℕ → ℝ} (f : ∀ i < T, ∀ s, Pays (P i) (exponent q p s) (c i s))
    {t j : ℕ} (room : (j+1)*(t+1) ≤ T) :
    charge ε p * exp (-bill q ε p b t c j) ≤
      amt (trajectory n q P X (j*(t+1))) - amt (trajectory n q P X ((j+1)*(t+1))) := by
  rw [Nat.succ_mul] at room ⊢
  have ok : ∀ i ≤ t, j*(t+1)+i < T := by intros; omega
  have h : j*(t+1) ≤ T := by omega
  obtain ⟨a,m,_,s⟩ := every lo hi d x _ h
  have step := ReadBlock.loss lo hi hp cap ep (fun i => P (j*(t+1)+i))
    (fun i => c (j*(t+1)+i) (t-i)) t
    (fun i u => ⟨b,d _ (ok i u)⟩) (fun i u => f _ (ok i u) _) a m
    (live.trans (earlier lo hi d x h le_rfl)) s
  rw [ReadStretch.split] at step
  exact step

theorem total {q ε p b : ℝ} (lo : 0 < q) (hi : q < 1)
    (hp : 0 < p) (cap : p < 1-q^2) (ep : 0 < ε)
    {P : ℕ → Table n → Table n} {T : ℕ} (d : ∀ i < T, Delivery (P i) b)
    {X : Table n} (x : ready X (budget (theta q) b))
    (live : ε ≤ amt (trajectory n q P X T))
    {c : ℕ → ℕ → ℝ} (f : ∀ i < T, ∀ s, Pays (P i) (exponent q p s) (c i s))
    {t J : ℕ} (pos : 0 < J) (room : J*(t+1) ≤ T) :
    J * log (charge ε p * J) ≤ ∑ j ∈ range J, bill q ε p b t c j :=
  BackwardsRead.blocks J pos (fun j => amt (trajectory n q P X (j*(t+1)))) _
    (by unfold ReadBlock.charge; positivity) (by simpa using x.2.2.1)
    (ep.le.trans (live.trans (earlier lo hi d x room le_rfl)))
    (fun j h => segment lo hi hp cap ep d x live f ((Nat.mul_le_mul_right _ h).trans room))

end ReadWindow
#print axioms ReadWindow.segment
#print axioms ReadWindow.total
