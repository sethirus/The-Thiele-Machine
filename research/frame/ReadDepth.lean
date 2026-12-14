import ReadWindow
import BlockRate

/- The coefficient for old deliveries vanishes as the block grows.
   One choice of block and power works for every memory size. -/
noncomputable section
open Real Finset WireNoise SignalChain SignalSize SignalDelivery PortHistory
  ReservoirLimit ReadAllowance ReadPair ReadBlock ReadStretch ReadWindow BlockRate
namespace ReadDepth

def old (q : ℝ) := theta q / (1-theta q)
def boundary (q ε p : ℝ) (l : ℕ) := weight (q^2) p (l-1) * (-2 * log (ε/2))
def full (q p : ℝ) (k : ℕ) (_i s : ℕ) := last q p s * (k * log 2)

theorem sum {q p : ℝ} (lo : 0 < q) (hi : q < 1) (hp : 0 < p) (cap : p < 1-q^2)
    (ε : ℝ) (k t j : ℕ) :
    bill q ε p (k * log 2) t (full q p k) j =
      k * slope (q^2) p (old q) (t+1) * log 2 + boundary q ε p (t+1) := by
  have e (i : ℕ) : last q p i = weight (q^2) p i := (rangePower lo hi hp cap i).2.2
  have r := sum_range_reflect (weight (q^2) p) (t+1)
  simp only [Nat.add_sub_cancel] at r
  simp only [bill,full,e,← sum_mul,r,BlockRate.slope,boundary,Nat.add_sub_cancel,extra,budget,old]
  ring

variable {n : ℕ} {q ε : ℝ} {k T : ℕ}

def admitted (k : ℕ) (P : Table n → Table n) :=
  Delivery P (k * log 2) ∧ ∀ r : ℝ, 0 < r → r < 1 → Pays P r ((1-r)/r * (k * log 2))

theorem trialBound (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    {P : ℕ → Table n → Table n} (d : ∀ i < T, admitted k (P i))
    {X : Table n} (x : ready X (budget (theta q) (k * log 2)))
    (live : ε ≤ amt (trajectory n q P X T)) :
    trial (q^2) (old q) (fun p l => (boundary q ε p l - log ε) / log 2 + 1/p) k (T+1) := by
  apply counted ep
  intro l lp p hp cap
  obtain _|t := l
  · omega
  let J := T/(t+1)
  have room : J*(t+1) ≤ T := Nat.div_mul_le_self _ _
  have tail : T+1 ≤ (J+1)*(t+1) := by
    rw [Nat.succ_mul, mul_comm J]
    unfold J
    have := Nat.div_add_mod T (t+1)
    have := Nat.mod_lt T lp
    omega
  have a := fun i l => (d i l).1
  have f : ∀ i < T, ∀ s, Pays (P i) (exponent q p s) (full q p k i s) := by
    intro i h s
    have u := rangePower lo hi hp cap s
    intro A ha
    exact (d i h).2 _ u.1 u.2.1 ha
  refine ⟨J,fun j => amt (trajectory n q P X (j*(t+1))),
    bill q ε p (k * log 2) t (full q p k),tail,by simpa using x.2.2.1,
    ep.le.trans (live.trans (earlier lo hi a x room le_rfl)),?_,?_⟩
  · intro j h
    exact segment lo hi hp cap ep a x live f ((Nat.mul_le_mul_right _ h).trans room)
  · simp only [sum lo hi hp cap, sum_const, card_range, nsmul_eq_mul, le_refl]

theorem uniformBound (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) {c : ℝ}
    (target : (∑' j, AgeSeries.term (q^2) j) < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ (n T : ℕ) (P : ℕ → Table n → Table n),
      (∀ i < T, admitted k (P i)) → ∀ X : Table n,
      ready X (budget (theta q) (k * log 2)) → ε ≤ amt (trajectory n q P X T) →
      log ((T+1:ℕ):ℝ) / log 2 / k ≤ c := by
  obtain ⟨K,H⟩ := uniform (by positivity : 0 < q^2) (by nlinarith) (old q)
    (fun p l => (boundary q ε p l - log ε) / log 2 + 1/p) target
  exact ⟨K,fun k u _ T _ d _ x live => H k u (T+1) (by omega) (trialBound lo hi ep d x live)⟩

end ReadDepth
#print axioms ReadDepth.sum
#print axioms ReadDepth.trialBound
#print axioms ReadDepth.uniformBound
