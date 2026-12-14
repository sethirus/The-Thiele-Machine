import SignChain

/- One account for all mornings. Corrections for normalization are
   charged against lost distance, so their sum is bounded by M. -/
noncomputable section
open Real Finset WireNoise SignalSize SignRecovery SignPort SignDay SignChain
  ReadBlock SignedReserve
namespace SignRun
variable {n : ℕ}

def fee (q : ℝ) := 1/(2*q^2)
def extraCost (q ε c H : ℝ) := (H/ε+c+fee q+(q^2)⁻¹)/ε

theorem finite {q p ε : ℝ} (lo : 0 < q) (hi : q < 1) (hp : 0 < p)
    (cap : p < 1-q^2) (ep : 0 < ε) {T : ℕ} (pos : 0 < T)
    {P : ℕ → Table n → Table n} {w : ℕ → ℕ} (D : ∀ i < T, port (w i) (P i))
    {X : ℕ → Table n} (path : ∀ i < T, X (i+1) = noise n q (P i (X i)))
    {d : ℕ → ℝ} (live : ∀ i ≤ T, ε ≤ d i) (value : ∀ i ≤ T, amt (X i) = 2*d i)
    {s : ℝ} (start : records (X 0) (d 0) s) (dd : d 0 ≤ 1)
    {c H : ℝ} (paid : ∀ i < T, w i * log 2 ≤ c)
    (init : d 0*s ≤ H) (room : q^2*(H+c)+1 ≤ H) :
    ∃ h : ℕ → ℝ, h 0 = s ∧ (∀ i ≤ T, records (X i) (d i) (h i)) ∧
      T * log (charge ε p*T) ≤ last q p 0/(1-q^2) *
        ((∑ i ∈ range T, w i*log 2) + T*fee q + extraCost q ε c H*(d 0-d T) + s - h T) := by
  obtain ⟨h,b,r,l⟩ := chain lo hi hp cap ep D path live value start
  have a := sq_pos_of_pos lo
  have step (i) (j : i ≤ T) : d i ≤ 1 ∧ d i*h i ≤ H := by
    induction i with
    | zero => exact ⟨dd,by rw [b];exact init⟩
    | succ i ih =>
      obtain ⟨v,u⟩ := ih (by omega)
      obtain ⟨dc,sm,_⟩ := l i j
      exact ⟨dc.trans v,SignedReserve.uniform a.le v (by positivity : 0 ≤ (w i:ℝ)*log 2)
        ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (paid i j)) a.le) le_rfl).trans room)
        u sm⟩
  let budget (i : ℕ) := -(∑ j ∈ range i, w j * log 2)
  have cost (i : ℕ) : budget i - budget (i+1) = w i * log 2 := by
    unfold budget;rw [sum_range_succ];ring
  have maxh (i) (j : i ≤ T) : h i ≤ H/ε := by
    rw [le_div_iff₀ ep,mul_comm]
    exact (mul_le_mul_of_nonneg_right (live i j) (recordNonneg (r i j))).trans (step i j).2
  have small (i) (j : i < T) :
      h i + (budget i-budget (i+1)) + fee q + (q^2)⁻¹ ≤ extraCost q ε c H*d (i+1) := by
    have pn : 0 ≤ c := (by positivity : 0 ≤ (w i:ℝ)*log 2).trans (paid i j)
    have hn := (mul_nonneg (ep.trans_le (live 0 (by omega))).le (recordNonneg start)).trans init
    have mn : 0 ≤ extraCost q ε c H := by unfold extraCost fee;positivity
    rw [cost]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (live (i+1) j) mn)
    rw [extraCost,div_mul_cancel₀ _ ep.ne']
    linarith only [paid i j,maxh i (by omega)]
  obtain ⟨a₀,a₁,_⟩ := ReadPair.rangePower lo hi hp cap 0
  have endp := ep.trans_le (live T le_rfl)
  have z := SignedReserve.limit pos d h budget a (by nlinarith)
    (by unfold charge; positivity : 0 < charge ε p)
    (div_nonneg (sub_nonneg.mpr a₁.le) a₀.le) dd endp.le
    (fun i j => ⟨ep.trans_le (live _ j),(l i j).1⟩) small
    (fun i j => by rw [cost];exact (l i j).2.2.1)
    (fun i j => by rw [cost];exact (l i j).2.2.2)
  refine ⟨h,b,r,?_⟩
  simpa only [budget,range_zero,sum_empty,neg_zero,zero_sub,neg_neg,b,last] using z

end SignRun
#print axioms SignRun.finite
