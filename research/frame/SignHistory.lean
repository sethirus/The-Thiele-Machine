import SignRun
import SignEcho

/- For each separating pair take the difference of two actual runs.
   Only the final reader has to exceed the requested tolerance. -/
noncomputable section
open Matrix Real Finset WireNoise SignalSize SignRecovery SignPort SignEcho
  SignRun SignalDelivery SignalChain ReadBlock PortHistory
open scoped MatrixOrder ComplexOrder
namespace SignHistory
variable {n k T : ℕ} {q p ε : ℝ}

def persists (q ε : ℝ) (k T : ℕ) :=
  ∃ (n : ℕ) (X Y : ℕ → Table n) (P : ℕ → Table n → Table n) (w : ℕ → ℕ),
    Past q k X ∧ Past q k Y ∧ (∀ i < T, port (w i) (P i)) ∧ (∀ i < T, w i ≤ k) ∧
    ε < amt (trajectory n q P (X 0) T - trajectory n q P (Y 0) T)/2

theorem backwards (lo : 0 < q) (hi : q < 1)
    {P : ℕ → Table n → Table n} {w : ℕ → ℕ} (D : ∀ i < T, port (w i) (P i))
    {X : ℕ → Table n} (path : ∀ i < T, X (i+1) = noise n q (P i (X i)))
    (herm : (X 0).IsHermitian) (tr : avg (X 0) = 0)
    (i j : ℕ) (l : i ≤ j) (u : j ≤ T) : amt (X j) ≤ amt (X i) := by
  have all (s : ℕ) (h : s ≤ T) : (X s).IsHermitian ∧ avg (X s) = 0 := by
    induction s with
    | zero => exact ⟨herm,tr⟩
    | succ s ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨v,t,_⟩ := contract (D s h).1.1 a b
      rw [path s h]
      refine ⟨?_,(SignalSigns.same (actual n) q _).trans t⟩
      obtain ⟨A,B,p,r,e,_⟩ := SignalSigns.signs v t
      rw [e,SignError.sub]
      exact (WashLimits.positive (actual n) p lo.le hi.le).isHermitian.sub
        (WashLimits.positive (actual n) r lo.le hi.le).isHermitian
  induction j,l using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    obtain ⟨a,b⟩ := all j (by omega)
    obtain ⟨v,t,e⟩ := contract (D j u).1.1 a b
    rw [path j u]
    exact (SignalRun.contract n v t lo.le hi.le).trans (e.trans (ih (by omega)))

def initialCap (q c : ℝ) := (q^2*c+1)/(1-q^2)

theorem run (lo : 0 < q) (hi : q < 1) (hp : 0 < p) (cap : p < 1-q^2)
    (ep : 0 < ε) (pos : 0 < T) (sep : persists q ε k T)
    {c H : ℝ} (cost : k*log 2 ≤ c) (large : initialCap q c ≤ H) :
    T * log (charge ε p*T) ≤ last q p 0/(1-q^2) *
      (T*(k*log 2) + T*fee q + extraCost q ε c H + H/ε) := by
  obtain ⟨n,X,Y,P,w,x,y,D,sz,endp⟩ := sep
  let Z (i) := trajectory n q P (X 0) i - trajectory n q P (Y 0) i
  let d (i) := amt (Z i)/2
  have path (i) (j : i < T) : Z (i+1) = noise n q (P i (Z i)) := by
    simp only [Z,trajectory,(D i j).1.1.sub,SignError.sub]
  have tr : avg (X 0-Y 0) = 0 := by
    rw [avg,ShiftedGain.rightSub,sub_div]
    exact sub_eq_zero.mpr ((x.prepared 0).2.trans (y.prepared 0).2.symm)
  have l (i) (j : i ≤ T) : ε ≤ d i :=
    endp.le.trans (div_le_div_of_nonneg_right (backwards lo hi D path
      ((x.prepared 0).1.isHermitian.sub (y.prepared 0).1.isHermitian) tr i T j le_rfl) (by norm_num))
  have val (i) (_ : i ≤ T) : amt (Z i) = 2*d i := by unfold d;ring
  have one : d 0 ≤ 1 := by
    have z := difference (x.prepared 0).1 (y.prepared 0).1 tr
    rw [(x.prepared 0).2] at z
    change amt (X 0-Y 0)/2 ≤ 1
    linarith
  have pd := ep.trans_le (l 0 (by omega))
  obtain ⟨s,f,h⟩ := initial lo hi x y pd (val 0 (by omega))
  have a : 0 < 1-q^2 := by nlinarith
  have room := (div_le_iff₀ a).mp large
  have pc : 0 ≤ c := (by positivity : 0 ≤ (k:ℝ)*log 2).trans cost
  have ph : 0 ≤ H := le_trans (div_nonneg (by positivity) a.le) large
  have start : d 0*s ≤ H := by
    apply h.trans
    rw [budget,← le_sub_iff_add_le,div_le_iff₀ a]
    nlinarith only [room,mul_le_mul_of_nonneg_left cost (sq_nonneg q),sq_nonneg q]
  have hw (i) (j : i < T) : w i*log 2 ≤ k*log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast sz i j) (by positivity)
  obtain ⟨r,_,v,z⟩ := SignRun.finite lo hi hp cap ep pos D path l val
    (show records (Z 0) (d 0) s from f) one (fun i j => (hw i j).trans cost) start (by linarith only [room])
  have total : ∑ i ∈ range T, w i*log 2 ≤ T*(k*log 2) := by
    simpa using sum_le_sum (s := range T) (fun i j => hw i (mem_range.mp j))
  have m : 0 ≤ extraCost q ε c H := by unfold extraCost fee; positivity
  have ch := mul_le_of_le_one_right m (show d 0-d T ≤ 1 by linarith [l T le_rfl])
  have b : s ≤ H/ε := by
    rw [le_div_iff₀ ep,mul_comm]
    exact (mul_le_mul_of_nonneg_right (l 0 (by omega)) (recordNonneg f)).trans start
  obtain ⟨p₀,p₁,_⟩ := ReadPair.rangePower lo hi hp cap 0
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (div_nonneg (sub_nonneg.mpr p₁.le) p₀.le) a.le)
  linarith only [total,ch,b,recordNonneg (v T le_rfl)]

end SignHistory
#print axioms SignHistory.backwards
#print axioms SignHistory.run
