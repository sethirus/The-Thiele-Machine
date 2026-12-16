import CollectivePaths

/- Measure the majority on the working wires. Compare its advantage
   to the normalized trace norm of the two full echoes. -/
noncomputable section
open Finset Matrix Filter CollectiveOptimum CollectiveWires CollectiveLists
  CollectivePaths CollectiveStation CollectiveDiagonal CollectiveHistory
  SignalSize AxesGain CornerAxes
open scoped Topology
namespace CollectiveTrial
variable {k n : ℕ} {q ε : ℝ} {g : Equiv.Perm (Joint k n)}
  {enough : 3 ≤ k} {odd : Odd n} {p r : Joint k n → ℝ}

theorem variation (h : 0 < k+n) (p r : Joint k n → ℝ) :
    amt (SignalEcho.half (state h p) - SignalEcho.half (state h r)) =
      (∑ i, |p i - r i|) / 2 := by
  let c := (Fintype.card (Basis (k+n-1)) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let v := fun i => c / 2 * (p ((layout h).symm i) - r ((layout h).symm i))
  have eq : SignalEcho.half (state h p) - SignalEcho.half (state h r) = diagR v := by
    ext i j
    simp [SignalEcho.half,SignalEcho.scale,state,AgeNoise.classical,diagR,v,c,
      diagonal_apply,Complex.real_smul]
    split <;> ring
  rw [eq,absolute 1 (x := v) (CornerAxes.adj _) (by
    rw [axes,Unitary.conjStarAlgAut_symm_apply]; simp)]
  change (∑ i, |v i|) / c = _
  simp only [v,abs_mul,abs_of_pos (half_pos hc),← mul_sum]
  rw [← Equiv.sum_comp (layout h) (fun i => |p ((layout h).symm i) - r ((layout h).symm i)|)]
  simp only [Equiv.symm_apply_apply]
  field_simp

def yes (odd : Odd n) (x : Bits n) : ℝ := if (lists odd x).1 then 1 else 0

theorem observe (h : 0 < k+n) (odd : Odd n) (hp : AgeEcho.Law p) (hr : AgeEcho.Law r) :
    read p (yes odd) - read r (yes odd) ≤
      amt (SignalEcho.half (state h p) - SignalEcho.half (state h r)) := by
  rw [variation,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have point (x : Joint k n) :
      (p x * yes odd x.2 - r x * yes odd x.2) * 2 ≤ |p x-r x| + (p x-r x) := by
    unfold yes
    split <;> linarith [le_abs_self (p x-r x),neg_le_abs (p x-r x)]
  have t := sum_le_sum (s := univ) (fun i _ => point i)
  rwa [← sum_mul,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,hp.2,hr.2,sub_self,add_zero] at t

theorem wins (lo : 0 < q) (hi : q < 1) (works : executes enough odd g)
    (b : Bool) (hp : AgeEcho.Law p) (eq : update q g enough (true,b) p = p) (d : ℕ) :
    read (run q g enough p d) (yes odd) =
      if b then 1 - miss (history lo hi works hp eq d) else miss (history lo hi works hp eq d) := by
  rw [joint (b := b) works]
  cases b
  · simp [yes,pole,miss,history]
  · have full := (history lo hi works hp eq d).full
    change ∑ x, weight odd k q (dist true p) d x = 1 at full
    rw [if_pos rfl,← full,miss,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    simp only [history,yes,pole]
    cases CollectiveReadout.wrong x <;> simp

theorem trial (lo : 0 < q) (hi : q < 1) (enough : 3 ≤ k) : supplies q k := by
  have odd := Nat.odd_iff.mpr (width k).2.2.1
  obtain ⟨g,works⟩ := wiring enough odd
  obtain ⟨p,hp,e⟩ := fixed lo hi g enough true
  obtain ⟨r,hr,f⟩ := fixed lo hi g enough false
  refine ⟨device enough g,fun d => ⟨echo lo hi true hp e d,echo lo hi false hr f d,
    history lo hi works hr f d,history lo hi works hp e d,?_,?_⟩⟩
  · intro i lt
    simp [echo,command,lt]
  · have ok {u : Joint k (oddWidth k) → ℝ} (a : AgeEcho.Law u) :
        AgeEcho.Law (run q g enough u d) := by
      induction d with
      | zero => exact a
      | succ d ih => exact AgeEcho.mass lo hi _ _ _ ih
    have t := observe (device enough g).positive odd (ok hp) (ok hr)
    rw [wins lo hi works true hp e,wins lo hi works false hr f] at t
    simpa only [echo, Nat.sub_zero, if_true, Bool.false_eq_true, if_false] using t

theorem rates (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (small : ε < 1) :
    Tendsto (CollectiveRate.rate (optimum (fun _ _ => True) q ε)) atTop
      (𝓝 (∑' j, AgeSeries.term (q^2) j)) ∧
    Tendsto (CollectiveRate.rate (optimum (fun k m => m = oddWidth k) q ε)) atTop
      (𝓝 (∑' j, AgeSeries.term (q^2) j)) :=
  both lo hi ep small ((eventually_ge_atTop 3).mono fun _ => trial lo hi)
end CollectiveTrial

open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``CollectiveTrial.rates).run env).run {}
  for dependency in [``CollectiveOptimum.both, ``CollectiveWires.wiring, ``CollectiveDiagonal.tick,
      ``CollectiveStation.fixed, ``CollectivePaths.slice, ``CollectivePaths.joint,
      ``CollectiveTrial.observe, ``CollectiveTrial.wins] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"
#print axioms CollectiveTrial.variation
#print axioms CollectiveTrial.observe
#print axioms CollectiveTrial.wins
#print axioms CollectiveTrial.trial
#print axioms CollectiveTrial.rates
