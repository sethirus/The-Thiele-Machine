import SignSlope
import ReadDepth

/- Tangency turns the existing positive-power inequalities into
   entropy bounds. Each inequality has equality at exponent one. -/
noncomputable section
open Matrix Real Filter WireGauge SignCancel SignalSize SignalDelivery WireNoise
open scoped MatrixOrder ComplexOrder Topology
namespace SignContract
variable {n : ℕ} {X : Table n}

theorem delivery {k : ℕ} {P : Table n → Table n} (d : ReadDepth.admitted k P)
    (x : X.PosSemidef) (m : avg X = 1) :
    deficit (P X) ≤ deficit X + k*log 2 := by
  have u : avg (P X) = 1 := (d.1.trace _).trans m
  let c := (k:ℝ)*log 2
  have e : HasDerivAt (fun r : ℝ => exp (-((1-r)/r*c))) c 1 := by
    have a := hasDerivAt_id' (1:ℝ)
    simpa [Function.comp_def] using ((((a.const_sub 1).div a one_ne_zero).mul_const c).neg.exp)
  have df := e.mul (SignSlope.tangent x m)
  have one : gauge X 1 = 1 := (SignalSize.mass x).trans m
  have two : gauge (P X) 1 = 1 := (SignalSize.mass (d.1.pos x)).trans u
  rw [one] at df
  simp only [sub_self,zero_div,zero_mul,neg_zero,exp_zero,mul_one,one_mul,add_comm c] at df
  apply SignSlope.left df (SignSlope.tangent (d.1.pos x) u)
  · simp [one,two]
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r h l
    exact d.2 r l h x

theorem wash {q : ℝ} (lo : 0 < q) (hi : q ≤ 1)
    (x : X.PosSemidef) (m : avg X = 1) :
    deficit (noise n q X) ≤ q^2 * deficit X := by
  have y := WashLimits.positive (actual n) x lo.le hi
  have u := (SignalSigns.same (actual n) q X).trans m
  let f (r : ℝ) := 1-q^2*(1-r)
  have df : HasDerivAt f (q^2) 1 := by
    simpa [f] using ((((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (q^2)).const_sub 1)
  have eq : f 1 = 1 := by simp [f]
  have t := (SignSlope.tangent x m).comp_of_eq 1 df eq.symm
  rw [mul_comm] at t
  apply SignSlope.left t (SignSlope.tangent y u)
  · simp only [Function.comp_apply,eq]
    exact ((SignalSize.mass x).trans m).trans ((SignalSize.mass y).trans u).symm
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r h l
    have a : 1-(1-f r)/q^2 = r := by unfold f; field_simp; ring
    have b := ReadPower.weather n x lo hi (show f r < 1 from
      sub_lt_self _ (mul_pos (by positivity) (sub_pos.mpr h))) (by rw [a];exact l)
    rw [a] at b
    exact b

end SignContract
#print axioms SignContract.delivery
#print axioms SignContract.wash
