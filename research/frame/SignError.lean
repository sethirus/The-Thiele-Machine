import SignRecovery
import SignMoment

/- A day may already have lost some distance at the input port. Test
   the two signs which survive there, before the noise acts. -/
noncomputable section
open Matrix Real WireNoise WireGauge ShiftedGain SignalSize SignalSigns SignalTest
  SignRecovery SignMoment SignCancel ReadPair
open scoped MatrixOrder ComplexOrder
namespace SignError
variable {n : ℕ} {q p : ℝ}

theorem sub (q : ℝ) (A B : Table n) :
    noise n q (A-B) = noise n q A - noise n q B := by
  have law := (WashProduct.laws (actual n)).2 q
  have neg : noise n q (-B) = -noise n q B := by simpa using law.scale (-1) B
  rw [sub_eq_add_neg,law.sum,neg,sub_eq_add_neg]

theorem effect (lo : 0 < q) (hi : q < 1) (hp : 0 < p) (cap : p < 1-q^2)
    {H G : Table n} (e : Effect H) (half : 1/2 ≤ avg H)
    (g : state G) {R : ℝ} (u : deficit G ≤ R) :
    (1/2:ℝ)^(1/p) * exp (-ReadBlock.last q p 0 * R) ≤
      pair H (noise n q G) / Fintype.card (AllWires.box n).pos := by
  obtain ⟨a,b,_⟩ := rangePower lo hi hp cap 0
  have eq : q^2 = (1-p)*(1-exponent q p 0) := by
    rw [exponent,sub_sub_cancel,pow_one,mul_div_cancel₀ _ (by nlinarith : 1-p ≠ 0)]
  have m := test e half hp (by nlinarith)
  have r := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left u
    (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr b.le) a.le)))).trans (lower g.1 g.2 a)
  exact (mul_le_mul m r (exp_pos _).le ((by positivity : (0:ℝ) ≤ (1/2:ℝ)^(1/p)).trans m)).trans
    (ClosedWash.pairBound n (positive e) g.1 hp a b lo eq.le)

theorem loss (lo : 0 < q) (hi : q < 1) (hp : 0 < p) (cap : p < 1-q^2)
    {Y : Table n} {b e z R : ℝ} (a : records Y b z) (u : z ≤ R)
    (pb : 0 < b) (val : amt (noise n q Y) = 2*e) :
    b * ((1/2:ℝ)^(1/p) * exp (-ReadBlock.last q p 0 * R)) ≤ b-e := by
  obtain ⟨G,K,g,k,eq,f⟩ := a
  have h := WashLimits.positive (actual n) g.1 lo.le hi.le
  have l := WashLimits.positive (actual n) k.1 lo.le hi.le
  have m : avg (noise n q G) = 1 := (same (actual n) q _).trans g.2
  have t : avg (noise n q K) = 1 := (same (actual n) q _).trans k.2
  have tr : avg (noise n q G - noise n q K) = 0 := by
    rw [avg,rightSub,sub_div];exact sub_eq_zero.mpr (m.trans t.symm)
  have herm := h.isHermitian.sub l.isHermitian
  rw [eq,((WashProduct.laws (actual n)).2 q).scale,sub,SignRecovery.scale herm pb.le] at val
  obtain ⟨H,i,j,yes⟩ := SignalTest.choose herm tr
  have err : pair (1-H) (noise n q G) / Fintype.card (AllWires.box n).pos +
      pair H (noise n q K) / Fintype.card (AllWires.box n).pos =
        1-amt (noise n q G - noise n q K)/2 := by
    rw [avg] at m
    rw [rightSub,sub_div] at yes
    rw [leftSub,sub_div]
    linarith only [m,yes]
  rw [← show b * (1-amt (noise n q G - noise n q K)/2) = b-e by linarith only [val],← err]
  apply mul_le_mul_of_nonneg_left _ pb.le
  rw [f] at u
  rcases half H with r|r
  · exact (effect lo hi hp cap i r k (le_trans (le_max_right _ _) u)).trans
      (le_add_of_nonneg_left (div_nonneg (SignedWash.nonnegative (positive j) h) (by positivity)))
  · exact (effect lo hi hp cap j r g (le_trans (le_max_left _ _) u)).trans
      (le_add_of_nonneg_right (div_nonneg (SignedWash.nonnegative (positive i) l) (by positivity)))

end SignError
#print axioms SignError.sub
#print axioms SignError.effect
#print axioms SignError.loss
