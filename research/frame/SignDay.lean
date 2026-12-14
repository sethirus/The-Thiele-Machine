import SignPort

/- Two different cancellations on one morning. The first supplies
   the test. Only the second supplies tomorrow's starting states. -/
noncomputable section
open Matrix Real WireNoise SignalSize SignalDelivery SignRecovery SignPort
  SignedReserve ReadBlock
open scoped MatrixOrder ComplexOrder
namespace SignDay
variable {n k : ℕ}

def cost (q d e h c : ℝ) := costOf d e (h+c+1/(2*q^2)) (q^2)

theorem advance {q p ε : ℝ} (lo : 0 < q) (hi : q < 1) (hp : 0 < p)
    (cap : p < 1-q^2) (ep : 0 < ε)
    {P : Table n → Table n} (D : port k P) {X : Table n} {d h e : ℝ}
    (a : records X d h) (pd : 0 < d) (val : amt X = 2*d)
    (next : amt (noise n q (P X)) = 2*e) (live : ε ≤ e) :
    let c := (k:ℝ)*log 2
    e ≤ d ∧ ∃ h', records (noise n q (P X)) e h' ∧
      e*h' ≤ q^2*(d*h+d*c)+d ∧ h' ≤ q^2*cost q d e h c ∧
      charge ε p * exp (-last q p 0 * cost q d e h c) ≤ d-e := by
  let c := (k:ℝ)*log 2
  have z := add_nonneg (recordNonneg a) (show 0 ≤ c by unfold c; positivity)
  obtain ⟨G,H,g,l,rep,f⟩ := a
  obtain ⟨u,v,w,y⟩ := send lo hi D g (show SignCancel.deficit G ≤ h by rw [f];exact le_max_left _ _)
  obtain ⟨i,j,s,r⟩ := send lo hi D l (show SignCancel.deficit H ≤ h by rw [f];exact le_max_right _ _)
  have before : P X = d • (P G - P H) := by rw [rep,D.2,D.1.1.sub]
  have after : noise n q (P X) = d • (noise n q (P G)-noise n q (P H)) := by
    rw [before,((WashProduct.laws (actual n)).2 q).scale,SignError.sub]
  have tr : avg (G-H) = 0 := by
    rw [avg,ShiftedGain.rightSub,sub_div];exact sub_eq_zero.mpr (g.2.trans l.2.symm)
  have herm := g.1.isHermitian.sub l.1.isHermitian
  have hX : X.IsHermitian := by rw [rep,IsHermitian,conjTranspose_smul,star_trivial,herm.eq]
  have tX : avg X = 0 := by rw [rep,avg,BlockEnergy.scale,mul_div_assoc];exact mul_eq_zero_of_right d tr
  obtain ⟨ph,pt,less⟩ := SignalDelivery.contract D.1.1 hX tX
  let b := amt (P X)/2
  have pb : amt (P X) = 2*b := by unfold b;ring
  have bd : b ≤ d := by linarith only [pb,val,less]
  have eb : e ≤ b := by linarith only [pb,next,SignalRun.contract n ph pt lo.le hi.le]
  have pe := ep.trans_le live
  obtain ⟨u₀,input,_,pre⟩ := recover u i before pd (pe.trans_le eb) pb w s
  obtain ⟨u₁,output,uniform,post⟩ := recover v j after pd pe next y r
  obtain ⟨first,second⟩ := SignedReserve.pair (sq_pos_of_pos lo) (by nlinarith) pe eb bd z pre
    (by rw [mul_comm (q^2) d,mul_assoc];exact post)
  refine ⟨eb.trans bd,u₁,output,?_,second,?_⟩
  · rw [← mul_add, mul_left_comm (q^2) d]; exact uniform
  · have eq : (2:ℝ)^(-1/p) = (1/2:ℝ)^(1/p) := by
      rw [one_div, inv_rpow (by norm_num), neg_div, rpow_neg (by norm_num)]
    rw [charge,eq,mul_assoc]
    exact (mul_le_mul_of_nonneg_right (live.trans eb) (by positivity)).trans
      ((SignError.loss lo hi hp cap input first (pe.trans_le eb) next).trans
        (sub_le_sub bd le_rfl))

end SignDay
#print axioms SignDay.advance
