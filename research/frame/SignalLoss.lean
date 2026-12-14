import SignalTest

/- The heavier half of the test may correspond to either sign. Pick
   it only after forming the actual output, then normalize its input. -/
noncomputable section
open Matrix WireNoise ShiftedGain SignalSize SignalSigns SignalTest BlockEnergy
open scoped MatrixOrder ComplexOrder
namespace SignalLoss
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem loss [Nonempty n] {L : Mat → Mat} {N : ℝ → Mat → Mat}
    (h : WashProduct.Product L N) {q : ℝ} (a : 0 ≤ q) (b : q ≤ 1)
    {X : Mat} (x : X.IsHermitian) (tr : avg X = 0) :
    ∃ H C : Mat, Effect H ∧ 1/2 ≤ avg H ∧ C.PosSemidef ∧
      avg C = amt X / 2 ∧ sqr C ≤ sqr X ∧
      pair H (N q C) / Fintype.card n ≤ (amt X - amt (N q X))/2 := by
  obtain ⟨A,B,u,v,e,ma,mb,sa,sb⟩ := signs x tr
  have na := WashLimits.positive h u a b
  have nb := WashLimits.positive h v a b
  have law := (WashProduct.laws h).2 q
  have out : N q X = N q A - N q B := by
    rw [e, sub_eq_add_neg, law.sum]
    simpa [sub_eq_add_neg] using congrArg (fun Z => N q A + Z) (law.scale (-1) B)
  have herm : (N q X).IsHermitian := by rw [out]; exact na.isHermitian.sub nb.isHermitian
  obtain ⟨H,p,r,yes⟩ := SignalTest.choose herm ((same h q X).trans tr)
  have err : pair (1-H) (N q A) / Fintype.card n + pair H (N q B) / Fintype.card n =
      (amt X - amt (N q X))/2 := by
    have m := (same h q A).trans ma
    rw [avg] at m
    have y : pair H (N q A) / Fintype.card n - pair H (N q B) / Fintype.card n =
        amt (N q X) / 2 := by
      rw [← sub_div, ← rightSub, ← out, yes]
    rw [leftSub, sub_div]
    linarith only [m,y]
  have nonneg {U V : Mat} (i : Effect U) (j : V.PosSemidef) :
      0 ≤ pair U V / Fintype.card n :=
    div_nonneg (SignedWash.nonnegative (SignalTest.positive i) j) (by positivity)
  rcases half H with k|k
  · exact ⟨H,B,p,k,v,mb,sb,by linarith only [err,nonneg r na]⟩
  · exact ⟨1-H,A,r,k,u,ma,sa,by linarith only [err,nonneg p nb]⟩

theorem normalize [Nonempty n] {L : Mat → Mat} {N : ℝ → Mat → Mat}
    (h : WashProduct.Product L N) {q : ℝ} (a : 0 ≤ q) (b : q ≤ 1)
    {X : Mat} (x : X.IsHermitian) (tr : avg X = 0) (live : 0 < amt X) :
    ∃ H G : Mat, Effect H ∧ 1/2 ≤ avg H ∧ G.PosSemidef ∧
      avg G = 1 ∧ sqr G ≤ (2 / amt X)^2 * sqr X ∧
      amt X * (pair H (N q G) / Fintype.card n) ≤ amt X - amt (N q X) := by
  obtain ⟨H,C,p,k,m,eq,s,e⟩ := loss h a b x tr
  refine ⟨H,(2 / amt X) • C,p,k,m.smul (by positivity),?_,?_,?_⟩
  · rw [avg, scale, mul_div_assoc, ← avg, eq]
    field_simp
  · rw [sqr_scale]
    exact mul_le_mul_of_nonneg_left s (sq_nonneg _)
  · rw [((WashProduct.laws h).2 q).scale, scale, mul_div_assoc, ← mul_assoc,
      mul_div_cancel₀ _ live.ne']
    linarith only [e]

theorem actualError (k : ℕ) {X : Table k} (x : X.IsHermitian) (tr : avg X = 0)
    (live : 0 < amt X) {p r q : ℝ} (hp : 0 < p) (sp : p < 1)
    (hr : 0 < r) (sr : r < 1) (hq : 0 < q) (b : q ≤ 1) (le : q^2 ≤ (1-p)*(1-r)) :
    ∃ G : Table k, G.PosSemidef ∧ avg G = 1 ∧ sqr G ≤ (2 / amt X)^2 * sqr X ∧
      amt X * ((1/2:ℝ)^(1/p) * (sqr G)^(-((1-r)/r))) ≤ amt X - amt (noise k q X) := by
  obtain ⟨H,G,e,w,g,m,u,l⟩ := normalize (actual k) hq.le b x tr live
  have f := SignalTest.error e w g m hp sp hr sr
    (ClosedWash.pairBound k (SignalTest.positive e) g hp hr sr hq le)
  exact ⟨G,g,m,u,(mul_le_mul_of_nonneg_left f live.le).trans l⟩

end SignalLoss
#print axioms SignalLoss.loss
#print axioms SignalLoss.normalize
#print axioms SignalLoss.actualError
