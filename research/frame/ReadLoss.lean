import ReadPair

/- The best final test is applied to the full block. Its two errors
   refer to the signs at the beginning of the block. -/
noncomputable section
open Matrix Real WireNoise ShiftedGain SignalSize SignalSigns SignalTest BlockEnergy
  WireGauge AxesGain CornerAxes ReadPower
open scoped MatrixOrder ComplexOrder
namespace ReadLoss
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem scaleGauge {X : Mat} (h : X.PosSemidef) {d r : ℝ} (a : 0 < d) (l : 0 < r) :
    gauge (d • X) r = d * gauge X r := by
  have e : axes h.isHermitian.eigenvectorUnitary (d • X) =
      diagR (fun i => d * h.isHermitian.eigenvalues i) := by
    rw [AxesGain.scale, axesOf h.isHermitian]
    ext i j
    simp [diagR, Matrix.diagonal_apply, Complex.real_smul]
  have t : ReadPower.power (d • X) r = d^r * ReadPower.power X r := by
    rw [table (h.smul a.le).isHermitian e, table h.isHermitian (axesOf h.isHermitian)]
    simp only [abs_mul,abs_of_pos a,mul_rpow a.le (abs_nonneg _), Finset.mul_sum]
  let m : ℝ := Fintype.card n
  change (ReadPower.power (d • X) r / m)^(1/r) = d * (ReadPower.power X r / m)^(1/r)
  rw [t,mul_div_assoc,mul_rpow (rpow_nonneg a.le _) (div_nonneg (ReadPower.nonneg h _)
    (by unfold m; positivity)),← rpow_mul a.le,mul_one_div_cancel l.ne',rpow_one]

theorem loss [Nonempty n] (N : Mat → Mat)
    (pos : ∀ {Y}, Matrix.PosSemidef Y → (N Y).PosSemidef)
    (same : ∀ Y, avg (N Y) = avg Y) (sub : ∀ A B, N (A-B) = N A - N B)
    {X : Mat} (x : X.IsHermitian) (tr : avg X = 0) :
    ∃ H C : Mat, Effect H ∧ 1/2 ≤ avg H ∧ C.PosSemidef ∧
      avg C = amt X / 2 ∧ sqr C ≤ sqr X ∧
      pair H (N C) / Fintype.card n ≤ (amt X - amt (N X))/2 := by
  obtain ⟨A,B,u,v,e,ma,mb,sa,sb⟩ := signs x tr
  have na := pos u
  have nb := pos v
  have out : N X = N A - N B := by rw [e, sub]
  have herm : (N X).IsHermitian := by rw [out]; exact na.isHermitian.sub nb.isHermitian
  obtain ⟨H,p,r,yes⟩ := SignalTest.choose herm ((same X).trans tr)
  have err : pair (1-H) (N A) / Fintype.card n + pair H (N B) / Fintype.card n =
      (amt X - amt (N X))/2 := by
    have m := (same A).trans ma
    rw [avg] at m
    have y : pair H (N A) / Fintype.card n - pair H (N B) / Fintype.card n =
        amt (N X) / 2 := by
      rw [← sub_div, ← rightSub, ← out, yes]
    rw [leftSub, sub_div]
    linarith only [m,y]
  have nonneg {U V : Mat} (i : Effect U) (j : V.PosSemidef) :
      0 ≤ pair U V / Fintype.card n :=
    div_nonneg (SignedWash.nonnegative (SignalTest.positive i) j) (by positivity)
  rcases half H with k|k
  · exact ⟨H,B,p,k,v,mb,sb,by linarith only [err,nonneg r na]⟩
  · exact ⟨1-H,A,r,k,u,ma,sa,by linarith only [err,nonneg p nb]⟩

theorem error [Nonempty n] (N : Mat → Mat)
    (pos : ∀ {Y}, Matrix.PosSemidef Y → (N Y).PosSemidef)
    (same : ∀ Y, avg (N Y) = avg Y) (sub : ∀ A B, N (A-B) = N A - N B)
    {X : Mat} (x : X.IsHermitian) (tr : avg X = 0) {ε p r w c : ℝ}
    (a : 0 < ε) (b : ε ≤ amt X) (cap : sqr X ≤ exp w)
    (hp : 0 < p) (sp : p < 1) (hr : 0 < r) (sr : r < 1)
    (pairing : ∀ {H C : Mat}, H.PosSemidef → C.PosSemidef →
      exp (-c) * (gauge H p * gauge C r) ≤ pair H (N C) / Fintype.card n) :
    SignalStep.charge ε p ((1-r)/r) * exp (-((1-r)/r)*w) * exp (-c) ≤
      amt X - amt (N X) := by
  have live := a.trans_le b
  obtain ⟨H,C,e,k,m,eq,s,l⟩ := loss N pos same sub x tr
  let G := (2 / amt X) • C
  have g : G.PosSemidef := m.smul (by positivity)
  have one : avg G = 1 := by
    rw [avg, show G = (2 / amt X) • C from rfl, BlockEnergy.scale, mul_div_assoc, ← avg, eq]
    field_simp
  have nz : G ≠ 0 := by
    intro z
    rw [z] at one
    simp [avg,pair] at one
  have sqrCap : sqr G ≤ (2/amt X)^2 * exp w := by
    rw [show G = (2 / amt X) • C from rfl,sqr_scale]
    exact mul_le_mul_of_nonneg_left (s.trans cap) (sq_nonneg _)
  have m1 := SignalStep.scalar (p := p) a b (div_nonneg (sub_nonneg.mpr sr.le) hr.le)
    (show 0 < sqr G from div_pos (self_pos nz) (by positivity)) sqrCap
  have r1 := SignalTest.error e k g one hp sp hr sr (le_refl _)
  have r2 := (pairing (SignalTest.positive e) m).trans l
  apply (mul_le_mul_of_nonneg_right
    (m1.trans (mul_le_mul_of_nonneg_left r1 live.le)) (exp_pos (-c)).le).trans
  rw [show G = (2 / amt X) • C from rfl,scaleGauge m (by positivity) hr]
  calc
    _ = 2 * (exp (-c) * (gauge H p * gauge C r)) := by field_simp
    _ ≤ _ := by linarith only [r2]

end ReadLoss
#print axioms ReadLoss.scaleGauge
#print axioms ReadLoss.loss
#print axioms ReadLoss.error
