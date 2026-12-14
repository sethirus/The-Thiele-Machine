import WireNoise

/- At zero retention a wash need only preserve nonnegative inputs.
   The layer varies continuously in both the input and retention. -/
noncomputable section
open Matrix WashSite WashProduct ShiftedGain WireWeights
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace WashLimits
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem positive {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N)
    {X : Mat} (p : X.PosSemidef) {q : ℝ} (a : 0 ≤ q) (b : q ≤ 1) :
    (N q X).PosSemidef := by
  induction h with
  | empty => exact p
  | append _ hd _ i =>
    rw [extend, mix]
    exact (i.smul a).add ((coin hd i).smul (sub_nonneg.mpr b))

theorem site {D : Mat → Mat} (d : Site D) : Continuous D := by
  obtain ⟨P,Q,R,rfl⟩ := d.threeTerms
  unfold PauliBuilt.three
  fun_prop

theorem layer {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N)
    {q : ℝ → ℝ} {X : ℝ → Mat} (a : Continuous q) (c : Continuous X) :
    Continuous (fun t => N (q t) (X t)) := by
  induction h with
  | empty => exact c
  | append _ hd _ i =>
    exact i.add ((a.sub continuous_const).smul ((site hd).comp i))

omit [DecidableEq n] in
theorem pairing {X Y : ℝ → Mat} (a : Continuous X) (b : Continuous Y) :
    Continuous (fun t => pair (X t) (Y t)) :=
  Complex.continuous_re.comp (a.matrix_conjTranspose.mul b).matrix_trace

end WashLimits
#print axioms WashLimits.positive
#print axioms WashLimits.site
#print axioms WashLimits.layer
#print axioms WashLimits.pairing
