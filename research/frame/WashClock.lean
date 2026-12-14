import WashProduct

/- The product rule uses the previous trajectory twice, once with
   initial value X and once with initial value D X. No derivative of
   an unknown matrix-valued operation has to be assumed. -/
noncomputable section
open Matrix WashSite WashProduct Real Topology Filter Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace WashClock
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

omit [Fintype n] [DecidableEq n] in
lemma combine {L D : Mat → Mat} (l : Lin L) (d : Lin D) (q : ℝ) (Y : Mat)
    (h : D (D Y) = D Y) :
    -L Y + ((q-1) • -L (D Y) + (-q) • D Y) =
      -(L (wash D q Y) + D (wash D q Y)) := by
  simp only [wash, l.sum, l.scale, d.sum, d.scale, h]
  module

theorem equation {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N) (X : Mat) (t : ℝ) :
    HasDerivAt (fun r => N (exp (-r)) X) (-L (N (exp (-t)) X)) t := by
  induction h generalizing X with
  | empty => simpa using hasDerivAt_const t X
  | @append L N D p hd c ih =>
    have speed : HasDerivAt (fun r => exp (-r) - 1) (-exp (-t)) t := by
      simpa using ((hasDerivAt_id' t).neg.exp.sub_const 1)
    have d := (ih X).add (speed.smul (ih (D X)))
    simp only [Pi.add_def, ← c] at d
    rw [combine (laws p).1 (linear hd.kind) _ _ (hd.again _)] at d
    exact d

def trajectory (N : ℝ → Mat → Mat) (X : Mat) (t : ℝ) := N (exp (-(max t 0))) X

theorem path {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N)
    {X : Mat} (p : X.PosDef) (b : ℝ) : WirePath.path L (trajectory N X) 0 b := by
  constructor
  · intro t _
    constructor
    · have c : ContinuousAt (fun r => max r 0) t := by fun_prop
      exact (equation h X (max t 0)).continuousAt.tendsto.comp c.tendsto
    · exact Eventually.of_forall fun r => WashProduct.strict h p (exp_pos _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right r 0)))
  · intro t ht
    have eq : trajectory N X =ᶠ[𝓝 t] fun r => N (exp (-r)) X := by
      filter_upwards [lt_mem_nhds ht.1] with r hr
      exact congrArg (fun s => N (exp (-s)) X) (max_eq_left hr.le)
    rw [eq.eq_of_nhds]
    exact (equation h X t).congr_of_eventuallyEq eq

end WashClock
#print axioms WashClock.combine
#print axioms WashClock.equation
#print axioms WashClock.path
