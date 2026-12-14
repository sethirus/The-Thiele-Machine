import DialPath
import SortedTrace

/- Both comparisons use just a positive matrix path, its equation of
   motion in the interior, and the dial. No spectral derivative or
   entropy inequality is supplied by the caller for the wire generator. -/
noncomputable section
open Matrix Set Filter Topology SortedTrace DialPath DialWeights Crossing
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace WirePath
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

open Classical in
def frame (X : Mat) : unitary Mat :=
  if h : X.PosDef then AxesGain.basis h else 1

theorem snapshot {X : Mat} (h : X.PosDef) :
    seen X (frame X) (values X) := by
  simp only [frame, values, dif_pos h]
  exact ⟨h, AxesGain.spectrum h, h.eigenvalues_pos⟩

def path (L : Mat → Mat) (X : ℝ → Mat) (a b : ℝ) :=
  (∀ t ∈ Icc a b, ContinuousAt X t ∧ ∀ᶠ r in 𝓝 t, Matrix.PosDef (X r)) ∧
  (∀ t ∈ Ioo a b, HasDerivAt X (-L (X t)) t)

def compare (X : ℝ → Mat) (v : ℝ → ℝ) (a b : ℝ) :=
  ((∀ t ∈ Icc a b, v t < 1) → score (v a) (values (X a)) ≤ score (v b) (values (X b))) ∧
  ((∀ t ∈ Icc a b, 1 < v t) → score (v b) (values (X b)) ≤ score (v a) (values (X a)))

theorem point {L : Mat → Mat} (h : ready L) {X : ℝ → Mat}
    {U : ℝ → unitary Mat} {x : ℝ → n → ℝ} {v : ℝ → ℝ} {t : ℝ}
    (s : ∀ᶠ r in 𝓝 t, seen (X r) (U r) (x r))
    (d : HasDerivAt X (-L (X t)) t)
    (c : ∀ i, ContinuousAt (fun r => x r i) t) (dv : HasDerivAt v (-2*(1-v t)) t) :
    ∃ w : n × n → ℝ, (∀ j, 0 ≤ w j) ∧
      HasDerivAt (fun r => moment (v r) (x r))
        (-2*(1-v t)*tilt (v t) (x t) + v t*flux (v t) (x t) w) t ∧
      entropy (v t) (x t) ≤ 2 * energy (v t) (x t) w := by
  obtain ⟨w, hw, f⟩ := h (U t)
  obtain ⟨e, bound⟩ := f (x t) s.self_of_nhds.2.2 (v t)
  refine ⟨w, hw, ?_, bound⟩
  rw [← e]
  exact DialPath.moving s d c dv

theorem fromData [Nonempty n] {L : Mat → Mat} (h : ready L)
    {X : ℝ → Mat} {U : ℝ → unitary Mat} {x : ℝ → n → ℝ} {a b : ℝ}
    (ab : a ≤ b) (s : ∀ t ∈ Icc a b, ∀ᶠ r in 𝓝 t, seen (X r) (U r) (x r))
    (d : ∀ t ∈ Ioo a b, HasDerivAt X (-L (X t)) t)
    (c : ∀ t ∈ Icc a b, ∀ i, ContinuousAt (fun r => x r i) t)
    {v : ℝ → ℝ} (dv : ∀ t ∈ Icc a b, HasDerivAt v (-2*(1-v t)) t) :
    ((∀ t ∈ Icc a b, v t < 1) → score (v a) (x a) ≤ score (v b) (x b)) ∧
    ((∀ t ∈ Icc a b, 1 < v t) → score (v b) (x b) ≤ score (v a) (x a)) := by
  have pos (t) (ht : t ∈ Icc a b) : ∀ i, 0 < x t i := (s t ht).self_of_nhds.2.2
  have both := fun (t : ℝ) (ht : t ∈ Ioo a b) =>
    point h (s t (Ioo_subset_Icc_self ht)) (d t ht)
      (c t (Ioo_subset_Icc_self ht)) (dv t (Ioo_subset_Icc_self ht))
  exact ⟨fun lt => Crossing.backwards ab dv lt c pos (fun t ht _ => both t ht),
         fun lt => ForwardDial.forwards ab dv lt c pos both⟩

theorem run [Nonempty n] {L : Mat → Mat} (h : ready L) {X : ℝ → Mat} {a b : ℝ}
    (ab : a ≤ b) (p : path L X a b) {v : ℝ → ℝ}
    (dv : ∀ t ∈ Icc a b, HasDerivAt v (-2*(1-v t)) t) : compare X v a b := by
  apply fromData h (X := X) (U := fun r => frame (X r))
    (x := fun r => values (X r)) ab _ p.2 _ dv
  · exact fun t ht => (p.1 t ht).2.mono fun _ hr => snapshot hr
  · exact fun t ht => SortedTrace.continuous (p.1 t ht).1 (p.1 t ht).2

def dial (u t : ℝ) := 1 + (u-1)*Real.exp (2*t)

theorem speed (u t : ℝ) : HasDerivAt (dial u) (-2*(1-dial u t)) t := by
  have d := ((((hasDerivAt_id' t).const_mul 2).exp).const_mul (u-1)).const_add 1
  convert d using 1
  unfold dial
  ring

theorem wires (k : ℕ) {X : ℝ → Matrix (AllWires.box k).pos (AllWires.box k).pos ℂ}
    {b : ℝ} (hb : 0 ≤ b) (p : path (AllWires.box k).L X 0 b) (u : ℝ) :
    (u < 1 → score u (values (X 0)) ≤ score (dial u b) (values (X b))) ∧
    (1 < u → score (dial u b) (values (X b)) ≤ score u (values (X 0))) := by
  have pair := run (channel k) hb p (v := dial u) (fun t _ => speed u t)
  have init : dial u 0 = u := by simp [dial]
  unfold compare at pair
  rw [init] at pair
  constructor
  · exact fun lt => pair.1 fun t _ =>
      add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (Real.exp_pos _))
  · exact fun lt => pair.2 fun t _ =>
      lt_add_of_pos_right _ (mul_pos (sub_pos.mpr lt) (Real.exp_pos _))

end WirePath
#print axioms WirePath.snapshot
#print axioms WirePath.point
#print axioms WirePath.fromData
#print axioms WirePath.run
#print axioms WirePath.speed
#print axioms WirePath.wires
