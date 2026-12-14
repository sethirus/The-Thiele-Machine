import OldLast

/- Two arbitrary limiting pasts, the same inputs thereafter, and
   an arbitrary quantum yes/no test including the departing wires. -/
noncomputable section
open Finset Filter AgeShift AgeLayout OldMix AgeRisk AgeTest AgeNoise AgeChannel AgeState
open scoped Topology
namespace OldEnd
variable {r m pad : ℕ} {q : ℝ}

def seq (cs : List (Bool × Bool)) (z : Port r pad) :=
  cs.map (letter r pad) ++ [z]

theorem transfer (q : ℝ) (cs : List (Bool × Bool)) (z : Port r pad)
    (f p : Whole r 0 pad → ℝ) :
    expectation ((seq cs z).foldl (fun w a => AgeChannel.step q (bits r 0 pad) (circuit q r 0 pad) a w) p) f =
      ∑ x, p x * OldLast.back q cs (OldLast.last q z f) x.2 := by
  induction cs generalizing p with
  | nil => exact OldLast.reduce q z f p
  | cons c cs ih =>
    simp only [seq,List.map_cons,List.cons_append,List.foldl_cons] at ih ⊢
    rw [ih]
    exact AgeLayout.step q c _ p

theorem between {S : Type} [Fintype S] {p v : S → ℝ} (a : AgeEcho.Law p) (b : AgeEcho.Law v)
    (g : S → Bool) (f : Bool → ℝ) :
    |(∑ x, p x * f (g x)) - ∑ x, v x * f (g x)| ≤ |f true - f false| := by
  have bound {w : S → ℝ} (h : AgeEcho.Law w) :
      (∑ x, w x * f (g x)) ∈ Set.Icc (min (f true) (f false)) (max (f true) (f false)) := by
    constructor
    · calc
        _ = ∑ x, w x * min (f true) (f false) := by rw [← sum_mul,h.2,one_mul]
        _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by cases g x <;> simp) (h.1 x)
    · calc
        _ ≤ ∑ x, w x * max (f true) (f false) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by cases g x <;> simp) (h.1 x)
        _ = _ := by rw [← sum_mul,h.2,one_mul]
  obtain ⟨l,u⟩ := bound a
  obtain ⟨d,t⟩ := bound b
  rcases le_total (f true) (f false) with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e),abs_le]
    simp only [min_eq_left e,max_eq_right e] at *
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr e),abs_le]
    simp only [min_eq_right e,max_eq_left e] at *
    constructor <;> linarith

abbrev Device (r pad : ℕ) := Box (Port r pad) (Board r 0)
def reads (q : ℝ) (h : ℕ → Port r pad) (zs : List (Port r pad)) (E : Device r pad) (u : ℝ) :=
  ∀ M : ℕ → Device r pad, (∀ n, density (M n)) →
    Tendsto (fun n => yes E (zs.foldl (fun X z => tick q (bits r 0 pad) (circuit q r 0 pad) z X)
      (AgeStart.history (bits r 0 pad) (circuit q r 0 pad) q n h (M n)))) atTop (𝓝 u)

theorem ceiling (lo : 0 < q) (hi : q < 1) (c : Bool × Bool) (cs : List (Bool × Bool))
    (z : Port (2*m+1) pad) (h j : ℕ → Port (2*m+1) pad)
    {E : Device (2*m+1) pad} (ok : effect E) :
    ∃ u v, reads q h (seq (c::cs) z) E u ∧ reads q j (seq (c::cs) z) E v ∧
      |u-v| ≤ (1-2*OldRate.tail q m)^cs.length := by
  obtain ⟨p,a,s⟩ := AgeEnd.continuations (bits _ _ _) (circuit q _ 0 _) lo hi h
  obtain ⟨w,b,t⟩ := AgeEnd.continuations (bits _ _ _) (circuit q _ 0 _) lo hi j
  refine ⟨_,_,fun M law => s M law (seq (c::cs) z) E,fun M law => t M law (seq (c::cs) z) E,?_⟩
  rw [transfer,transfer]
  simp only [OldLast.back,List.foldr_cons,forced]
  exact (between a b (fun x => command q c x.2) _).trans
    (OldLast.shrink lo hi cs z (limits ok))

#print axioms transfer
#print axioms between
#print axioms ceiling
end OldEnd
