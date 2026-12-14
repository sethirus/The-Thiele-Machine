import PortPower
import ReservoirLimit

/- Index zero is the start of the common suffix. Positive indices count
   backwards into the two possibly different pasts. The hypothesis
   'smooth' still requires the forward channel inequality. -/
noncomputable section
open Real Finset Filter Matrix PortPower AgeState
open scoped Topology
namespace PortHistory

def budget (t c : ℝ) := t*c/(1-t)

theorem past {t c : ℝ} (lo : 0 ≤ t) (hi : t < 1) (h : ℕ → ℝ)
    (smooth : ∀ i, h i ≤ t * (h (i+1) + c)) (s i : ℕ) :
    h i ≤ budget t c + t^s * (h (i+s) - budget t c) := by
  have fixed : budget t c * (1-t) = t*c :=
    div_mul_cancel₀ _ (by linarith : 1-t ≠ 0)
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [show i + (s+1) = i+1+s by omega, pow_succ]
    have a := mul_le_mul_of_nonneg_left (ih (i+1)) lo
    linarith [smooth i]

theorem forever {t c D : ℝ} (lo : 0 ≤ t) (hi : t < 1) (h : ℕ → ℝ)
    (smooth : ∀ i, h i ≤ t * (h (i+1) + c)) (cap : ∀ i, h i ≤ D) :
    h 0 ≤ budget t c := by
  have lim : Tendsto (fun s : ℕ => budget t c + t^s * (D-budget t c))
      atTop (𝓝 (budget t c)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one lo hi).mul_const
      (D-budget t c)).const_add (budget t c)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards with s
  refine (past lo hi h smooth s 0).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (cap (0+s)) le_rfl) (pow_nonneg lo s)) _

variable {S : Type} [Fintype S]
def weight (X : Matrix S S ℂ) := (Fintype.card S : ℝ) * power X

theorem pair (X Y : Matrix S S ℂ) :
    weight (X-Y) / 4 ≤ (weight X + weight Y)/2 := by
  have a : power (X-Y) ≤ 2 * (power X + power Y) := by
    unfold power
    simp only [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro i _
    rw [sub_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖X i j‖ - ‖Y i j‖)]
  unfold weight
  linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (Fintype.card S))]

variable [DecidableEq S] [Nonempty S]

theorem bounds {X : Matrix S S ℂ} (d : density X) :
    0 < weight X ∧ weight X ≤ Fintype.card S := by
  have p : 0 < power X := by
    by_contra! h
    have z : X = 0 := by
      ext i j
      have a : ‖X i j‖^2 ≤ power X := by
        unfold power
        exact le_trans (single_le_sum (f := fun k => ‖X k j‖^2)
          (fun _ _ => by positivity) (mem_univ i))
          (single_le_sum (f := fun k => ∑ l, ‖X l k‖^2)
          (fun _ _ => by positivity) (mem_univ j))
      rw [Matrix.zero_apply,← norm_eq_zero]
      nlinarith [norm_nonneg (X i j)]
    have tr := d.2
    simp [z] at tr
  unfold weight
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) (purity d)⟩

theorem echo {t c : ℝ} (lo : 0 ≤ t) (hi : t < 1) (X : ℕ → Matrix S S ℂ)
    (states : ∀ i, density (X i))
    (smooth : ∀ i, log (weight (X i)) ≤ t * (log (weight (X (i+1))) + c)) :
    weight (X 0) ≤ exp (budget t c) := by
  rw [← log_le_iff_le_exp (bounds (states 0)).1]
  exact forever (D := log (Fintype.card S)) lo hi (fun i => log (weight (X i))) smooth
    (fun i => log_le_log (bounds (states i)).1 (bounds (states i)).2)

theorem initial {t c : ℝ} (lo : 0 ≤ t) (hi : t < 1) (X Y : ℕ → Matrix S S ℂ)
    (dx : ∀ i, density (X i)) (dy : ∀ i, density (Y i))
    (sx : ∀ i, log (weight (X i)) ≤ t * (log (weight (X (i+1))) + c))
    (sy : ∀ i, log (weight (Y i)) ≤ t * (log (weight (Y (i+1))) + c))
    (live : 0 < weight (X 0 - Y 0)) :
    log (weight (X 0 - Y 0)/4) ≤ budget t c := by
  rw [log_le_iff_le_exp (by positivity)]
  linarith [pair (X 0) (Y 0),echo lo hi X dx sx,echo lo hi Y dy sy]

/- A unit-trace state has weight dim times the unnormalized entry sum.
   Passing to normalized powers changes both sides by the same constant. -/
omit [DecidableEq S] in
theorem convert (X : Matrix S S ℂ) :
    weight X = (Fintype.card S : ℝ)^2 * normalized X := by
  unfold weight normalized
  have ne : (Fintype.card S : ℝ) ≠ 0 := by positivity
  field_simp

variable {F R : Type} [Fintype F] [Fintype R] [Nonempty F] [Nonempty R]
    [DecidableEq F] [DecidableEq R]

theorem delivery {D : Matrix F F ℂ} (h : density D) (X U : AgeChannel.Box F R)
    (unit : Uᴴ * U = 1) (k : ℕ) (dim : Fintype.card F = 2^k)
    (dx : density X) (dy : density (U * fresh D X * Uᴴ)) :
    log (weight (U * fresh D X * Uᴴ)) ≤ log (weight X) + k * log 2 := by
  have pos (A : AgeChannel.Box F R) (d : density A) : 0 < normalized A := by
    have a := (bounds d).1
    rw [convert] at a
    exact pos_of_mul_pos_right a (by positivity)
  have a := PortPower.logarithmic h X U unit k dim (pos _ dy)
  rw [convert,convert, log_mul (by positivity) (pos _ dy).ne',
    log_mul (by positivity) (pos _ dx).ne']
  linarith

theorem received {t : ℝ} (lo : 0 ≤ t) (hi : t < 1) (k : ℕ)
    (dim : Fintype.card F = 2^k)
    (X : ℕ → AgeChannel.Box F R) (D : ℕ → Matrix F F ℂ) (U : ℕ → AgeChannel.Box F R)
    (states : ∀ i, density (X i)) (inputs : ∀ i, density (D i))
    (unit : ∀ i, (U i)ᴴ * U i = 1)
    (live : ∀ i, density (U i * fresh (D i) (X (i+1)) * (U i)ᴴ))
    (noise : ∀ i, log (weight (X i)) ≤
      t * log (weight (U i * fresh (D i) (X (i+1)) * (U i)ᴴ))) :
    weight (X 0) ≤ exp (budget t (k * log 2)) := by
  apply echo lo hi X states
  intro i
  exact (noise i).trans (mul_le_mul_of_nonneg_left
    (delivery (inputs i) _ _ (unit i) k dim (states (i+1)) (live i)) lo)

theorem suffix {T : ℕ} (pos : 0 < T) (dist h supply : ℕ → ℝ)
    {A B t c : ℝ} (a : 0 < A) (b : 0 ≤ B) (lo : 0 ≤ t) (hi : t < 1)
    (X Y : ℕ → Matrix S S ℂ)
    (dx : ∀ i, density (X i)) (dy : ∀ i, density (Y i))
    (sx : ∀ i, log (weight (X i)) ≤ t * (log (weight (X (i+1))) + c))
    (sy : ∀ i, log (weight (Y i)) ≤ t * (log (weight (Y (i+1))) + c))
    (live : 0 < weight (X 0 - Y 0)) (zero : h 0 = log (weight (X 0 - Y 0)/4))
    (start : dist 0 ≤ 1) (finish : 0 ≤ dist T)
    (smooth : ∀ i < T, h (i+1) ≤ t * (h i + (supply i - supply (i+1))))
    (loss : ∀ i < T, A * exp (-B * (h i + (supply i - supply (i+1)))) ≤
        dist i - dist (i+1)) :
    T * log (A*T) ≤ B/(1-t) * ((supply 0 - supply T) + budget t c - h T) := by
  apply (ReservoirLimit.ceiling pos dist h supply a b hi start finish smooth loss).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg b (by linarith))
  linarith [initial lo hi X Y dx dy sx sy live]

#print axioms past
#print axioms forever
#print axioms pair
#print axioms bounds
#print axioms echo
#print axioms initial
#print axioms convert
#print axioms delivery
#print axioms received
#print axioms suffix
end PortHistory
