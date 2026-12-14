import ReadAllowance

/- The forward calculation retains exactly the same mixed-state discount
   as the negative-power calculation on lamps. -/
noncomputable section
open Matrix Real Finset ReadPower ReadAllowance WireGauge SignalPort AgeState
open scoped MatrixOrder ComplexOrder
namespace ReadPrice
variable {F R : Type} [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R]
local notation "Left" => Matrix F F ℂ
local notation "Right" => Matrix R R ℂ
local notation "Box" => Matrix (F × R) (F × R) ℂ

def cost (D : Left) (r : ℝ) :=
  (1-r)/r * log (Fintype.card F) - (1/r) * log (power D r)

theorem discount {D : Left} (d : density D) {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    cost D r ≤ (1-r)/r * log (Fintype.card F) := by
  exact sub_le_self _ (mul_nonneg (by positivity) (log_nonneg (total d lo hi)))

theorem agrees (D : Left) (r : ℝ) (lo : 0 < r) :
    let b := (1-r)/r
    cost D r = b * log (Fintype.card F) - (1+b) * log (power D r) := by
  dsimp only [cost]
  rw [show 1 + (1-r)/r = 1/r by field_simp; ring]

variable [Nonempty F]
theorem price {D : Left} (d : density D) (U : Box) (u : Uᴴ * U = 1)
    {r : ℝ} (lo : 0 < r) (hi : r < 1) :
    Pays (deliver D U) r (cost D r) := by
  intro X x
  let m := (Fintype.card F : ℝ)
  let n := (Fintype.card (F × R) : ℝ)
  have a : 0 < m := by unfold m; positivity
  have b := rpow_pos_of_pos a (1-r)
  have h : power D r / m^(1-r) * power X r ≤ power (deliver D U X) r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ b,mul_comm (power (deliver D U X) r)]
    exact ReadDiscard.replace x d.1 U u lo hi
  have pp : 0 < power D r := zero_lt_one.trans_le (total d lo hi)
  have e : exp (-cost D r) = (power D r / m^(1-r))^(1/r) := by
    rw [rpow_def_of_pos (div_pos pp b), log_div pp.ne' b.ne', log_rpow a, cost]
    congr 1
    dsimp [m]
    ring
  have g := div_le_div_of_nonneg_right h (show 0 ≤ n by unfold n; positivity)
  rw [mul_div_assoc] at g
  rw [e]
  change _ * (power X r / n)^(1/r) ≤ (power (deliver D U X) r / n)^(1/r)
  have left := div_nonneg (ReadPower.nonneg x r) (show 0 ≤ n by unfold n; positivity)
  rw [← mul_rpow (div_pos pp b).le left]
  exact rpow_le_rpow (mul_nonneg (div_pos pp b).le left) g (by positivity)

theorem wires {D : Left} (d : density D) (U : Box) (u : Uᴴ * U = 1)
    {r : ℝ} (lo : 0 < r) (hi : r < 1) {k : ℕ} (dim : Fintype.card F = 2^k) :
    Pays (deliver D U) r ((1-r)/r * (k * log 2)) := by
  apply more (price d U u lo hi)
  simpa only [dim,Nat.cast_pow,Nat.cast_ofNat,log_pow] using discount d lo hi

end ReadPrice
#print axioms ReadPrice.discount
#print axioms ReadPrice.agrees
#print axioms ReadPrice.price
#print axioms ReadPrice.wires
