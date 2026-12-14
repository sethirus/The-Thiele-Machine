import MaskCap

/- The exponential mask sums reduce to n+1 terms. This form also
   allows a threshold chosen for a different, wider slot. -/
noncomputable section
open Majority MaskCap Finset
namespace MaskCount

def quarter : Prob := ⟨1/4,by constructor <;> norm_num⟩
variable {n : ℕ}

theorem actual (m : Word n) :
    weight quarter m = 3^(n-m.card) / 4^n := by
  have e : m.card ≤ n := by simpa using card_le_univ m
  change (1/4:ℝ)^m.card * (1-1/4)^(n-m.card) = _
  rw [show (1:ℝ)-1/4=3/4 by norm_num, div_pow,div_pow,
    div_mul_div_comm,one_pow,one_mul,← pow_add,Nat.add_sub_of_le e]

theorem uniform (m : Word n) : weight (1/2) m = 1/2^n := by
  have e : m.card ≤ n := by simpa using card_le_univ m
  rw [weight, show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,Nat.add_sub_of_le e,div_pow,one_pow]

theorem count (f : ℕ → ℝ) :
    (∑ m ∈ (univ : Word n).powerset, f m.card) =
    ∑ i ∈ range (n+1), (n.choose i:ℝ) * f i := by
  rw [sum_powerset_apply_card]
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem table (s : ℝ) (n : ℕ) :
    common quarter s n = ∑ i ∈ range (n+1),
      (n.choose i:ℝ) * min (3^(n-i) / 4^n) (s / 2^n) := by
  rw [common,← Mask.all]
  simp only [actual,uniform,← mul_div_assoc,mul_one]
  exact count (fun i => min (3^(n-i) / 4^n) (s / 2^n))

theorem tail (n : ℕ) :
    Majority.failure quarter n = ∑ i ∈ range (n+1),
      (n.choose i:ℝ) * (if n < 2*i then 3^(n-i) / 4^n else 0) := by
  rw [Majority.failure,sum_filter]
  simp only [actual]
  exact count (fun i => if n < 2*i then 3^(n-i) / 4^n else 0)

theorem watch (n t : ℕ) (s : ℝ) (hs : 0 ≤ s) (a : ℕ → Alarm.Card)
    (width : ∀ j < t, (a j).n = n) :
    (t:ℝ)*(common quarter s n-s/2) ≤ Alarm.errors quarter a t := by
  have h (j : ℕ) (hj : j ∈ range t) :
      common quarter s n - s/2 ≤ Alarm.falseAlarm quarter (a j) := by
    simpa only [width j (mem_range.mp hj)] using MaskCap.card (p := quarter) hs (a j)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum h

theorem ring (n t : ℕ) (odd : Odd n) :
    Alarm.errors quarter (fun _ => Alarm.block odd) t = (t:ℝ) * Majority.failure quarter n := by
  simp [Alarm.errors,Alarm.risk]

#print axioms actual
#print axioms uniform
#print axioms count
#print axioms table
#print axioms tail
#print axioms watch
#print axioms ring
end MaskCount
