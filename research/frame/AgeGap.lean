import AgeTable

/- Prove the long-time score separation from the integer row checks.
   The two initial distributions need never be conditioned on success. -/
noncomputable section
open Ages AgeTable
namespace AgeGap

def retention : ℝ := (D - decay : ℕ) / (D:ℝ)
def gap (n : ℕ) : ℝ := (run 1 n (lift score) - run 0 n (lift score)) / (2*D)

theorem start : 999997/1000000 < gap 0 := by
  rw [gap, run, run, start_sum, start_sum]
  have d : 0 < (D:ℝ) := by norm_num [D]
  have p : (2:ℝ)*999997*D*20^15 + 1000000*init 0 score < 1000000*init 1 score := by
    exact_mod_cast first_gap
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem check (h b : ℕ) (ok : good h b) :
    retention * lift score h b + ((decay:ℝ)-4) ≤ step (lift score) h b ∧
    step (lift score) h b ≤ retention * lift score h b + ((decay:ℝ)+4) := by
  have a := List.all_eq_true.mp all_rows h (List.mem_range.mpr ok.1)
  have z : verify h b = true := by
    obtain ⟨_,hb⟩ := ok
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp a).1
    · exact (Bool.and_eq_true_iff.mp a).2
  unfold verify at z
  dsimp only at z
  have e := of_decide_eq_true z
  have u := Nat.cast_le (α := ℝ) |>.mpr e.1
  have l := Nat.cast_le (α := ℝ) |>.mpr e.2.1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at u l
  rw [step_sum]
  change retention * (score h b : ℝ) + _ ≤ (expectation h b : ℝ)/20^30 ∧
    (expectation h b : ℝ)/20^30 ≤ retention * (score h b : ℝ) + _
  unfold retention
  have d : 0 < (D:ℝ) := by norm_num [D]
  constructor <;> field_simp <;> linarith

theorem limits : 0 < retention ∧ retention ≤ 1 := by
  norm_num [retention,D,decay]

theorem tick (n : ℕ) :
    retention * gap n - 4/(D:ℝ) ≤ gap (n+1) := by
  have a := law (b:=1) (by decide) n
  have b := law (b:=0) (by decide) n
  have l := a.1 (fun h v => retention * lift score h v + ((decay:ℝ)-4))
      (step (lift score)) (fun h v ok => (check h v ok).1)
  have u := b.1 (step (lift score)) (fun h v => retention * lift score h v + ((decay:ℝ)+4))
      (fun h v ok => (check h v ok).2)
  rw [a.2 retention ((decay:ℝ)-4) (lift score)] at l
  rw [b.2 retention ((decay:ℝ)+4) (lift score)] at u
  have d : 0 < (D:ℝ) := by norm_num [D]
  unfold gap
  simp only [run]
  field_simp
  linarith

theorem iterate_gap (n : ℕ) :
    retention^n * gap 0 - n * (4/(D:ℝ)) ≤ gap n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_trans _ (tick n)
    rw [pow_succ,Nat.cast_succ]
    have a := mul_le_mul_of_nonneg_left ih limits.1.le
    have b := mul_le_mul_of_nonneg_right limits.2
      (show 0 ≤ n * (4/(D:ℝ)) by positivity)
    linarith

theorem block_bound : 111/10000 < retention^32000000000 := by
  have d : 0 < (D:ℝ) := by norm_num [D]
  have u := one_add_mul_le_pow (show -2 ≤ -((decay:ℝ)/D) by norm_num [D,decay]) 32000000
  have a : ((D - 32000000 * decay : ℕ) : ℝ)/D ≤ retention^32000000 := by
    rw [show retention = 1 + -((decay:ℝ)/D) by norm_num [retention,D,decay]]
    exact le_trans (by norm_num [D,decay]) u
  rw [show 32000000000 = 32000000*1000 by decide, pow_mul]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) a 1000)
  rw [div_pow,div_lt_div_iff₀ (by norm_num) (by positivity)]
  have v := (Nat.cast_lt (α := ℝ)).mpr blocks
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at v
  rw [mul_comm (10000:ℝ)] at v
  exact v

theorem thirty_two_billion : 11/1000 < gap 32000000000 := by
  apply lt_of_lt_of_le _ (iterate_gap 32000000000)
  have h := mul_lt_mul_of_pos_right block_bound
      (show (0:ℝ) < 999997/1000000 by norm_num)
  have u := mul_lt_mul_of_pos_left start (lt_trans (by norm_num) block_bound)
  exact lt_sub_iff_add_lt.mpr (lt_trans (by norm_num [D]) (h.trans u))

def answer : Pay := fun h b => lift score h b / (2*D)

theorem legal (h b : ℕ) (ok : good h b) : 0 ≤ answer h b ∧ answer h b ≤ 1 := by
  have bound : (List.range 16).all (fun j =>
      decide (score j 0 ≤ 2*D ∧ score j 1 ≤ 2*D)) = true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp bound h (List.mem_range.mpr ok.1))
  obtain ⟨_,hb⟩ := ok
  have a : score h b ≤ 2*D := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact e.1
    · exact e.2
  have d : 0 < (D:ℝ) := by norm_num [D]
  unfold answer lift
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast a

theorem observable (n : ℕ) : run 1 n answer - run 0 n answer = gap n := by
  have e (b : ℕ) (ok : b < 2) :
      run b n answer = run b n (lift score)/(2*D) := by
    have t := (law ok n).2 (1/(2*D)) 0 (lift score)
    unfold answer
    simpa only [mul_one,add_zero,div_eq_inv_mul] using t
  rw [e 1 (by decide),e 0 (by decide),← sub_div]
  rfl

theorem long_read : 11/1000 <
    run 1 32000000000 answer - run 0 32000000000 answer := by
  rw [observable]
  exact thirty_two_billion

#print axioms legal
#print axioms observable
#print axioms long_read
#print axioms check
#print axioms start
#print axioms tick
#print axioms iterate_gap
#print axioms block_bound
#print axioms thirty_two_billion
end AgeGap
