import DeskResolvent

noncomputable section
open DeskPolicy DeskRate DeskDiscount DeskProfile DeskGrowth DeskWave DeskShape
open DeskResolvent OutsideRoom Finset Real Filter
open scoped Topology
namespace DeskSeries
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {D : Finset S} {f : I → S → S} {k : I → ℕ}
  {p : S → Option I} {d : ℕ} {C : ℕ → S → ℝ} {R : S → ℝ} {a : ℝ}

def weight (a x : ℝ) (d j : ℕ) := x^(d-j) * a^j
def col (a x : ℝ) (d : ℕ) (C : ℕ → S → ℝ) (y : S) :=
  ∑ j ∈ range (d+1), weight a x d j * C j y

omit [Fintype I] in
theorem collect (f : I → S → S) (k : I → ℕ) (y : S) (i : Option I)
    (a x : ℝ) (d : ℕ) (C : ℕ → S → ℝ) :
    pick f k y i (col a x d C) =
      ∑ j ∈ range (d+1), weight a x d j * pick f k y i (C j) := by
  cases i with
  | none => rfl
  | some i =>
    simp only [pick,DeskPolicy.row,col]
    rw [sum_comm,div_eq_mul_inv,sum_mul]
    simp_rw [← mul_sum,div_eq_mul_inv,mul_assoc]

theorem weighted (h : Shape D f k a p d C R) (x : ℝ) (y : S) :
    (a+x) * col a x d C y =
      pick f k y (p y) (col a x d C) + x^(d+1) * C 0 y := by
  have eq : x * col a x d C y =
      (∑ j ∈ range (d+1), weight a x d j * (a * C (j+1) y)) + x^(d+1) * C 0 y := by
    rw [col,sum_range_succ',sum_range_succ (f := fun j => weight a x d j * (a * C (j+1) y)),
      h.endC,mul_zero,mul_zero,add_zero,mul_add,mul_sum]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have lt := mem_range.mp hj
      unfold weight
      rw [show d-j = d-(j+1)+1 by omega,pow_succ,pow_succ]
      ring
    · simp [weight,pow_succ]; ring
  rw [add_mul,eq,collect,← add_assoc]
  unfold col
  rw [mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [h.step _ (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

theorem best (h : Shape D f k a p d C R) (pa : 0 < a) {x : ℝ} (px : 0 < x)
    (y : S) (i : Option I) :
    pick f k y i (col a x d C) ≤ pick f k y (p y) (col a x d C) := by
  rw [collect,collect]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (h.all _ (Nat.le_of_lt_succ (mem_range.mp hj)) y i) (by unfold weight; positivity)

theorem constant (h : Shape D f k a p d C R) (pa : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ y,
      a^d * C d y ≤ col a x d C y ∧
      col a x d C y + x^(d+1)*R y ≤ K ∧ C 0 y ≤ K := by
  let cost (y) := col a 1 d C y + R y
  have nn (y) : 0 ≤ cost y := add_nonneg
    (sum_nonneg fun j _ => mul_nonneg (by unfold weight; positivity) (h.lo _ _)) (h.base _)
  refine ⟨1 + ∑ y, cost y,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun y _ => nn y),?_⟩
  intro x px small y
  have cap : cost y ≤ 1 + ∑ y, cost y := (single_le_sum (f := cost)
    (fun y _ => nn y) (mem_univ y)).trans (le_add_of_nonneg_left zero_le_one)
  have lead (t : ℝ) (pt : 0 < t) (j) (hj : j ≤ d) :
      weight a t d j * C j y ≤ col a t d C y :=
    single_le_sum (f := fun j => weight a t d j * C j y) (fun _ _ =>
      mul_nonneg (by unfold weight; positivity) (h.lo _ _))
      (mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨by simpa [weight] using lead x px d le_rfl,le_trans ?_ cap,le_trans ?_ cap⟩
  · apply add_le_add
    · apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ px.le small _) (pow_nonneg pa.le _)) (h.lo _ _)
    · exact mul_le_of_le_one_left (h.base _) (pow_le_one₀ px.le small)
  · exact le_trans (by simpa [weight] using lead 1 one_pos 0 (Nat.zero_le _))
      (le_add_of_nonneg_right (h.base _))

end DeskSeries
#print axioms DeskSeries.collect
#print axioms DeskSeries.weighted
#print axioms DeskSeries.best
#print axioms DeskSeries.constant
