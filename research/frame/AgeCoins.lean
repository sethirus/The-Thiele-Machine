import AgeTable

/- Derive the count kernel from individual flips. For each input bit
   nineteen equiprobable faces keep it, one changes it. -/
noncomputable section
open Finset Ages AgeTable
namespace AgeCoins

def ones : List Bool → ℕ
  | [] => 0
  | b :: xs => ones xs + b.toNat

def faces : List Bool → (List Bool → ℝ) → ℝ
  | [], f => f []
  | b :: xs, f => faces xs (fun ys => 19*f (b :: ys) + f ((!b) :: ys))

def ways (n h j : ℕ) := total (fun t =>
  if t ≤ j then choose h t * choose (n-h) (j-t) * 19^(t+(n-h-(j-t))) else 0) 16

def identity (n h : ℕ) (b : Bool) : Bool :=
  let u := if b then 19 else 1
  let v := if b then 1 else 19
  let w := ways (n+1) (h+b.toNat)
  w 0 == v * ways n h 0 &&
  w (n+1) == u * ways n h n &&
  (List.range n).all (fun i => w (i+1) == v * ways n h (i+1) + u * ways n h i)

set_option maxRecDepth 8192
theorem coefficients :
    (List.range 15).all (fun n => (List.range (n+1)).all
        (fun h => identity n h false && identity n h true)) = true := by
  decide +kernel

theorem ends : (List.range 16).all (fun i =>
    nextCount 0 i == young 0 i && nextCount 15 i == young 1 i) = true := by
  decide +kernel

theorem valid (xs : List Bool) : ones xs ≤ xs.length := by
  induction xs with
  | nil => simp [ones]
  | cons b xs ih => cases b <;> simp [ones] <;> omega

theorem face_step {n h : ℕ} (hn : n < 15) (hh : h ≤ n) (b : Bool) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), (ways n h i : ℝ) *
        (19*f (i+b.toNat)+f (i+(!b).toNat))) =
    ∑ i ∈ range (n+1+1), (ways (n+1) (h+b.toNat) i : ℝ)*f i := by
  have z := List.all_eq_true.mp coefficients n (List.mem_range.mpr hn)
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp z h (List.mem_range.mpr (by omega)))
  have ok : identity n h b = true := by cases b; exact e.1; exact e.2
  unfold identity at ok
  dsimp only at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  let u : ℕ := if b then 19 else 1
  let v : ℕ := if b then 1 else 19
  let a (i : ℕ) := (ways n h i : ℝ)
  let w (i : ℕ) := (ways (n+1) (h+b.toNat) i : ℝ)
  have first : w 0 = v*a 0 := by unfold w v a; exact_mod_cast ok.1.1
  have last : w (n+1) = u*a n := by unfold w u a; exact_mod_cast ok.1.2
  have mid (i : ℕ) (lt : i < n) : w (i+1) = v*a (i+1)+u*a i := by
    unfold w v u a
    exact_mod_cast ok.2 i lt
  have eq (i : ℕ) : a i * (19*f (i+b.toNat)+f (i+(!b).toNat)) =
      v*a i*f i+u*a i*f (i+1) := by
    cases b <;> simp [v,u] <;> ring
  change (∑ i ∈ range (n+1), a i * _) = ∑ i ∈ range (n+1+1), w i*f i
  simp_rw [eq]
  rw [sum_add_distrib,sum_range_succ' (fun i => v*a i*f i),sum_range_succ,
    sum_range_succ (fun i => w i*f i),sum_range_succ' (fun i => w i*f i),first,last]
  have m : ∑ i ∈ range n, w (i+1)*f (i+1) =
      ∑ i ∈ range n, (v*a (i+1)*f (i+1)+u*a i*f (i+1)) := by
    apply sum_congr rfl
    intro i hi
    rw [mid i (mem_range.mp hi), add_mul]
  rw [m,sum_add_distrib]
  ring

theorem compress (xs : List Bool) (small : xs.length ≤ 15) (f : ℕ → ℝ) :
    faces xs (fun ys => f (ones ys)) =
    ∑ i ∈ range (xs.length+1), (ways xs.length (ones xs) i : ℝ)*f i := by
  induction xs generalizing f with
  | nil =>
    have base : ways 0 0 0 = 1 := by decide +kernel
    simp [faces,ones,base]
  | cons b xs ih =>
    simp only [List.length_cons] at small
    rw [faces,List.length_cons,ones]
    exact (ih (by omega) (fun i => 19*f (i+b.toNat) + f (i+(!b).toNat))).trans
      (face_step (by omega) (valid xs) b f)

#print axioms coefficients
#print axioms ends
#print axioms face_step
#print axioms compress
end AgeCoins
