import AgeNoise

/- Discard and replace the same input port before each fixed
   permutation. Use all qubits, including the outgoing ones. -/
noncomputable section
open Finset Matrix AgeRisk AgeNoise
namespace AgeChannel
variable {S I F R : Type} [Fintype S] [Fintype I]
  [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]

theorem total [DecidableEq I] (q : ℝ) (bits : S ≃ (I → Bool)) (a : S) : ∑ x, kernel q bits a x = 1 := by
  let f (i : I) (x : Bool) := prob q (xor (bits a i) x)
  have sum (i : I) : ∑ b, f i b = 1 := by
    cases e : bits a i <;> simp [f,e,prob] <;> ring
  calc
    _ = ∑ w : I → Bool, ∏ i, f i (w i) :=
      Equiv.sum_comp bits (fun w => ∏ i, f i (w i))
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : I => Bool) f).symm
    _ = 1 := by simp only [sum, prod_const_one]

omit [Fintype S] in
theorem common {q : ℝ} (lo : 0 < q) (hi : q < 1) (bits : S ≃ (I → Bool)) (a x : S) :
    ((1-q)/2)^Fintype.card I ≤ kernel q bits a x := by
  have c (b : Bool) : (1-q)/2 ≤ prob q b := by
    cases b <;> simp [prob]; linarith
  unfold kernel
  rw [← card_univ,← prod_const]
  exact prod_le_prod (fun _ _ => by linarith) (fun _ _ => c _)

abbrev Box (F R : Type) := Matrix (F × R) (F × R) ℂ
def install (z : F) (M : Box F R) : Box F R :=
  Matrix.of fun x y => if x.1 = z ∧ y.1 = z then
    ∑ b : F, M (b,x.2) (b,y.2) else 0

def reset (z : F) (p : F × R → ℝ) (x : F × R) :=
  if x.1 = z then ∑ b : F, p (b,x.2) else 0

omit [Fintype R] in
theorem replace (z : F) (p : F × R → ℝ) :
    install z (classical p) = classical (reset z p) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases e : a = z
  · subst a
    by_cases h : b = z
    · subst b
      by_cases j : x = y <;> simp [install,classical,reset,diagonal_apply,j]
    · simp [install,classical,reset,diagonal_apply,h,Ne.symm h]
  · simp [install,classical,reset,diagonal_apply,e]

variable (q : ℝ) (bits : F × R ≃ (I → Bool)) (g : Equiv.Perm (F × R))

def tick (z : F) (M : Box F R) :=
  layer q bits (unit g * install z M * (unit g)ᴴ)

def step (z : F) (p : F × R → ℝ) :=
  noisy q bits (fun a => reset z p (g.symm a))

theorem match_step (z : F) (p : F × R → ℝ) :
    tick q bits g z (classical p) = classical (step q bits g z p) := by
  rw [tick,replace,step,← AgeNoise.diagonal]
  congr 1
  ext x y
  rw [permute]
  simp [classical,diagonal_apply]

theorem run (zs : List F) (p : F × R → ℝ) :
    zs.foldl (fun M z => tick q bits g z M) (classical p) =
    classical (zs.foldl (fun a z => step q bits g z a) p) := by
  induction zs generalizing p with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons,match_step]
    apply ih

#print axioms total
#print axioms common
#print axioms replace
#print axioms match_step
#print axioms run
end AgeChannel
