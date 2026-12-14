import TransportGain

/- Average over one coordinate sign at a time. The averaging operator
   never touches the diagonal, including the two off-block diagonals. -/
noncomputable section
open Matrix AxesGain SignGain CornerGain
open scoped ComplexOrder MatrixOrder
namespace PinchGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

def signs (k : n) : Mat := diagonal (fun i => if k = i then -1 else 1)

omit [Fintype n] in
lemma symm (k : n) : (signs k)ᴴ = signs k := by
  simp [signs, diagonal_conjTranspose]
  intro i; split <;> simp

lemma twice (k : n) : signs k * signs k = 1 := by
  rw [signs, diagonal_mul_diagonal]
  have e : (fun i => (if k = i then -1 else 1 : ℂ) * (if k = i then -1 else 1)) =
      (fun _ => 1) := by funext i; split <;> simp
  rw [e, diagonal_one]

def U (k : n) : unitary Big := by
  refine ⟨both (signs k) (signs k), ?_⟩
  constructor <;> simp [both, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    symm, fromBlocks_multiply, twice, fromBlocks_one]

def turn (k : n) (A : Mat) := signs k * A * signs k

theorem move (k : n) (A B : Mat) :
    axes (U k) (both A B) = both (turn k A) (turn k B) := by
  simp [axes, U, turn, both, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    symm, fromBlocks_multiply]

lemma stay (k : n) (c : n → ℂ) : turn k (diagonal c) = diagonal c := by
  ext i j
  simp only [turn, signs, mul_diagonal, diagonal_apply]
  split <;> subst_vars <;> split_ifs <;> simp_all

theorem fixed (k : n) (c d : n → ℂ) :
    axes (U k) (ends (diagonal c) (diagonal d)) = ends (diagonal c) (diagonal d) := by
  simp [axes, U, both, ends, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    symm, fromBlocks_multiply]
  exact ⟨stay k c, stay k d⟩

def mask (s : Finset n) (A : Mat) : Mat :=
  Matrix.of fun i j => if i = j ∨ (i ∉ s ∧ j ∉ s) then A i j else 0

omit [Fintype n] in
lemma empty (A : Mat) : mask ∅ A = A := by ext i j; simp [mask]

lemma full (A : Mat) : mask Finset.univ A = diagonal (fun i => A i i) := by
  ext i j
  by_cases h : i = j <;> simp [mask, h]

lemma average (s : Finset n) (k : n) (A : Mat) :
    (1/2 : ℝ) • mask s A + (1/2 : ℝ) • turn k (mask s A) = mask (insert k s) A := by
  ext i j
  simp only [turn, signs, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, mul_diagonal,
    diagonal_mul, mask, Matrix.of_apply, Finset.mem_insert]
  push_cast
  by_cases e : i = j
  · subst j; simp; split_ifs <;> ring
  by_cases a : k = i
  · subst k; simp [e, Ne.symm e]; split_ifs <;> ring
  by_cases b : k = j
  · subst k; simp [e, Ne.symm e]
  simp [a, b, Ne.symm a, Ne.symm b, e]
  split_ifs <;> ring

#print axioms move
#print axioms fixed
#print axioms full
#print axioms average
end PinchGain
