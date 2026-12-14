import TwoWires
import Bank
import OrbitDrawers

/- Positions 0, 5 and 6 are in the sign basis. Map both codewords
   to the physical wires and carry the last phase change through
   the isometry. No commutation premise is used. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest OrbitSigns TwoWires Finset
namespace TwoCode

def letters (j : Fin 4) : Majority.Word 2 :=
  if j=0 then ∅ else if j=1 then {1} else if j=2 then {0} else univ
def A : Matrix (Wire 2) (Fin 4) ℂ := Matrix.of fun x i => (Vote.column (letters i) x : ℂ)
def C : Matrix (Fin 4) Safe ℂ := Matrix.of fun i b => (code (Bank.bit b) i : ℂ)

theorem frame : Aᴴ * A = 1 := by
  have inj : Function.Injective letters := by decide
  ext i j
  simp only [A,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,Vote.orthogonal,
    inj.eq_iff,Matrix.one_apply]
  split <;> simp

theorem columns : Cᴴ * C = 1 := by
  ext i j
  simp only [C,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def,
    Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,codewords,
    Equiv.apply_eq_iff_eq,Matrix.one_apply]
  split <;> simp

def enc := Bank.iso (A*C) (Bank.compose A C frame columns)
def U := Bank.pick Bank.bit.symm ⊗ₖ A
def V := Bank.pick Bank.bit ⊗ₖ C

theorem unit : Uᴴ * U = 1 := by
  rw [U, Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Bank.picked Bank.bit.symm.injective,frame,Matrix.one_kronecker_one]

theorem factor : U*V = (1 : Matrix Safe Safe ℂ) ⊗ₖ (A*C) := by
  have e : Bank.pick Bank.bit.symm * Bank.pick Bank.bit = 1 := by
    ext i j
    rw [Bank.select]
    simp [Bank.pick,Matrix.one_apply]
  rw [U,V,← Matrix.mul_kronecker_mul,e]

def cast (T : Matrix Label Label ℝ) : Matrix Label Label ℂ := T.map Complex.ofReal

theorem table : V*(bell Safe).mat*Vᴴ = cast X := by
  ext i j
  have e (a : Bool) (x : Safe) : a = Bank.bit x ↔ x = Bank.bit.symm a := by
    rw [Equiv.eq_symm_apply,eq_comm]
  simp only [V, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Bank.pick, Matrix.of_apply, e, swap safe_two, Prod.ext_iff,
    Prod.fst_swap, Prod.snd_swap, ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    apply_ite (star : ℂ → ℂ), star_zero,Finset.sum_ite_eq',
    mem_univ,if_true]
  simp [C,cast,X,swapSafe,state,amplitude,div_mul_div_comm,
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem first : (pt (OrbitReserve.start enc)).mat = U * cast X * Uᴴ := by
  rw [OrbitReserve.start, ← PairTest.channel]
  change (MatrixMap.id Safe ℂ ⊗ₖₘ MatrixMap.conj (A*C)) (bell Safe).mat = _
  rw [← MatrixMap.congruence_one_eq_id,MatrixMap.conj_kron]
  change ((1 : Matrix Safe Safe ℂ) ⊗ₖ (A*C)) * (bell Safe).mat * ((1 : Matrix Safe Safe ℂ) ⊗ₖ (A*C))ᴴ = _
  rw [← factor,← table,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#print axioms frame
#print axioms columns
#print axioms unit
#print axioms factor
#print axioms table
#print axioms first
end TwoCode
noncomputable section
open scoped Matrix ComplexOrder
open PairTest OrbitSigns TwoWires Finset TwoCode
namespace TwoFlip
def right : CubeLaw.Bits 2 := ![false,true]

theorem change (x : Wire 2) (i : Fin 4) :
    word right x * Vote.column (letters i) x =
      Vote.column (letters (![1,0,3,2] i)) x := by
  have mark : ∀ k : Fin 4, ∀ j : Fin 2,
      decide (j ∈ letters (![1,0,3,2] k)) = xor (decide (j ∈ letters k)) (right j) := by decide
  unfold word Vote.column
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have h := mark i j
  by_cases a : j ∈ letters i <;> cases b : right j <;>
    by_cases c : j ∈ letters (![1,0,3,2] i) <;>
    cases x j <;> simp [OrbitSigns.sign,Vote.sign,a,b,c,neg_div] at h ⊢

def P := Bank.pick flip

theorem shifted : Z right * U = U * P := by
  ext x y
  rw [P,Bank.select,Z, Matrix.diagonal_mul]
  simp only [U,Matrix.kroneckerMap_apply,A,Matrix.of_apply,TwoWires.flip]
  rw [mul_left_comm,← Complex.ofReal_mul,change]

theorem renamed : P * TwoCode.cast X * Pᴴ = TwoCode.cast Y := by
  have e (i j : Label) : i = flip j ↔ j = flip i := by
    constructor <;> rintro rfl <;> rw [involution]
  ext i j
  simp only [P, Bank.pick, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    e i, e j, apply_ite (star : ℂ → ℂ),star_one,star_zero,ite_mul,mul_ite,
    one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  rfl

theorem second :
    (shift right (pt (OrbitReserve.start enc))).mat = U * TwoCode.cast Y * Uᴴ := by
  rw [shift,HermitianMat.conj_apply_mat, first, ← Matrix.mul_assoc,← Matrix.mul_assoc,
    shifted, Matrix.mul_assoc _ _ (Z right)ᴴ,← Matrix.conjTranspose_mul,shifted,
    ← renamed,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem distinct :
    ¬Commute (TwoCode.cast X) (TwoCode.cast Y) := by
  intro h
  apply TwoWires.distinct
  unfold Commute SemiconjBy
  ext i j
  apply Complex.ofReal_injective
  have d := congrArg (fun M : Matrix Label Label ℂ => M i j) h.eq
  simpa [TwoCode.cast,Matrix.mul_apply] using d

theorem example_fails : ¬ Meet.agree (pt (OrbitReserve.start enc)) := by
  intro h
  have z (X : Spill.H (Space 2)) : shift (fun _ => false) X = X := by
    apply HermitianMat.ext
    ext i j
    rw [OrbitSigns.entry]
    simp [word,OrbitSigns.sign]
  have c := (h (fun _ => false) right).eq
  rw [z,second,first] at c
  have e := congrArg (fun T : Matrix (Space 2) (Space 2) ℂ => Uᴴ*T*U) c
  have mul (B D : Matrix Label Label ℂ) :
      Uᴴ*(U*B*Uᴴ*(U*D*Uᴴ))*U = B*D := by
    simp only [Matrix.mul_assoc,unit,Matrix.mul_one]
    rw [← Matrix.mul_assoc,unit,Matrix.one_mul,← Matrix.mul_assoc Uᴴ,unit,Matrix.one_mul]
  dsimp only at e
  rw [mul,mul] at e
  exact distinct e

#print axioms change
#print axioms shifted
#print axioms renamed
#print axioms second
#print axioms distinct
#print axioms example_fails
end TwoFlip
