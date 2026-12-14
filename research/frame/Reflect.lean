import Axes

noncomputable section
open scoped Matrix ComplexOrder MatrixMap
open QuantumMemory SealedMemory Axes
namespace Reflect
variable {A : Type*} [Fintype A] [DecidableEq A]

structure Mirror (A : Type*) [Fintype A] [DecidableEq A] where
  U : Matrix A A ℂ
  h : U.IsHermitian
  sq : U*U = 1

def action (p : Prob) (m : Mirror A) (x y : MState A) : Prop :=
  y.m = (1-(p:ℝ):ℂ) • x.m + ((p:ℝ):ℂ) • (m.U*x.m*m.U)

theorem aligned (b : A → Bool) (p : Prob) (x : MState A) :
    (phase p b x).m = (1-(p:ℝ):ℂ) • x.m + ((p:ℝ):ℂ) • (sign b*x.m*sign b) := by
  ext i j
  rw [phase_entries, Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,sign,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases e : b i <;> cases f : b j <;> simp <;> ring

theorem carries (m : Mirror A) (p : Prob) (V : Matrix A A ℂ) (b : A → Bool)
    (l : Vᴴ * V = 1) (a : V*m.U*Vᴴ = sign b) (x y : MState A) :
    action p m x y ↔ put V l y = phase p b (put V l x) := by
  have k : V*m.U*Vᴴ * (V*x.m*Vᴴ) * (V*m.U*Vᴴ) = V*(m.U*x.m*m.U)*Vᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V,l, Matrix.one_mul]
  have e : (phase p b (put V l x)).m =
      V*((1-(p:ℝ):ℂ) • x.m + ((p:ℝ):ℂ) • (m.U*x.m*m.U))*Vᴴ := by
    rw [aligned,← a,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul]
    change _ • (V*x.m*Vᴴ) + _ • (V*m.U*Vᴴ * (V*x.m*Vᴴ) * (V*m.U*Vᴴ)) = _
    rw [k]
  constructor
  · intro d
    apply MState.ext
    apply HermitianMat.ext
    change V*y.m*Vᴴ = _
    rw [MState.mat_M,e,d]
  · intro d
    have u := congrArg MState.m d
    rw [e] at u
    have left (z : Matrix A A ℂ) : Vᴴ*(V*z*Vᴴ)*V = z := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.one_mul,Matrix.mul_assoc,l,Matrix.mul_one]
    have z := congrArg (fun X => Vᴴ * X * V) u
    dsimp only at z
    change Vᴴ*(V*y.m*Vᴴ)*V = _ at z
    rwa [left,left] at z

theorem exists_output (m : Mirror A) (p : Prob) (x : MState A) : ∃ y, action p m x y := by
  obtain ⟨V,b,l,r,a⟩ := basis m.U m.h m.sq
  let z := phase p b (put V l x)
  refine ⟨get V r z,(carries m p V b l a x _).mpr ?_⟩
  apply MState.ext
  apply HermitianMat.ext
  change V*(Vᴴ*z.m*(Vᴴ)ᴴ)*Vᴴ = z.m
  rw [Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,r,
    Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]
#print axioms carries
#print axioms exists_output
end Reflect
