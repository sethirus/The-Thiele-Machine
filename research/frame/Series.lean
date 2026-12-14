import Reflect

noncomputable section
open scoped Matrix ComplexOrder MatrixMap
open QuantumMemory SealedMemory Axes Reflect
namespace Series
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def fair : Prob := ⟨1/2, by constructor <;> norm_num⟩
def step (p : Prob) (m : Mirror A) (x : MState A) := Classical.choose (exists_output m p x)

theorem one {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (m : Mirror A) (x y : MState A) {c : ℝ} (h : (qRelativeEnt x y).toEReal ≤ (c : EReal)) :
    (qRelativeEnt (step fair m x) (step p m y)).toEReal ≤
      ((c + Uniform.K p*(Sᵥₙ (step fair m x)-Sᵥₙ x) : ℝ) : EReal) := by
  obtain ⟨V,b,l,r,a⟩ := basis m.U m.h m.sq
  have ax := (carries m fair V b l a x _).mp (Classical.choose_spec (exists_output m fair x))
  have ay := (carries m p V b l a y _).mp (Classical.choose_spec (exists_output m p y))
  change put V l (step fair m x) = _ at ax
  change put V l (step p m y) = _ at ay
  rw [fair,half_phase] at ax
  have e := Uniform.one hp half A b (put V l x) (put V l y) c (by rwa [keep V l r])
  rwa [← ax,← ay,keep V l r,price V l r,price V l r] at e

def run (p : Prob) (x : MState A) (l : List (Mirror A)) := l.foldr (step p) x

theorem series {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (x : MState A) (l : List (Mirror A)) :
    (qRelativeEnt (run fair x l) (run p x l)).toEReal ≤
      ((Uniform.K p*(Sᵥₙ (run fair x l)-Sᵥₙ x) : ℝ) : EReal) := by
  induction l with
  | nil =>
    change (qRelativeEnt x x).toEReal ≤ ((Uniform.K p*(Sᵥₙ x-Sᵥₙ x) : ℝ) : EReal)
    rw [qRelativeEnt_ker (le_refl x.M.ker)]
    simp
  | cons m l ih =>
    have k := one hp half m (run fair x l) (run p x l) ih
    apply k.trans
    apply EReal.coe_le_coe_iff.mpr
    change _ ≤ Uniform.K p*(Sᵥₙ (step fair m (run fair x l))-Sᵥₙ x)
    linarith
#print axioms one
#print axioms series
end Series
