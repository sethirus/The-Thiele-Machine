import Fixed

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open HermitianMat Reflect Series Fixed
namespace Cost
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem carry (m t : Mirror A) (x : MState A)
    (a : m.U*t.U = t.U*m.U) (h : x.M.conj m.U = x.M) :
    (step fair t x).M.conj m.U = (step fair t x).M := by
  apply (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0))
  dsimp only
  rw [double,twice,map_add,conj_conj,a,← conj_conj,h]

def compatible (l : List (Mirror A)) :=
  ∀ m ∈ l, ∀ t ∈ l, m.U*t.U = t.U*m.U

theorem holds (x : MState A) (l : List (Mirror A)) (ok : compatible l)
    (m : Mirror A) (a : m ∈ l) : (run fair x l).M.conj m.U = (run fair x l).M := by
  induction l with
  | nil => simp at a
  | cons t l ih =>
    rcases List.mem_cons.mp a with h|h
    · subst m; exact fixed t (run fair x l)
    exact carry m t _ (ok m a t (by simp))
      (ih (fun i hi j hj => ok i (by simp [hi]) j (by simp [hj])) h)

theorem saved (x z : MState A) (l : List (Mirror A))
    (h : ∀ m ∈ l, z.M.conj m.U = z.M) :
    ⟪(run fair x l).M,z.M.log⟫ = ⟪x.M,z.M.log⟫ := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    exact (pair m (run fair x l) z (h m (by simp))).trans (ih (fun t ht => h t (by simp [ht])))

theorem shortage (x : MState A) (l : List (Mirror A)) (ok : compatible l) :
    (qRelativeEnt x (run fair x l)).toEReal = ((Sᵥₙ (run fair x l)-Sᵥₙ x : ℝ) : EReal) := by
  have a := saved x _ l (holds x l ok)
  rw [qRelativeEnt_ker (support x l),inner_sub_right,← a,Site.flip,Site.flip]
  congr 1
  ring

variable [Nonempty A]
theorem bound {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (x : MState A) (l : List (Mirror A)) (ok : compatible l) :
    (qRelativeEnt (run fair x l) (run p x l)).toEReal ≤
      (Uniform.K p : EReal) * (qRelativeEnt x (run fair x l)).toEReal := by
  rw [shortage x l ok,← EReal.coe_mul]
  exact series hp half x l
#print axioms holds
#print axioms shortage
#print axioms bound
end Cost
