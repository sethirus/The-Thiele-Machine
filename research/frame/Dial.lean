import Site
import Squeeze

noncomputable section
open scoped ComplexOrder RealInnerProductSpace
open QuantumMemory SealedMemory HermitianMat Bend
namespace Dial
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def dial (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) : Prob :=
  ⟨(1-z)/2, by constructor <;> linarith⟩

def delta (b : A → Bool) (x : MState A) := x.M - (bitPinch b x).M

theorem position (b : A → Bool) (x : MState A) {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    (phase (dial z lo hi) b x).M = (bitPinch b x).M + z • delta b x ∧
    (Site.turn b (phase (dial z lo hi) b x)).M = (bitPinch b x).M - z • delta b x := by
  have a := (Site.endpoints (dial z lo hi) b x).2.2
  rw [show 1-2*((dial z lo hi):ℝ) = z by change 1-2*((1-z)/2) = z; ring] at a
  exact ⟨a.1.symm,a.2.symm⟩

theorem wash (b : A → Bool) (x : MState A) :
    Site.turn b (bitPinch b x) = bitPinch b x ∧ phase (dial 1 zero_le_one le_rfl) b x = x := by
  constructor <;> apply MState.ext <;> apply HermitianMat.ext <;> ext i j : 1 <;>
    simp only [← half_phase,MState.mat_M,Site.turn,phase_entries,dial] <;>
    by_cases a : b i = b j <;> norm_num [a]

omit [Nonempty A] in
theorem score (x y : MState A) (pos : y.M.mat.PosDef) :
    (qRelativeEnt x y).toEReal = ((-Sᵥₙ x - ⟪x.M,y.M.log⟫ : ℝ) : EReal) := by
  letI : NonSingular y.M := nonSingular_of_posDef pos
  have hk : y.M.ker ≤ x.M.ker := by simp [HermitianMat.nonSingular_ker_bot]
  rw [qRelativeEnt_ker hk,inner_sub_right,Site.flip]

theorem reflects (b : A → Bool) (x y : MState A) (pos : y.M.mat.PosDef)
    (pos' : (Site.turn b y).M.mat.PosDef) :
    ⟪(Site.turn b x).M,(Site.turn b y).M.log⟫ = ⟪x.M,y.M.log⟫ := by
  have a (r s : MState A) : qRelativeEnt (Site.turn b r) (Site.turn b s) ≤ qRelativeEnt r s :=
    sandwichedRenyiEntropy_DPI_eq_one r s (Site.turn b)
  have d := a (Site.turn b x) (Site.turn b y)
  rw [Site.twice,Site.twice] at d
  have e := congrArg ENNReal.toEReal (le_antisymm (a x y) d)
  rw [score _ _ pos',score _ _ pos,Site.same] at e
  have h := EReal.coe_injective e
  linarith

theorem ends (b : A → Bool) (x : MState A) (pos : x.M.mat.PosDef)
    (pos' : (Site.turn b x).M.mat.PosDef) :
    ((bitPinch b x).M+delta b x).mat.PosDef ∧ ((bitPinch b x).M-delta b x).mat.PosDef := by
  obtain ⟨a,c,_⟩ := Site.endpoints 1 b x
  unfold delta
  rw [a,c]
  exact ⟨pos,pos'⟩

theorem pairs (b : A → Bool) (x y : MState A) (pos : y.M.mat.PosDef)
    (pos' : (Site.turn b y).M.mat.PosDef) {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    Squeeze.paired (bitPinch b x).M (bitPinch b y).M (delta b y) z := by
  obtain ⟨p,q⟩ := ends b y pos pos'
  obtain ⟨a,c⟩ := position b y lo hi
  obtain ⟨m,n,_⟩ := Bend.even p q lo hi
  rw [← a] at m
  rw [← c] at n
  have h := reflects b (bitPinch b x) _ m n
  rw [(wash b x).1,c,a] at h
  exact h.symm

theorem blind (b : A → Bool) (x y : MState A) (pos : y.M.mat.PosDef)
    (pos' : (Site.turn b y).M.mat.PosDef) :
    ⟪x.M,(bitPinch b y).M.log⟫ = ⟪(bitPinch b x).M,(bitPinch b y).M.log⟫ := by
  obtain ⟨p,q⟩ := ends b y pos pos'
  have m := Arc.mid p q
  have h := reflects b x (bitPinch b y) m (by rwa [(wash b y).1])
  rw [(wash b y).1,← (Site.endpoints 1 b x).2.1,inner_sub_left,inner_sub_left] at h
  linarith
#print axioms pairs
#print axioms blind
end Dial
