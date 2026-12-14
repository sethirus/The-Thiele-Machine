import Positive
import Smooth
import Events

noncomputable section
open scoped ComplexOrder RealInnerProductSpace
open QuantumMemory SealedMemory
namespace Uniform

def s (p : Prob) := (1 + (1-2*(p:ℝ)))/2
def g (p : Prob) := 1-(1-2*(p:ℝ))^2/(s p)^2
def K (p : Prob) := (4*(s p)^2+(s p-Real.log (1-s p)))/g p

theorem ranges {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) :
    0 < 1-2*(p:ℝ) ∧ 1-2*(p:ℝ) < s p ∧ s p < 1 ∧ g p/4 ≤ s p ∧ 0 < K p := by
  have l : 0 < 1-2*(p:ℝ) := by linarith
  have m : 1-2*(p:ℝ) < s p := by unfold s; linarith
  have h : s p < 1 := by unfold s; linarith
  have a := l.trans m
  have b : 0 < g p := by
    unfold g
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have c : g p ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨l,m,h,by unfold s at *; linarith,?_⟩
  have e : 0 < s p - Real.log (1-s p) :=
    sub_pos.mpr ((Real.log_nonpos (by linarith) (by linarith)).trans_lt a)
  unfold K
  positivity

/-- The price is chosen before the dimension, phase label or either input. -/
theorem one {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    Events.One A p (K p) := by
  intro i x y c h
  obtain ⟨l,m,u,a,_⟩ := ranges hp half
  apply Smooth.pass
  intro t ht
  have pos := Smooth.pos y ht
  have v := Smooth.cost x y ht h
  rw [Dial.score x _ pos] at v
  have w := Positive.step i x (Smooth.mix y t) pos (Smooth.turned i y ht) l m u
    (g := g p) rfl a
  apply le_trans w
  apply EReal.coe_le_coe_iff.mpr
  unfold K
  linarith [EReal.coe_le_coe_iff.mp v]
#print axioms ranges
#print axioms one
end Uniform
