import AgeShift
import AgeEcho

/- The port contains the command, a delivered word and optional unused
   wires. No outgoing wire serves as a hidden control at the next tick. -/
noncomputable section
open Finset AgeShift AgeRisk AgeNoise
namespace AgeLayout
abbrev Port (r pad : ℕ) := ((Bool × Bool) × Word r) × Word pad
abbrev Input (r pad : ℕ) := (Bool ⊕ Fin r) ⊕ Fin pad
abbrev Site (r d : ℕ) := Fin (d+1) × Fin r
abbrev Whole (r d pad : ℕ) := Port r pad × Board r d
variable {r d pad : ℕ}

def pair : (Bool × Bool) ≃ (Bool → Bool) where
  toFun x b := if b then x.2 else x.1
  invFun f := (f false, f true)
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

def join {A B J K : Type} (a : A ≃ (J → Bool)) (b : B ≃ (K → Bool)) :
    A × B ≃ (J ⊕ K → Bool) :=
  (Equiv.prodCongr a b).trans (Equiv.sumArrowEquivProdArrow J K Bool).symm

def port (r pad : ℕ) : Port r pad ≃ (Input r pad → Bool) :=
  join (join pair (Equiv.refl _)) (Equiv.refl _)

def board (r d : ℕ) : Board r d ≃ (Site r d → Bool) where
  toFun x i := x i.1 i.2
  invFun f j i := f (j,i)
  left_inv _ := rfl
  right_inv _ := rfl

def bits (r d pad : ℕ) : Whole r d pad ≃ (Input r pad ⊕ Site r d → Bool) :=
  join (port r pad) (board r d)

def regroup (r d pad : ℕ) : Whole r d pad ≃ World r d × Word pad where
  toFun s := ((s.1.1.1,s.1.1.2,s.2),s.1.2)
  invFun s := (((s.1.1,s.1.2.1),s.2),s.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def circuit (q : ℝ) (r d pad : ℕ) : Equiv.Perm (Whole r d pad) :=
  let gateEquiv : Equiv.Perm (World r d) :=
    ⟨gate q,undo q,(reversible q r d).1,(reversible q r d).2⟩
  ((regroup r d pad).trans (Equiv.prodCongr gateEquiv (Equiv.refl _))).trans
    (regroup r d pad).symm

def letter (r pad : ℕ) (c : Bool × Bool) : Port r pad :=
  ((c,fun _ => false),fun _ => false)
def write (q : ℝ) (c : Bool × Bool) (x : Board r d) :=
  (gate q (c, fun _ => false,x)).2.2

theorem count (r d pad : ℕ) :
    Fintype.card (Input r pad) = r+2+pad ∧
    Fintype.card (Input r pad ⊕ Site r d) = r+2+pad+(d+1)*r := by
  simp [Input,Site,add_comm r 2]

theorem ports (q : ℝ) (c : Bool × Bool) (x : Board r d) (pad : ℕ) :
    (circuit q r d pad (letter r pad c,x)).2 = write q c x := rfl

theorem split (q : ℝ) (s t : Whole r d pad) :
    kernel q (bits r d pad) s t =
    kernel q (port r pad) s.1 t.1 * kernel q (board r d) s.2 t.2 := by
  unfold kernel
  rw [Fintype.prod_sum_type]
  rfl

def alter (x y : Board r d) : Board r d := fun j i => xor (x j i) (y j i)
def flip (x : Board r d) : Equiv.Perm (Board r d) where
  toFun := alter x
  invFun := alter x
  left_inv y := by ext j i; simp [alter]
  right_inv y := by ext j i; simp [alter]

def pull (q : ℝ) (c : Bool × Bool) (f : Board r d → ℝ) (x : Board r d) :=
  ∑ y : Board r d, (∏ j, ∏ i, prob q (y j i)) * f (alter (write q c x) y)

theorem mask (q : ℝ) (c : Bool × Bool) (f : Board r d → ℝ) (x : Board r d) :
    ∑ y, kernel q (board r d) (write q c x) y * f y = pull q c f x := by
  rw [← Equiv.sum_comp (flip (write q c x))
    (fun y => kernel q (board r d) (write q c x) y * f y)]
  simp [pull,kernel,board,flip,alter,Site,Fintype.prod_prod_type]

theorem ignore (q : ℝ) (c : Bool × Bool) (f : Board r d → ℝ) (x : Board r d) (pad : ℕ) :
    ∑ y, kernel q (bits r d pad) (circuit q r d pad (letter r pad c,x)) y * f y.2 =
      pull q c f x := by
  rw [Fintype.sum_prod_type]
  simp only [split,ports,mul_assoc,← mul_sum,← sum_mul,AgeChannel.total,one_mul,mask]

def send (q : ℝ) (c : Bool × Bool) (p : Whole r d pad → ℝ) :=
  AgeChannel.step q (bits r d pad) (circuit q r d pad) (letter r pad c) p

theorem step (q : ℝ) (c : Bool × Bool) (f : Board r d → ℝ) (p : Whole r d pad → ℝ) :
    ∑ y, send q c p y * f y.2 = ∑ x, p x * pull q c f x.2 := by
  simp only [send,AgeEcho.expand,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,ignore]

#print axioms count
#print axioms ports
#print axioms split
#print axioms mask
#print axioms ignore
#print axioms step
end AgeLayout
