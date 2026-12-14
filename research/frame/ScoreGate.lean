import ScoreFaces
import AgeEnd

/- The finite experiment uses a single store, a young-only vote and
   then joint votes. Keep the outgoing row right through the noise. -/
noncomputable section
open Finset AgeRisk AgeCoins ScoreFaces AgeLayout AgeNoise
namespace ScoreGate

abbrev Row := Word 15
abbrev Rows := Row × Row
abbrev Feed := Port 15 0
abbrev State := Feed × Rows
abbrev Cmd := Bool × Bool
abbrev Device := AgeChannel.Box Feed Rows
def q : ℝ := 9/10
def wires := join (port 15 0) (join (Equiv.refl Row) (Equiv.refl Row))
def send (c : Cmd) := letter 15 0 c

def choose (c : Cmd) (x : Rows) : Bool :=
  if c.1 then c.2 else if c.2 then AgeTable.first (ones (chars x.1)) == 1
  else AgeTable.joint (ones (chars x.1)) (ones (chars x.2)) == 1

def gate : Equiv.Perm State where
  toFun s :=
    let ((c,z),p) := s.1
    (((c,s.2.2),p),AgeShift.toggle (choose c s.2) z,s.2.1)
  invFun s :=
    let ((c,y),p) := s.1
    (((c,AgeShift.toggle (choose c (s.2.2,y)) s.2.1),p),s.2.2,y)
  left_inv s := by
    have a (b : Bool) (x : Row) : AgeShift.toggle b (AgeShift.toggle b x) = x :=
      by funext i; simp [AgeShift.toggle]
    simp [a]
  right_inv s := by
    have a (b : Bool) (x : Row) : AgeShift.toggle b (AgeShift.toggle b x) = x :=
      by funext i; simp [AgeShift.toggle]
    simp [a]

theorem size :
    Fintype.card (Input 15 0) = 17 ∧
    Fintype.card (Input 15 0 ⊕ (Fin 15 ⊕ Fin 15)) = 47 := by
  simp [Input]

theorem split (s t : State) :
    kernel q wires s t =
    kernel q (port 15 0) s.1 t.1 * (chance s.2.1 t.2.1 * chance s.2.2 t.2.2) := by
  unfold kernel
  rw [Fintype.prod_sum_type]
  conv_lhs => rhs; rw [Fintype.prod_sum_type]
  rfl

def trial (f : Rows → ℝ) (x : Row) (b : Bool) :=
  ∑ y, ∑ w, chance x y * chance (r := 15) (fun _ => b) w * f (w,y)

theorem one (c : Cmd) (x : Rows) (f : Rows → ℝ) :
    ∑ y, kernel q wires (gate (send c,x)) y * f y.2 = trial f x.1 (choose c x) := by
  have fresh : (gate (send c,x)).2 = ((fun _ => choose c x),x.1) := by
    simp [gate,send,letter]
    funext i; simp [AgeShift.toggle]
  rw [Fintype.sum_prod_type]
  simp only [split,fresh,mul_assoc,← mul_sum,← sum_mul,AgeChannel.total,one_mul]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [trial,mul_left_comm,mul_assoc]

def advance (p : State → ℝ) (z : Feed) := AgeChannel.step q wires gate z p
def avg (p : State → ℝ) (f : Rows → ℝ) := ∑ x, p x * f x.2

theorem step (p : State → ℝ) (c : Cmd) (f : Rows → ℝ) :
    avg (advance p (send c)) f = avg p (fun x => trial f x.1 (choose c x)) := by
  simp only [avg,advance,AgeEcho.expand,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,one]

#print axioms size
#print axioms split
#print axioms one
#print axioms step
end ScoreGate
