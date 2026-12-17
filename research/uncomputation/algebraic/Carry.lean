import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std

/- One leaf or one whole table per update. The two changes of coordinates
   below rename wires in a subprogram at compile time. Neither exchanges
   any bits at run time. -/
namespace Carry
abbrev Input := Nat → Bool → Bool → Bool
abbrev Bits := Bool × Bool × Bool
inductive Code
  | read (v : Nat) (g : (Bool → Bool → Bool) → Bool → Bool → Bool)
  | seq (u v : Code)
  | left (p : Code)
  | right (p : Code)
  | skip

def cost : Code → Nat
  | .read .. => 1
  | .seq u v => cost u + cost v
  | .left p | .right p => cost p
  | .skip => 0

def run (e : Input) : Code → Bits → Bits
  | .read v g, (t,x,y) => (t ^^ g (e v) x y,x,y)
  | .seq u v, s => run e v (run e u s)
  | .left p, (t,x,y) =>
    let (a,b,c) := run e p (x,y,t)
    (c,a,b)
  | .right p, (t,x,y) =>
    let (a,b,c) := run e p (y,x,t)
    (c,b,a)
  | .skip, s => s

def answer (e : Input) : Nat → Nat → Bool
  | 0, v => e v false false
  | h+1, v => e v (answer e h (2*v)) (answer e h (2*v+1))

def residue (e : Input) : Nat → Nat → Bool
  | 0, _ => false
  | h+1, v => answer e h (2*v+1)

def q (i : Nat) (f : Bool → Bool → Bool) (x y : Bool) :=
  let a := f false false
  let b := a ^^ f true false
  let c := a ^^ f false true
  let d := b ^^ f false true ^^ f true true
  let z := d && x && y
  match i with
  | 0 => z ^^ (b && x) ^^ a
  | 1 => z ^^ (b && x) ^^ (c && y)
  | 2 => z ^^ (c && y)
  | _ => z

open Code
infixr:62 " >>ᶜ " => Code.seq
def compile : Nat → Nat → Bool → Code
  | 0, v, _ => read v (fun f _ _ => f false false)
  | h+1, v, spill =>
    let l := left (compile h (2*v) true)
    let r := right (compile h (2*v+1) (!spill))
    read v (q 0) >>ᶜ l >>ᶜ read v (q 1) >>ᶜ r >>ᶜ
      read v (q 2) >>ᶜ l >>ᶜ read v (q 3) >>ᶜ (if spill then skip else r)

private theorem box (f : Bool → Bool → Bool) (t x y a b l r : Bool) :
    ((((((((t ^^ q 0 f x y) ^^ a) ^^ q 1 f (x ^^ l) y) ^^ b) ^^
      q 2 f (x ^^ l) (y ^^ r)) ^^ a) ^^ q 3 f x (y ^^ r)) ^^ b) =
      (t ^^ f l r) := by
  let g := fun (i j : Bool) => if i then (if j then f true true else f true false)
                            else (if j then f false true else f false false)
  have E : f = g := by funext i j; cases i <;> cases j <;> rfl
  rw [E]
  unfold g
  generalize f true true = w
  generalize f true false = u
  generalize f false true = v
  generalize f false false = s
  revert t x y a b l r w u v s
  set_option maxHeartbeats 2000000 in decide

private theorem cancel (u w : Bool) : ((u ^^ w) ^^ w) = u := by cases u <;> cases w <;> rfl

theorem correct (e : Input) (h v : Nat) (spill t x y : Bool) :
    run e (compile h v spill) (t,x,y) =
    (t ^^ answer e h v,x,y ^^ (spill && residue e h v)) := by
  induction h generalizing v spill t x y with
  | zero => simp [compile, run, answer, residue]
  | succ h ih =>
    cases spill <;> simp only [compile, run, ih, answer, residue, Bool.not_true,
      Bool.not_false, Bool.true_and, Bool.false_and, Bool.xor_false,
      cancel, Bool.false_eq_true, if_false, if_true]
    · rw [box]
    · simpa using box (e v) t x y (residue e h (2*v)) false
        (answer e h (2*v)) (answer e h (2*v+1))

def clock : Nat → Bool → Nat
  | 0, _ => 1
  | h+1, false => 4 + 4*clock h true
  | h+1, true => 4 + 2*clock h true + clock h false

theorem count (h v : Nat) (spill : Bool) : cost (compile h v spill) = clock h spill := by
  induction h generalizing v spill with
  | zero => rfl
  | succ h ih => cases spill <;> simp [compile, clock, cost, ih] <;> omega

theorem recurrence (h : Nat) :
    clock (h+2) false = 2*clock (h+1) false + 4*clock h false + 12 := by
  simp [clock]; omega

theorem beats (h : Nat) : 3*clock (h+2) false + 4 < 7*4^(h+2) := by
  suffices 3*clock (h+2) false + 4 < 7*4^(h+2) ∧
      3*clock (h+3) false + 4 < 7*4^(h+3) from this.1
  induction h with
  | zero => decide
  | succ h ih =>
    obtain ⟨i,j⟩ := ih
    refine ⟨j, ?_⟩
    change 3*clock (h+2+2) false + 4 < 7*4^(h+2+1+1)
    rw [recurrence (h+2), Nat.pow_succ, Nat.pow_succ _ (h+2)]
    rw [Nat.pow_succ _ (h+2)] at j
    change 3*clock (h+2+1) false + 4 < 7*(4^(h+2)*4) at j
    omega

#print axioms correct
#print axioms count
#print axioms recurrence
#print axioms beats

def scaled (h : Nat) : ℝ := 5 * (clock h false : ℝ) + 12

lemma expand (h : Nat) :
    scaled (h+2) = 2*scaled (h+1) + 4*scaled h := by
  unfold scaled
  rw [recurrence]
  push_cast
  ring

lemma root : 3 ≤ 1 + Real.sqrt 5 ∧ 1 + Real.sqrt 5 ≤ 4 ∧
    (1 + Real.sqrt 5)^2 = 2*(1 + Real.sqrt 5) + 4 := by
  have E := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have A := Real.sqrt_nonneg 5
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem growth (h : Nat) :
    13 * (1 + Real.sqrt 5)^h ≤ scaled h ∧
    scaled h ≤ 18 * (1 + Real.sqrt 5)^h := by
  let z := 1 + Real.sqrt 5
  have R : ∀ i : Nat, z^(i+2) = 2*z^(i+1) + 4*z^i := by
    intro i
    have eq : z^2 = 2*z+4 := root.2.2
    rw [pow_add, eq, pow_succ]
    ring
  let B (i : Nat) := 13*z^i ≤ scaled i ∧ scaled i ≤ 18*z^i
  suffices B h ∧ B (h+1) from this.1
  induction h with
  | zero =>
    refine ⟨?_, ?_⟩
    · norm_num [B, scaled, clock]
    · have a : 3 ≤ z := root.1
      have b : z ≤ 4 := root.2.1
      norm_num [B, scaled, clock]
      constructor <;> linarith
  | succ h ih =>
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := ih
    refine ⟨⟨c,d⟩, ?_⟩
    unfold B
    rw [expand, R]
    constructor <;> linarith
#print axioms growth
end Carry
