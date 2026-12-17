import Std
/- Elements 0,1,w,w+1 are numbered 0,1,2,3. Each iteration uses a
   child as an additive translation on arbitrary starting contents. -/
namespace Four
inductive F | O | I | W | V deriving DecidableEq, Repr
open F
instance : Add F where
  add x y := match x,y with
    | O,t | t,O => t
    | I,W | W,I => V
    | I,V | V,I => W
    | V,W | W,V => I
    | _,_ => O
instance : Mul F where
  mul x y := match x,y with
    | O,_ | _,O => O
    | I,t | t,I => t
    | W,W => V
    | V,V => W
    | _,_ => I

instance : ∀ p : F → Prop, [DecidablePred p] → Decidable (∀ i, p i) :=
  fun p _ => decidable_of_iff (p O ∧ p I ∧ p W ∧ p V) (by
    constructor
    · intro h i; cases i <;> simp_all
    · intro h; exact ⟨h _, h _, h _, h _⟩)

def step (x l : F) := V * (V*x + l)

theorem cycle : ∀ x l : F, step x l = W * (x + W*l) ∧
    step (step x l) l = V * (x + W*l + I*l) ∧
    step (step (step x l) l) l = x ∧ x + W*l + I*l + V*l = x := by decide

theorem linear : ∀ x l : F, step x l + step (step x l) l + x = l := by decide

theorem cross : ∀ x y l r : F, step x l * step y r +
    step (step x l) l * step (step y r) r + x*y = l*r := by decide

private theorem triple : ∀ a : F, a + a + a = a := by decide
private theorem regroup : ∀ a b c d : F, a+b+(c+d) = a+c+(b+d) := by decide
private theorem dist : ∀ a b c : F, a*b+a*c = a*(b+c) := by decide
private theorem gather (a b c d e f : F) :
    a+b+(c+d)+(e+f) = a+c+e+(b+d+f) := by rw [regroup a, regroup (a+c)]

def eval (a b c d x y : F) := a + b*x + c*y + d*(x*y)

theorem fold (a b c d k x y l r : F) :
    k * eval a b c d (step x l) (step y r) +
    k * eval a b c d (step (step x l) l) (step (step y r) r) +
    k * eval a b c d x y = k * eval a b c d l r := by
  unfold eval
  rw [dist, dist, gather, gather _ (c * step y r), gather a (b * step x l), triple,
      dist b, dist b, linear, dist c, dist c, linear, dist d, dist d, cross]

def ticks (scale : Bool) : Nat → Nat
  | 0 => 1
  | h+1 => 6*ticks scale h + (if scale then 15 else 3)
theorem count (h : Nat) : 5*ticks false h + 3 = 8*6^h ∧
    ticks true h + 3 = 4*6^h := by
  induction h with
  | zero => decide
  | succ h ih => simp [ticks, Nat.pow_succ]; omega

#print axioms cycle
#print axioms fold
#print axioms count
end Four
