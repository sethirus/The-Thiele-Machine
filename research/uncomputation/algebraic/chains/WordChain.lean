import Std

namespace WordChain

-- One output bit of the four-call gate, including both linear terms.
theorem corner (a b c d u v x y : Bool) :
    ((a ^^ (b && u) ^^ (c && v) ^^ (d && u && v)) ^^
     ((b && (u ^^ x)) ^^ (d && (u ^^ x) && v)) ^^
     (d && (u ^^ x) && (v ^^ y)) ^^
     ((c && (v ^^ y)) ^^ (d && u && (v ^^ y)))) =
    (a ^^ (b && x) ^^ (c && y) ^^ (d && x && y)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases u <;> cases v <;> cases x <;> cases y <;> rfl

variable {α : Type}

def dot (f g : α → Bool) : List α → Bool
  | [] => false
  | i :: is => (f i && g i) ^^ dot f g is

theorem four (xs : List α) (l r a b : α → Bool) :
    (dot l r xs ^^ dot (fun i => l i ^^ a i) r xs ^^
    dot (fun i => l i ^^ a i) (fun i => r i ^^ b i) xs ^^
    dot l (fun i => r i ^^ b i) xs) = dot a b xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have reorder (a b c d u v w t : Bool) :
        (a ^^ u ^^ (b ^^ v) ^^ (c ^^ w) ^^ (d ^^ t)) =
        (a ^^ b ^^ c ^^ d ^^ (u ^^ v ^^ w ^^ t)) := by
      simp only [Bool.xor_comm, Bool.xor_left_comm]
    have h := corner false false false true (l i) (r i) (a i) (b i)
    simp only [Bool.true_and,Bool.false_and,Bool.false_xor] at h
    simp only [dot]
    rw [reorder,ih,h]

theorem compose [DecidableEq α] (xs : List α) (nd : xs.Nodup) (f g : α → α) (x z : α) :
    dot (fun i => decide (g i = z)) (fun i => decide (f x = i)) xs =
    (if f x ∈ xs then decide (g (f x) = z) else false) := by
  induction xs with
  | nil => simp [dot]
  | cons j js ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [dot,ih hd]
    by_cases e : f x = j
    · simp [e,hn]
    · simp [e]

-- In the three-value program the helper changes by the requested
-- multiples of x. Its first and final contents are r.
abbrev Pair := Bool × Bool
def add (u v : Pair) : Pair := (u.1 ^^ v.1, u.2 ^^ v.2)
def rot (u : Pair) : Pair := (u.2, u.1 ^^ u.2)

theorem rotations (r x : Pair) :
    let r₁ := add r (rot x)
    let r₂ := add r₁ x
    let r₃ := add r₂ (rot (rot x))
    r₃ = r ∧ add (add (rot r₁) (rot (rot r₂))) r₃ = x := by
  rcases r with ⟨a,b⟩
  rcases x with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

-- The two coordinate functions of every completed ternary table
-- have this form. The missing value is the sum of the other three.
def complete (a b c : Pair) : Pair → Pair
  | (false,false) => a
  | (true,false) => b
  | (false,true) => c
  | (true,true) => add (add a b) c

theorem affine (a b c x y : Pair) :
    complete a b c (add x y) =
      add (add (complete a b c x) (complete a b c y)) a := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨u,v⟩
  cases i <;> cases j <;> cases u <;> cases v <;>
    simp [complete,add,Bool.xor_comm,Bool.xor_left_comm]

theorem three (f : Pair → Pair)
    (aff : ∀ x y, f (add x y) = add (add (f x) (f y)) (f (false,false))) (r x : Pair) :
    let r₁ := add r (rot x)
    let r₂ := add r₁ x
    let r₃ := add r₂ (rot (rot x))
    add (add (f (rot r₁)) (f (rot (rot r₂)))) (f r₃) = f x := by
  have aux (a b c : Pair) : add (add (f a) (f b)) (f c) = f (add (add a b) c) := by
    rw [aff,aff]
    simp [add,Bool.xor_comm,Bool.xor_left_comm]
  dsimp only
  rw [aux,(rotations r x).2]

def work : Nat → Nat
  | 0 => 1
  | j+1 => 4 + 4 * work j

theorem cost (j : Nat) :
    3*(2*work j+2)+2 = 14*4^j ∧ 3*(2*work j+6) = 14*4^j+10 := by
  induction j with
  | zero => decide
  | succ j ih => simp only [work,Nat.pow_succ]; omega

#print axioms corner
#print axioms four
#print axioms compose
#print axioms rotations
#print axioms affine
#print axioms three
#print axioms cost
end WordChain
