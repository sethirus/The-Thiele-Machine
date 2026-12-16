import Std

/- A table is one input item. Only gates may inspect an item, never the
   recursions that select or connect them. A wire renaming in a subcall
   chooses where to aim its gates. It emits no register moves. -/
namespace ChainPrices

inductive Gate (α : Type)
  | add (p : α)
  | mask (p : α)
  | pair

inductive Code (α : Type)
  | skip
  | gate (g : Gate α)
  | seq (a b : Code α)
  | left (a : Code α)
  | right (a : Code α)

abbrev Bits := Bool × Bool × Bool
variable {α : Type}
def run (env : α → Bool) : Code α → Bits → Bits
  | .skip, s => s
  | .gate (.add p), (t,l,r) => (t ^^ env p,l,r)
  | .gate (.mask p), (t,l,r) => (t ^^ (env p && l),l,r)
  | .gate .pair, (t,l,r) => (t ^^ (l && r),l,r)
  | .seq a b, s => run env b (run env a s)
  | .left a, (t,l,r) =>
    let (x,y,z) := run env a (l,t,r)
    (y,x,z)
  | .right a, (t,l,r) =>
    let (x,y,z) := run env a (r,t,l)
    (y,z,x)

def ticks : Code α → Nat
  | .skip => 0
  | .gate _ => 1
  | .seq a b => ticks a + ticks b
  | .left a | .right a => ticks a

def product (a b : Code α) : Code α :=
  let p := Code.gate (α := α) .pair
  let half := Code.seq (.seq p (.left a)) (.seq p (.right b))
  .seq half half

def short (p : α) (a : Code α) : Code α :=
  let half := Code.seq (.gate (.mask p)) (.left a)
  .seq half half

def adds (env : α → Bool) (a : Code α) (x : Bool) :=
  ∀ t l r, run env a (t,l,r) = (t ^^ x,l,r)

theorem multiply {e : α → Bool} {a b : Code α} {x y : Bool}
    (ha : adds e a x) (hb : adds e b y) : adds e (product a b) (x && y) := by
  intro t l r
  simp only [product,run,ha _ _ _,hb _ _ _]
  cases t <;> cases l <;> cases r <;> cases x <;> cases y <;> rfl

theorem single {e : α → Bool} {a : Code α} {x : Bool} (p : α)
    (ha : adds e a x) : adds e (short p a) (e p && x) := by
  intro t l r
  simp only [short,run,ha _ _ _]
  cases t <;> cases l <;> cases x <;> cases e p <;> rfl

theorem combine {e : α → Bool} {a b : Code α} {x y : Bool}
    (ha : adds e a x) (hb : adds e b y) : adds e (.seq a b) (x ^^ y) := by
  intro t l r
  simp only [run,ha _ _ _,hb _ _ _,Bool.xor_assoc]

theorem costs (a b : Code α) (p : α) :
    ticks (short p a) = 2 + 2*ticks a ∧
    ticks (product a b) = 4 + 2*ticks a + 2*ticks b := by
  simp only [short,product,ticks]
  omega

inductive Tree
  | leaf (i : Nat)
  | join (inside outside : Tree)

def eval {β : Type} (f : Nat → β → β) : Tree → β → β
  | .leaf i, x => f i x
  | .join i o, x => eval f o (eval f i x)

inductive Input
  | start
  | bias (i : Nat)
  | slope (i : Nat)

def read (x : Bool) (f : Nat → Bool → Bool) : Input → Bool
  | .start => x
  | .bias i => f i false
  | .slope i => f i false ^^ f i true

def branch (i : Tree) (p : Nat → Input) (a b : Code Input) : Code Input :=
  match i with
  | .leaf j => short (p j) a
  | .join .. => product a b

def slope : Tree → Code Input
  | .leaf i => .gate (.add (.slope i))
  | .join i o => branch i Input.slope (slope o) (slope i)

def bias : Tree → Code Input
  | .leaf i => .gate (.add (.bias i))
  | .join i o => .seq (bias o) (branch i Input.bias (slope o) (bias i))

def binary (u : Tree) : Code Input := .seq (bias u) (short .start (slope u))

theorem affine (f g : Bool → Bool) :
    (g false ^^ ((g false ^^ g true) && f false)) = g (f false) ∧
    ((g false ^^ g true) && (f false ^^ f true)) = (g (f false) ^^ g (f true)) := by
  cases f false <;> cases f true <;> cases g false <;> cases g true <;> decide

theorem entry (x : Bool) (f : Nat → Bool → Bool) (u : Tree) :
    adds (read x f) (slope u) (eval f u false ^^ eval f u true) ∧
    adds (read x f) (bias u) (eval f u false) := by
  induction u with
  | leaf i => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | join i o hi ho =>
    simp only [slope,bias,eval]
    rw [← (affine (eval f i) (eval f o)).2, ← (affine (eval f i) (eval f o)).1]
    cases i with
    | leaf j =>
      simp only [branch,eval]
      rw [Bool.and_comm (eval f o false ^^ eval f o true) (f j false ^^ f j true),
          Bool.and_comm (eval f o false ^^ eval f o true) (f j false)]
      exact ⟨single (.slope j) ho.1, combine ho.2 (single (.bias j) ho.1)⟩
    | join p q => exact ⟨multiply ho.1 hi.1, combine ho.2 (multiply ho.1 hi.2)⟩

theorem binary_output (x : Bool) (f : Nat → Bool → Bool) (u : Tree) :
    adds (read x f) (binary u) (eval f u x) := by
  have e := entry x f u
  have r := combine e.2 (single .start e.1)
  change adds _ (binary u) (_ ^^ (x && _)) at r
  cases x <;> simp_all only [Bool.false_and, Bool.true_and, Bool.xor_false,
    ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

-- Costs depend on the shape alone. Reusing leaf names in a tower is harmless.
def tower (u : Tree) : Nat → Tree
  | 0 => u
  | j+1 => .join (tower u j) (tower u j)

def two : Tree := .join (.leaf 0) (.leaf 1)
def three : Tree := .join two (.leaf 2)

theorem doubled (a b : Tree) (j : Nat) :
    let u := tower (.join a b) j
    ticks (slope (.join u u)) = 4*ticks (slope u)+4 ∧
    ticks (binary (.join u u)) = 3*ticks (binary u)+4*ticks (slope u)+8 := by
  have aux (v w : Tree) :
      let u := Tree.join v w
      ticks (slope (.join u u)) = 4*ticks (slope u)+4 ∧
      ticks (binary (.join u u)) = 3*ticks (binary u)+4*ticks (slope u)+8 := by
    simp only [binary,bias,slope,branch,short,product,ticks]
    omega
  cases j
  · exact aux _ _
  · exact aux _ _

theorem prices (j : Nat) :
    3*ticks (slope (tower two j))+4 = 16*4^j ∧
    3*ticks (binary (tower two j))+15*3^j+4 = 64*4^j ∧
    3*ticks (slope (tower three j))+4 = 46*4^j ∧
    3*ticks (binary (tower three j))+39*3^j+4 = 184*4^j := by
  induction j with
  | zero => decide
  | succ j h =>
    have d := doubled (.leaf 0) (.leaf 1) j
    have e := doubled two (.leaf 2) j
    simp only [three,two,tower,Nat.pow_succ] at *
    omega

variable {β : Type}
inductive Probe (β : Type)
  | input (x : β)
  | cell (i : Nat) (x z : β)

def test [DecidableEq β] (f : Nat → β → β) (x : β) : Probe β → Bool
  | .input y => decide (x = y)
  | .cell i y z => decide (f i y = z)

def many (g : β → Code α) : List β → Code α
  | [] => .skip
  | i :: is => .seq (g i) (many g is)

theorem unique [DecidableEq β] (e : α → Bool) (g : β → Code α) (x : β)
    (h : β → Bool) (hg : ∀ y, adds e (g y) (decide (x = y) && h y))
    (ys : List β) (nd : ys.Nodup) :
    adds e (many g ys) (if x ∈ ys then h x else false) := by
  induction ys with
  | nil => simp [many,adds,run]
  | cons y ys ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have r := combine (hg y) (ih hd)
    by_cases he : x = y
    · subst y
      simpa [many,hn] using r
    · simpa [many,he] using r

def matrix (ys : List β) : Tree → β → β → Code (Probe β)
  | .leaf i, x, z => .gate (.add (.cell i x z))
  | .join i o, x, z => many (fun y =>
      match i with
      | .leaf j => short (.cell j x y) (matrix ys o y z)
      | .join .. => product (matrix ys o y z) (matrix ys i x y)) ys

variable [DecidableEq β] (ys : List β) (nd : ys.Nodup) (allIn : ∀ x, x ∈ ys)
include nd allIn

theorem matrix_entry (f : Nat → β → β) (start : β) (u : Tree) (x z : β) :
    adds (test f start) (matrix ys u x z) (decide (eval f u x = z)) := by
  induction u generalizing x z with
  | leaf i => exact fun _ _ _ => rfl
  | join i o hi ho =>
    rw [matrix,eval]
    have pick (g : β → Code (Probe β)) (hg : ∀ y, adds (test f start) (g y)
        (decide (eval f i x = y) && decide (eval f o y = z))) :
        adds (test f start) (many g ys) (decide (eval f o (eval f i x) = z)) := by
      simpa only [if_pos (allIn _)] using unique (test f start) g (eval f i x)
        (fun y => decide (eval f o y = z)) hg ys nd
    apply pick
    intro y
    cases i with
    | leaf j => exact single (.cell j x y) (ho y z)
    | join p q =>
      rw [Bool.and_comm]
      exact multiply (ho y z) (hi x y)

def column (u : Tree) (z : β) : Code (Probe β) :=
  many (fun y => short (.input y) (matrix ys u y z)) ys

theorem column_entry (f : Nat → β → β) (start : β) (u : Tree) (z : β) :
    adds (test f start) (column ys u z) (decide (eval f u start = z)) := by
  have h := unique (test f start) (fun y => short (.input y) (matrix ys u y z))
    start (fun y => decide (eval f u y = z))
    (fun y => single (.input y) (matrix_entry ys nd allIn f start u y z)) ys nd
  simpa only [if_pos (allIn _), column] using h

def output (u : Tree) (wanted : β → Bool) : Code (Probe β) :=
  many (fun z => if wanted z then column ys u z else .skip) ys

theorem output_bit (f : Nat → β → β) (start : β) (u : Tree) (wanted : β → Bool) :
    adds (test f start) (output ys u wanted) (wanted (eval f u start)) := by
  have h (z : β) : adds (test f start) (if wanted z then column ys u z else .skip)
      (decide (eval f u start = z) && wanted z) := by
    cases e : wanted z
    · simp [adds,run]
    · simpa using column_entry ys nd allIn f start u z
  simpa only [if_pos (allIn _),output] using unique (test f start)
    (fun z => if wanted z then column ys u z else .skip) (eval f u start) wanted h ys nd


omit nd allIn [DecidableEq β] in
theorem many_cost (g : β → Code α) (n : Nat) (h : ∀ y, ticks (g y) = n) :
    ticks (many g ys) = ys.length*n := by
  induction ys with
  | nil => simp [many,ticks]
  | cons y ys ih => simp only [many,ticks,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def price (k : Nat) : Tree → Nat
  | .leaf _ => 1
  | .join i o => k * (match i with
      | .leaf _ => 2 + 2*price k o
      | .join .. => 4 + 2*price k o + 2*price k i)

omit nd allIn [DecidableEq β] in
theorem matrix_cost (u : Tree) (x z : β) :
    ticks (matrix ys u x z) = price ys.length u := by
  induction u generalizing x z with
  | leaf i => rfl
  | join i o hi ho =>
    rw [matrix,price.eq_def]
    apply many_cost
    intro y
    cases i <;> simp only [short,product,ticks,ho,hi] <;> omega

omit nd allIn [DecidableEq β] in
theorem output_cost (u : Tree) (wanted : β → Bool) :
    ticks (output ys u wanted) =
    (ys.filter wanted).length * (ys.length * (2 + 2*price ys.length u)) := by
  have item (z : β) : ticks (column ys u z) = ys.length * (2 + 2*price ys.length u) := by
    apply many_cost
    intro y
    rw [(costs _ (.skip) _).1,matrix_cost]
  have sum (zs : List β) :
      ticks (many (fun z => if wanted z then column ys u z else .skip) zs) =
      (zs.filter wanted).length * (ys.length * (2 + 2*price ys.length u)) := by
    induction zs with
    | nil => simp [many,ticks]
    | cons z zs ih =>
      cases h : wanted z <;>
        simp only [many,ticks,ih,h,if_true,if_false,Bool.false_eq_true,item,
          List.filter_cons,List.length_cons,Nat.succ_mul] <;> omega
  exact sum ys

#print axioms binary_output
#print axioms prices
#print axioms output_bit
#print axioms output_cost
end ChainPrices
