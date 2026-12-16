import Std

/- Two borrowed bits. Every instruction can read one item (the
   initial bit or one entire table) and the other register. -/
namespace BinaryChain

abbrev Pair := Bool × Bool
abbrev Tables := Nat → Bool → Bool
inductive Gate
  | start (t : Bool)
  | bias (t : Bool) (i : Nat)
  | shear (t : Bool) (i : Option Nat)
abbrev Code := List Gate

def add (t x : Bool) (s : Pair) : Pair :=
  if t then (s.1, s.2 ^^ x) else (s.1 ^^ x, s.2)

def shear (t b : Bool) (s : Pair) :=
  add t (b && (if t then s.1 else s.2)) s

def lin (f : Tables) (i : Nat) := f i false ^^ f i true

def step (f : Tables) (x : Bool) : Gate → Pair → Pair
  | .start t => add t x
  | .bias t i => add t (f i false)
  | .shear t i => shear t (i.elim true (lin f))

def run (f : Tables) (x : Bool) (p : Code) (s : Pair) :=
  p.foldl (fun r g => step f x g r) s

@[simp] theorem cat (f : Tables) (x : Bool) (p q : Code) (s : Pair) :
    run f x (p ++ q) s = run f x q (run f x p s) := by
  simp [run]

@[simp] theorem one (f : Tables) (x : Bool) (g : Gate) (s : Pair) :
    run f x [g] s = step f x g s := rfl

theorem reversible (f : Tables) (x : Bool) (g : Gate) (s : Pair) :
    step f x g (step f x g s) = s := by
  rcases s with ⟨a,b⟩
  cases g with
  | start t => cases t <;> cases x <;> cases a <;> cases b <;> rfl
  | bias t i => simp only [step]; cases t <;> cases (f i false) <;> cases a <;> cases b <;> rfl
  | shear t i =>
    simp only [step]
    cases t <;> cases (i.elim true (lin f)) <;> cases a <;> cases b <;> rfl

-- Newest table first. Thus a prefix acts on the result of its suffix.
def value (f : Tables) (x : Bool) : List Nat → Bool
  | [] => x
  | i :: is => f i (value f x is)

def slope (f : Tables) : List Nat → Bool
  | [] => true
  | i :: is => lin f i && slope f is

theorem affine (g : Bool → Bool) (a b : Bool) :
    g (a ^^ b) = (g a ^^ ((g false ^^ g true) && b)) := by
  cases a <;> cases b <;> cases h : g false <;> cases k : g true <;> simp [h,k]

theorem compose (f : Tables) (x : Bool) (is js : List Nat) :
    value f x (is ++ js) = (value f false is ^^ (slope f is && value f x js)) := by
  induction is with
  | nil => simp [value,slope]
  | cons i is ih =>
    rw [List.cons_append, value, ih, affine (f i), value, slope, lin, Bool.and_assoc]

-- The two orientations are inverse rotations of the three nonzero vectors.
def rot (t b : Bool) (s : Pair) := shear t b (shear (!t) b s)
def turn (t : Bool) (i : Option Nat) : Code := [.shear (!t) i, .shear t i]

def block (t : Bool) : List Nat → Code
  | [] => turn t none
  | [i] => turn t (some i)
  | i :: j :: is =>
    [.shear false (some i)] ++ block t (j :: is) ++
    [.shear false (some i)] ++ block (!t) (j :: is)

theorem reflect (t a b : Bool) (s : Pair) :
    rot (!t) b (shear false a (rot t b (shear false a s))) = rot t (a && b) s := by
  rcases s with ⟨u,v⟩
  cases t <;> cases a <;> cases b <;> cases u <;> cases v <;> rfl

theorem turns (f : Tables) (x : Bool) (is : List Nat) :
    ∀ t s, run f x (block t is) s = rot t (slope f is) s := by
  induction is with
  | nil => intros; rfl
  | cons i is ih =>
    intro t s
    cases is with
    | nil => simp [slope]; rfl
    | cons j js => simp only [block,cat,one,step,ih]; exact reflect t _ _ s

-- Translate by the constant term of a block.
def offset (t : Bool) : List Nat → Code
  | [] => []
  | [i] => [.bias t i]
  | i :: j :: is => offset (!t) (j :: is) ++ [.shear t (some i)] ++
      offset (!t) (j :: is) ++ [.shear t (some i)] ++ [.bias t i]

theorem offset_step (t a b c : Bool) (s : Pair) :
    add t a (shear t b (add (!t) c (shear t b (add (!t) c s)))) = add t (a ^^ (b && c)) s := by
  rcases s with ⟨u,v⟩
  cases t <;> cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

theorem constTerm (f : Tables) (x : Bool) (is : List Nat) :
    ∀ t s, run f x (offset t is) s = add t (value f false is) s := by
  induction is with
  | nil => rintro t ⟨u,v⟩; cases u <;> cases v <;> cases t <;> rfl
  | cons i is ih =>
    intro t s
    cases is with
    | nil => rfl
    | cons j js =>
      simp only [offset,cat,one,step,ih, Option.elim,offset_step]
      have a := affine (f i) false (value f false (j :: js))
      rw [Bool.false_xor] at a
      conv => rhs; rw [value, a]
      rfl

theorem combine (t a b c : Bool) (s : Pair) :
    add t a (add (!t) c (rot t b (add (!t) c (rot (!t) b s)))) =
      add t (a ^^ (b && c)) s := by
  rcases s with ⟨u,v⟩
  cases t <;> cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

def program : Nat → Bool → List Nat → Code
  | 0, t, _ => [.start t]
  | h+1, t, is =>
    let p := is.take (h+1)
    let q := program h (!t) (is.drop (h+1))
    block (!t) p ++ q ++ block t p ++ q ++ offset t p

def capacity : Nat → Nat
  | 0 => 0
  | h+1 => (h+1) + capacity h

theorem computes (f : Tables) (x : Bool) (h : Nat) :
    ∀ is : List Nat, is.length ≤ capacity h → ∀ t s,
      run f x (program h t is) s = add t (value f x is) s := by
  induction h with
  | zero =>
    intro is len t s
    simp [capacity] at len
    subst is; rfl
  | succ h ih =>
    intro is len t s
    rw [capacity] at len
    have d : (is.drop (h+1)).length ≤ capacity h := by rw [List.length_drop]; omega
    simp only [program,cat,turns,constTerm,ih _ d,combine]
    rw [← compose, List.take_append_drop]

theorem sizes (is : List Nat) :
    ∀ t, (block t is).length ≤ 2 * 2^is.length ∧
         (offset t is).length ≤ 2 * 2^is.length ∧
         (is ≠ [] → (block t is).length + 2 = 2 * 2^is.length ∧
                    (offset t is).length + 3 = 2 * 2^is.length) := by
  induction is with
  | nil => intro t; simp [block,turn,offset]
  | cons i is ih =>
    intro t
    cases is with
    | nil => simp [block,turn,offset]
    | cons j js =>
      obtain ⟨A,B⟩ := (ih t).2.2 (by simp)
      obtain ⟨C,D⟩ := (ih (!t)).2.2 (by simp)
      simp only [block,offset,List.length_append,List.length_cons,List.length_nil] at *
      rw [Nat.pow_succ]; exact ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩

theorem cost (h : Nat) : ∀ t is, (program h t is).length ≤ (6*h+1)*2^h := by
  induction h with
  | zero => intros; simp [program]
  | succ h ih =>
    intro t is
    let p := is.take (h+1)
    have len : p.length ≤ h+1 := by simp [p]; omega
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) len
    have a := (sizes p t).1
    have b := (sizes p (!t)).1
    have c := (sizes p t).2.1
    have d := ih (!t) (is.drop (h+1))
    simp only [program,List.length_append]
    change (block (!t) p).length + _ + (block t p).length + _ + (offset t p).length ≤ _
    rw [Nat.pow_succ] at pow ⊢
    rw [show 6*(h+1)+1=6*h+1+6 by omega, Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega

theorem triangle (h : Nat) : 2 * capacity h = h * (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [capacity, Nat.mul_add, ih, Nat.mul_succ (h+1), Nat.succ_mul h]
    omega

-- Program construction has no access to the actual tables or initial bit.
theorem uniform (h : Nat) (is : List Nat) (len : 2*is.length ≤ h*(h+1)) (t : Bool) :
    ∃ p : Code, p.length ≤ (6*h+1)*2^h ∧
      ∀ f x s, run f x p s = add t (value f x is) s := by
  rw [← triangle] at len
  exact ⟨program h t is, cost h t is, fun f x s => computes f x h is (by omega) t s⟩

#print axioms reversible
#print axioms turns
#print axioms constTerm
#print axioms computes
#print axioms sizes
#print axioms cost
#print axioms triangle
#print axioms uniform


-- Reading just one table entry at a time.
inductive BitGate
  | start (t : Bool)
  | bias (t : Bool) (i : Nat)
  | shear (t : Bool) (i : Option (Nat × Bool))

def split : Gate → List BitGate
  | .start t => [.start t]
  | .bias t i => [.bias t i]
  | .shear t none => [.shear t none]
  | .shear t (some i) => [.shear t (some (i,false)),.shear t (some (i,true))]

def tick (f : Tables) (x : Bool) : BitGate → Pair → Pair
  | .start t => add t x
  | .bias t i => add t (f i false)
  | .shear t i => shear t (i.elim true (fun p => f p.1 p.2))

def readBits (f : Tables) (x : Bool) (p : List BitGate) (s : Pair) :=
  p.foldl (fun r g => tick f x g r) s

theorem bits (f : Tables) (x : Bool) (p : Code) :
    (p.flatMap split).length ≤ 2*p.length ∧
    ∀ s, readBits f x (p.flatMap split) s = run f x p s := by
  induction p with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons g gs ih =>
    have lim : (split g).length ≤ 2 := by
      cases g with
      | shear _ i => cases i <;> simp [split]
      | _ => simp [split]
    rw [List.flatMap_cons]
    constructor
    · rw [List.length_append, List.length_cons]; omega
    intro s
    have eq : readBits f x (split g) s = step f x g s := by
      cases g with
      | shear t i =>
        cases i with
        | none => rfl
        | some i =>
          change shear t (f i true) (shear t (f i false) s) =
            shear t (f i false ^^ f i true) s
          rcases s with ⟨a,b⟩
          cases t <;> cases a <;> cases b <;> cases (f i true) <;> cases (f i false) <;> rfl
      | _ => rfl
    unfold readBits
    rw [List.foldl_append]
    exact (ih.2 _).trans (congrArg (run f x gs) eq)

theorem level (n : Nat) :
    ∃ h, 2*n ≤ h*(h+1) ∧ (h = 0 ∨ (h-1)*h < 2*n) := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨h,a,b⟩ := ih
    by_cases c : 2*(n+1) ≤ h*(h+1)
    · exact ⟨h,c,by omega⟩
    refine ⟨h+1, ?_, Or.inr ?_⟩
    · rw [Nat.succ_mul h, Nat.mul_succ h]; omega
    · simpa using Nat.lt_of_not_ge c

theorem factor (h : Nat) : 6*h+1 ≤ 2^(3*h) := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.mul_succ 3, Nat.pow_add]; omega

-- No positive constant in the exponent is forced, even for single-bit reads.
theorem subexp (k : Nat) (hk : 0 < k) (is : List Nat)
    (big : (10*k)*(10*k+1) < 2*is.length) (t : Bool) :
    ∃ p : List BitGate, p.length ≤ 2^(is.length / k) ∧
       ∀ f x s, readBits f x p s = add t (value f x is) s := by
  obtain ⟨h, len, prev⟩ := level is.length
  have small : 10*k < h := by
    apply Nat.lt_of_not_ge; intro e
    have bad := Nat.mul_le_mul e (Nat.succ_le_succ e)
    exact Nat.not_le_of_gt big (Nat.le_trans len bad)
  have below := Nat.mul_le_mul_right h (show 10*k ≤ h-1 by omega)
  rw [Nat.mul_assoc] at below
  have bound : 1+(3*h+h) ≤ is.length / k := by
    rw [Nat.le_div_iff_mul_le hk, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm h k]
    have mono := Nat.mul_le_mul_right k (show 1 ≤ h by omega)
    rw [Nat.mul_comm h k] at mono
    omega
  obtain ⟨p, size, ok⟩ := uniform h is len t
  refine ⟨p.flatMap split, ?_, fun f x s => ((bits f x p).2 s).trans (ok f x s)⟩
  have first := (bits (fun _ => id) false p).1
  refine Nat.le_trans first (Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) bound))
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  exact Nat.mul_le_mul_left _ (Nat.le_trans size (Nat.mul_le_mul_right _ (factor h)))

-- A single bit can accumulate only independent toggles. Let it see any
-- function of the entire table list, provided it cannot also see x.
abbrev Single := List ((Bool → Bool) ⊕ (Tables → Bool))

def single (x : Bool) (f : Tables) : Single → Bool
  | [] => false
  | a :: p => (a.elim (fun g => g x) (fun g => g f)) ^^ single x f p

theorem separate (p : Single) (f g : Tables) :
    (single false f p ^^ single true f p) = (single false g p ^^ single true g p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have regroup (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    simp only [single]
    rw [regroup, regroup _ (single false g p), ih]
    cases a <;> simp

theorem one_impossible (i : Nat) (is : List Nat) (p : Single) :
    ¬ ∀ f x, single x f p = value f x (i :: is) := by
  intro h
  have diff := separate p (fun _ => id) (fun _ _ => false)
  have stay (x : Bool) : value (fun _ => id) x is = x := by
    clear diff h; induction is <;> simp_all only [value, id_eq]
  simp only [h, value, id_eq, stay] at diff
  contradiction

#print axioms bits
#print axioms subexp
#print axioms one_impossible
end BinaryChain
