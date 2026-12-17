import Std

/- Fixed levels of the bounded quantifier hierarchy, Claim 63c.
   A context is the input and a stack of already chosen bit strings.
   The base tests are a parameter. With polynomial-time tests, skipping a
   fixed number of fields and accepting on either output bit are polynomial.
   No equality or inequality between complexity classes is assumed here. -/
namespace FixedLevel

abbrev Word := List Bool
abbrev Input := Word × List Word
abbrev Lang := Input → Prop
abbrev Class := Lang → Prop

def push (w : Word) (x : Input) : Input := (x.1, w :: x.2)
def skip (n : Nat) (x : Input) : Input := (x.1, x.2.drop n)

variable (fast : (Input → Bool) → Prop)

def P : Class := fun L => ∃ f, fast f ∧ ∃ n b, ∀ x, L x ↔ f (skip n x) = b

/-- Nonnegative polynomials in original length and total context size.
    Bounds depending only on original length are included. -/
inductive Bound where
  | const (n : Nat)
  | original
  | total
  | add (p q : Bound)
  | mul (p q : Bound)

def cap (x : Input) : Bound → Nat
  | .const n => n
  | .original => x.1.length
  | .total => x.1.length + (x.2.map (fun w => w.length + 1)).sum
  | .add p q => cap x p + cap x q
  | .mul p q => cap x p * cap x q

def ask (p : Bound) (L : Lang) : Lang :=
  fun x => ∃ w : Word, w.length ≤ cap x p ∧ L (push w x)

def allShort (p : Bound) (L : Lang) : Lang :=
  fun x => ∀ w : Word, w.length ≤ cap x p → L (push w x)

def NP : Class := fun L => ∃ p V, P fast V ∧ L = ask p V

def level : Nat → Bool → Class
  | 0, _ => P fast
  | k+1, ex => fun L => ∃ p V, level k (!ex) V ∧
      L = (if ex then ask p V else allShort p V)

def PH : Class := fun L => ∃ k, level fast k true L

theorem first : level fast 1 true = NP fast := rfl

theorem complement {L : Lang} (h : P fast L) : P fast (fun x => ¬ L x) := by
  obtain ⟨f, hf, n, b, ok⟩ := h
  refine ⟨f, hf, n, !b, fun x => ?_⟩
  change (¬ L x) ↔ _
  rw [ok]
  cases b <;> cases f (skip n x) <;> decide

theorem dummy {L : Lang} (h : P fast L) : NP fast L := by
  obtain ⟨f, hf, n, b, ok⟩ := h
  refine ⟨.const 0, fun x => f (skip (n+1) x) = b,
    ⟨f, hf, n+1, b, fun _ => Iff.rfl⟩, ?_⟩
  funext x
  apply propext
  constructor
  · exact fun yes => ⟨[], Nat.le_refl _, (ok x).mp yes⟩
  · rintro ⟨w, _, test⟩
    exact (ok x).mpr test

theorem eliminate (eq : P fast = NP fast) (p : Bound) {L : Lang} (h : P fast L) :
    P fast (ask p L) ∧ P fast (allShort p L) := by
  have someTest (V : Lang) (v : P fast V) : P fast (ask p V) := by
    rw [eq]
    exact ⟨p, V, v, rfl⟩
  have dual : allShort p L = fun x => ¬ ask p (fun z => ¬ L z) x := by
    funext x
    apply propext
    simp [allShort, ask]
  rw [dual]
  exact ⟨someTest L h, complement fast (someTest _ (complement fast h))⟩

theorem fixed (eq : P fast = NP fast) (k : Nat) (ex : Bool) (L : Lang)
    (h : level fast k ex L) : P fast L := by
  induction k generalizing ex L with
  | zero => exact h
  | succ k ih =>
    obtain ⟨p, V, prev, rfl⟩ := h
    have both := eliminate fast eq p (ih _ _ prev)
    cases ex
    · exact both.2
    · exact both.1

theorem collapse : P fast = NP fast ↔ P fast = PH fast := by
  constructor
  · intro eq
    funext L
    apply propext
    exact ⟨fun h => ⟨0, h⟩, fun ⟨k, h⟩ => fixed fast eq k true L h⟩
  · intro eq
    funext L
    apply propext
    refine ⟨dummy fast, fun h => ?_⟩
    rw [eq]
    exact ⟨1, h⟩

theorem separate (ne : P fast ≠ NP fast) : ∃ L, level fast 1 true L ∧ ¬ P fast L := by
  classical
  apply Classical.byContradiction
  intro no
  apply ne
  funext L
  exact propext ⟨dummy fast, fun h => Classical.byContradiction (fun nh => no ⟨L,h,nh⟩)⟩

#print axioms first
#print axioms dummy
#print axioms complement
#print axioms eliminate
#print axioms fixed
#print axioms collapse
#print axioms separate

end FixedLevel
