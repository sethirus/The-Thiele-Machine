import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange

namespace AffineChain

abbrev W (n : Nat) := Fin n → Bool
abbrev Label (m : Nat) := Option (Fin m)
variable {m d : Nat}

def zero : W d := fun _ => false
def plus (a b : W d) : W d := fun i => a i ^^ b i
infixl:65 " ⊞ " => plus

def enc (x : Label m) : W m := fun i => decide (x = some i)

def total (v : Fin m → W d) : List (Fin m) → W d
  | [] => zero
  | j :: js => v j ⊞ total v js

def lin (out : Label m → W d) (x : W m) : W d :=
  total (fun i => if x i then out (some i) ⊞ out none else zero) (List.finRange m)

def extend (out : Label m → W d) (x : W m) : W d := out none ⊞ lin out x

theorem linear (out : Label m → W d) (x y : W m) :
    lin out (x ⊞ y) = lin out x ⊞ lin out y := by
  unfold lin
  induction List.finRange m with
  | nil => rfl
  | cons j js ih =>
    simp only [total, ih]
    funext i
    simp only [plus,zero,ite_apply]
    generalize (out (some j) i ^^ out none i) = b
    cases x j <;> cases y j <;> cases b <;>
      simp [Bool.xor_comm]

theorem at_label (out : Label m → W d) (a : Label m) : extend out (enc a) = out a := by
  have h (js : List (Fin m)) (nd : js.Nodup) :
      total (fun i => if enc a i then out (some i) ⊞ out none else zero) js =
        if a ∈ js.map some then out a ⊞ out none else zero := by
    induction js with
    | nil => simp [total]
    | cons j js ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
      rw [total, ih hd]
      funext i
      by_cases e : a = some j
      · subst a
        simp [enc,hn,plus,zero]
      · simp [enc,e,plus,zero]
  unfold extend lin
  rw [h _ (List.nodup_finRange m)]
  cases a with
  | none => funext i; simp [zero,plus]
  | some j =>
    funext i
    simp [plus]
    cases out none i <;> cases out (some j) i <;> rfl

-- The helpers can have arbitrary starting contents.
theorem two_reads (out : Label m → W d) (a : Label m) (t : W d) (r : W m) :
    (t ⊞ extend out r ⊞ lin out (r ⊞ enc a), r ⊞ enc a ⊞ enc a) =
    (t ⊞ out a,r) := by
  rw [linear, ← at_label out a] -- expand only the answer
  apply Prod.ext
  · funext i
    unfold extend
    simp only [plus]
    cases t i <;> cases out none i <;> cases lin out r i <;> cases lin out (enc a) i <;> rfl
  · funext i
    simp only [plus]
    cases r i <;> cases enc a i <;> rfl


-- A single shared encoding must allow every table, not merely one run.
def affine (T : W d → W d) : Prop :=
  ∀ x y, T (x ⊞ y) = T x ⊞ T y ⊞ T zero

theorem attainable (f : Label m → Label m) :
    ∃ T, affine T ∧ ∀ a, T (enc a) = enc (f a) := by
  let out := enc ∘ f
  refine ⟨extend out, ?_, at_label out⟩
  intro x y
  have z : lin out zero = zero := by
    have h := linear out zero zero
    have k : (zero ⊞ zero : W m) = zero := rfl
    rw [k] at h
    funext i
    have a := congrFun h i
    simp [plus] at a
    exact a
  unfold extend
  rw [linear,z]
  funext i
  simp only [plus,zero]
  cases out none i <;> cases lin out x i <;> cases lin out y i <;> rfl

def weighted (vs : Fin m → W d) (b : W m) :=
  total (fun i => if b i then vs i else zero) (List.finRange m)

-- A request can be nonlinear. Only the two views of the helper are fixed.
def handles (E : Label m → W d) (g : Label m → Bool) :=
  ∃ P Q : W d → Bool, ∀ x a, (P x ^^ Q (x ⊞ E a)) = g a

theorem sufficient (g : Label m → Bool) : handles enc g := by
  let out (a : Label m) : W 1 := fun _ => g a
  refine ⟨fun x => extend out x 0, fun x => lin out x 0, ?_⟩
  intro x a
  have h := congrFun (congrArg Prod.fst (two_reads out a zero x)) 0
  simpa [zero,plus] using h

theorem select_coord (vs : Fin m → W d) (b : W m) (j : Fin m)
    (Q : W d → Bool) (step : ∀ i x, Q (vs i ⊞ x) = (Q x ^^ decide (i = j))) :
    (Q (weighted vs b) ^^ Q zero) = b j := by
  have aux (js : List (Fin m)) (nd : js.Nodup) :
      Q (total (fun i => if b i then vs i else zero) js) =
        (Q zero ^^ (if j ∈ js then b j else false)) := by
    induction js with
    | nil => simp [total]
    | cons i js ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
      have z (v : W d) : zero ⊞ v = v := by funext a; simp [plus,zero]
      rw [total]
      by_cases e : i = j
      · subst i
        cases a : b j <;> simp [step,z,ih hd,hn]
      · cases a : b i <;> simp [step,z,ih hd,e,Ne.symm e]
  unfold weighted
  rw [aux _ (List.nodup_finRange m), if_pos (List.mem_finRange j)]
  cases b j <;> cases Q zero <;> rfl

theorem necessary (E : Label m → W d) (all_tables : ∀ g, handles E g) :
    m ≤ d := by
  let vs (i : Fin m) := E (some i) ⊞ E none
  have inj : Function.Injective (weighted vs) := by
    intro b c eq
    funext j
    obtain ⟨P,Q,h⟩ := all_tables (fun a => decide (a = some j))
    have step (i : Fin m) (x : W d) : Q (vs i ⊞ x) = (Q x ^^ decide (i = j)) := by
      have left := h (x ⊞ E none) none
      have right := h (x ⊞ E none) (some i)
      have z : x ⊞ E none ⊞ E none = x := by
        funext a; simp [plus]
      have v : x ⊞ E none ⊞ E (some i) = vs i ⊞ x := by
        funext a; simp [vs,plus,Bool.xor_comm]
      rw [z] at left
      rw [v] at right
      simp at left right
      rw [left] at right
      rw [← right]
      cases Q x <;> cases Q (vs i ⊞ x) <;> rfl
    rw [← select_coord vs b j Q step,eq,select_coord vs c j Q step]
  have h := Fintype.card_le_of_injective _ inj
  simp only [W,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

-- Apply the last table last. A recursive call can exchange the roles of
-- target and helper. The call site can ask for an arbitrary encoding.
inductive Chain (m : Nat)
  | start
  | push (xs : Chain m) (f : Label m → Label m)

def answer (a : Label m) : Chain m → Label m
  | .start => a
  | .push xs f => f (answer a xs)

def execute (a : Label m) : Chain m → (Label m → W m) → W m → W m → W m × W m
  | .start, out, t, r => (t ⊞ out a, r)
  | .push xs f, out, t, r =>
    let t₁ := t ⊞ extend (out ∘ f) r
    let (r₁,t₂) := execute a xs enc r t₁
    let t₃ := t₂ ⊞ lin (out ∘ f) r₁
    let (r₂,t₄) := execute a xs enc r₁ t₃
    (t₄,r₂)

theorem restored (a : Label m) (xs : Chain m) (out : Label m → W m) (t r : W m) :
    execute a xs out t r = (t ⊞ out (answer a xs),r) := by
  induction xs generalizing out t r with
  | start => rfl
  | push xs f ih =>
    simp only [execute,ih]
    exact two_reads (out ∘ f) (answer a xs) t r

def counts : Chain m → Nat × Nat × Nat
  | .start => (0,1,1)
  | .push xs _ =>
    let (n,starts,steps) := counts xs
    (n+1,2*starts,2*steps+2)

theorem clock (xs : Chain m) :
    let (n,starts,steps) := counts xs
    starts = 2^n ∧ steps + 2 = 3 * 2^n := by
  induction xs with
  | start => simp [counts]
  | push xs f ih =>
    simp only [counts,Nat.pow_succ] at *
    omega

#print axioms two_reads
#print axioms attainable
#print axioms sufficient
#print axioms necessary
#print axioms restored
#print axioms clock
end AffineChain
