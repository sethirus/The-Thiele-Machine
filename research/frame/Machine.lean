import Mathlib

/-!
The machine's definition and what every machine obeys about room.

This is the Coq kernel's definition (`AxSys`, `ax_a2`, `ax_grows`,
`ax_distinction`, `ax_thiele` in coq/kernel/foundation) and the theorems of
research/frame/Root.v, stated again where the quantum proofs are written.

  kernel                         here
  `ax_state`, `ax_instr`         `State`, `Instr`
  `ax_step`                      `step`
  `ax_cost : instr -> nat`       `cost : Instr → ℕ`
  `ax_rec` into a preorder       `read` into a `Preorder`
  `ax_run`, `ax_total`           `run`, `total`
  `ax_exits`                     `Exits`
  `ax_a2`                        `Toll`
  `ax_grows`                     `Grows`
  `ax_distinction starts`        `Distinction starts`
  `ax_thiele X starts`           `Member starts`

The kernel gives its order by a Boolean test. Here the order is any
preorder. A room is a finite set of states where Root.v takes a list
without repeats.
-/

universe u v w

structure System (A : Type u) [Preorder A] where
  State : Type v
  Instr : Type w
  step : State → Instr → State
  cost : Instr → ℕ
  read : State → A

namespace System
variable {A : Type u} [Preorder A] (X : System.{u, v, w} A)

def run : List X.Instr → X.State → X.State
  | [], s => s
  | i :: rest, s => run rest (X.step s i)

def total : List X.Instr → ℕ
  | [] => 0
  | i :: rest => X.cost i + total rest

/-- The step raises the reading. -/
def Exits (s : X.State) (i : X.Instr) : Prop := ¬ X.read (X.step s i) ≤ X.read s

/-- An instruction that raises the reading somewhere costs at least one. -/
def Toll : Prop := ∀ s i, X.Exits s i → 1 ≤ X.cost i

/-- No step lowers the reading. -/
def Grows : Prop := ∀ s i, X.read s ≤ X.read (X.step s i)

/-- Some run from an allowed start raises the reading. -/
def Distinction (starts : X.State → Prop) : Prop :=
  ∃ s tr, starts s ∧ ¬ X.read (X.run tr s) ≤ X.read s

def Member (starts : X.State → Prop) : Prop :=
  X.Toll ∧ X.Grows ∧ X.Distinction starts

theorem run_append (a b : List X.Instr) (s : X.State) :
    X.run (a ++ b) s = X.run b (X.run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => exact ih (X.step s i)

theorem total_append (a b : List X.Instr) : X.total (a ++ b) = X.total a + X.total b := by
  induction a with
  | nil => simp [total]
  | cons i a ih =>
    show X.cost i + X.total (a ++ b) = X.cost i + X.total a + X.total b
    omega

theorem run_rises (g : X.Grows) (tr : List X.Instr) (s : X.State) :
    X.read s ≤ X.read (X.run tr s) := by
  induction tr generalizing s with
  | nil => exact le_rfl
  | cons i tr ih => exact (g s i).trans (ih (X.step s i))

/-- A raised reading never returns to its start. -/
theorem no_return (g : X.Grows) {x : X.State} {tr : List X.Instr} (back : List X.Instr)
    (up : ¬ X.read (X.run tr x) ≤ X.read x) : X.run back (X.run tr x) ≠ x := by
  intro e
  apply up
  have le := X.run_rises g back (X.run tr x)
  rw [e] at le
  exact le

/-- A run that raises the reading has a step that raises it. -/
theorem raising_step (tr : List X.Instr) (x : X.State)
    (up : ¬ X.read (X.run tr x) ≤ X.read x) :
    ∃ a i b, tr = a ++ i :: b ∧ X.Exits (X.run a x) i := by
  induction tr generalizing x with
  | nil => exact absurd le_rfl up
  | cons i tr ih =>
    by_cases here : X.read (X.step x i) ≤ X.read x
    · have up' : ¬ X.read (X.run tr (X.step x i)) ≤ X.read (X.step x i) :=
        fun le => up (le.trans here)
      obtain ⟨a, j, b, e, ex⟩ := ih (X.step x i) up'
      exact ⟨i :: a, j, b, by rw [e]; rfl, ex⟩
    · exact ⟨[], i, tr, rfl, here⟩

/-- The kernel's floor: a run that raises the reading costs at least one. -/
theorem floor (t : X.Toll) (tr : List X.Instr) (s : X.State)
    (up : ¬ X.read (X.run tr s) ≤ X.read s) : 1 ≤ X.total tr := by
  obtain ⟨a, i, b, e, ex⟩ := X.raising_step tr s up
  subst e
  rw [total_append]
  have paid := t _ _ ex
  show 1 ≤ X.total a + (X.cost i + X.total b)
  omega

def ClosedUnder (room : Set X.State) (i : X.Instr) : Prop := ∀ s ∈ room, X.step s i ∈ room
def Closed (room : Set X.State) : Prop := ∀ i, X.ClosedUnder room i
def KeepsApart (room : Set X.State) (i : X.Instr) : Prop :=
  ∀ b ∈ room, ∀ c ∈ room, X.step b i = X.step c i → b = c

theorem closed_run {room : Set X.State} (cl : X.Closed room) (tr : List X.Instr)
    {s : X.State} (hs : s ∈ room) : X.run tr s ∈ room := by
  induction tr generalizing s with
  | nil => exact hs
  | cons i tr ih => exact ih (cl i s hs)

/-- Growth alone: a raising instruction sends two states of any finite room
    it does not leave to one. -/
theorem raise_merges (g : X.Grows) {room : Set X.State} (fin : room.Finite)
    {s : X.State} {i : X.Instr} (cl : X.ClosedUnder room i) (hs : s ∈ room)
    (ex : X.Exits s i) : ¬ X.KeepsApart room i := by
  intro apart
  let f : X.State → X.State := fun y => X.step y i
  have inside : ∀ k, f^[k] s ∈ room := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih => rw [Function.iterate_succ_apply']; exact cl _ ih
  obtain ⟨a, b, lt, e⟩ := fin.exists_lt_map_eq_of_forall_mem inside
  have cancel : ∀ a d, f^[a] s = f^[a + d] s → s = f^[d] s := by
    intro a
    induction a with
    | zero => intro d e; simpa using e
    | succ a ih =>
      intro d e
      apply ih d
      have h : a + 1 + d = a + d + 1 := by omega
      rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
      exact apart _ (inside a) _ (inside (a + d)) e
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  have back := cancel a (d + 1) e
  have rise : ∀ k (y : X.State), X.read y ≤ X.read (f^[k] y) := by
    intro k
    induction k with
    | zero => intro y; exact le_rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply]
      exact (g y i).trans (ih (f y))
  have h := rise d (f s)
  rw [← Function.iterate_succ_apply, ← back] at h
  exact ex h

/-- A finite room closed under the instructions and holding the starts has
    a priced move that raises the reading and sends two of its states to one. -/
theorem toll_on_the_merge {starts : X.State → Prop} (H : X.Member starts)
    {room : Set X.State} (fin : room.Finite) (cl : X.Closed room)
    (begin : ∀ x, starts x → x ∈ room) :
    ∃ s i, s ∈ room ∧ X.Exits s i ∧ 1 ≤ X.cost i ∧ ¬ X.KeepsApart room i := by
  obtain ⟨t, g, x, tr, start, up⟩ := H
  obtain ⟨a, i, b, -, ex⟩ := X.raising_step tr x up
  have inside := X.closed_run cl a (begin x start)
  exact ⟨_, i, inside, ex, t _ _ ex, X.raise_merges g fin (cl i) inside ex⟩

theorem no_finite_room {starts : X.State → Prop} (H : X.Member starts)
    {room : Set X.State} (fin : room.Finite) (cl : X.Closed room)
    (begin : ∀ x, starts x → x ∈ room) : ¬ ∀ i, X.KeepsApart room i := by
  intro apart
  obtain ⟨s, i, -, -, -, merges⟩ := X.toll_on_the_merge H fin cl begin
  exact merges (apart i)

/-- Turns of one word. -/
def turns (tr : List X.Instr) : ℕ → X.State → X.State
  | 0, s => s
  | n + 1, s => X.run tr (turns tr n s)

def StepInjective (i : X.Instr) : Prop := ∀ b c, X.step b i = X.step c i → b = c

theorem turns_shift (tr : List X.Instr) (n : ℕ) (s : X.State) :
    X.turns tr n (X.run tr s) = X.run tr (X.turns tr n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show X.run tr (X.turns tr n (X.run tr s)) = X.run tr (X.run tr (X.turns tr n s))
    rw [ih]

theorem turns_rise (g : X.Grows) (tr : List X.Instr) (n : ℕ) (s : X.State) :
    X.read s ≤ X.read (X.turns tr n s) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (X.run_rises g tr _)

theorem run_apart (inj : ∀ i, X.StepInjective i) (tr : List X.Instr) :
    ∀ b c, X.run tr b = X.run tr c → b = c := by
  induction tr with
  | nil => intro b c e; exact e
  | cons i tr ih => intro b c e; exact inj i b c (ih _ _ e)

theorem turns_apart (g : X.Grows) (inj : ∀ i, X.StepInjective i) {tr : List X.Instr}
    {x : X.State} (up : ¬ X.read (X.run tr x) ≤ X.read x) :
    Function.Injective (fun n => X.turns tr n x) := by
  have later : ∀ m k, X.turns tr m x ≠ X.turns tr (m + (k + 1)) x := by
    intro m
    induction m with
    | zero =>
      intro k e
      apply up
      have le := X.turns_rise g tr k (X.run tr x)
      rw [turns_shift] at le
      have e' : x = X.run tr (X.turns tr k x) := by
        have h : 0 + (k + 1) = k + 1 := by omega
        rw [h] at e
        exact e
      rw [← e'] at le
      exact le
    | succ m ih =>
      intro k e
      have h : m + 1 + (k + 1) = m + (k + 1) + 1 := by omega
      rw [h] at e
      exact ih k (X.run_apart inj tr _ _ e)
  intro m n e
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    exact later m k e
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
    exact later n k e.symm

/-- Without merges, T turns of a raising word need more than T places. -/
theorem room_for_turns {starts : X.State → Prop} (H : X.Member starts)
    (inj : ∀ i, X.StepInjective i) :
    ∃ x tr, starts x ∧ ∀ (room : Finset X.State) (T : ℕ),
      (∀ n ≤ T, X.turns tr n x ∈ room) → T + 1 ≤ room.card := by
  obtain ⟨-, g, x, tr, start, up⟩ := H
  refine ⟨x, tr, start, ?_⟩
  intro room T holds
  have count := Finset.card_le_card_of_injOn (s := Finset.range (T + 1)) (t := room)
    (fun n => X.turns tr n x)
    (fun n hn => holds n (by have := Finset.mem_range.mp hn; omega))
    ((X.turns_apart g inj up).injOn)
  simpa using count

/-- The three parts together. -/
theorem root {starts : X.State → Prop} (H : X.Member starts) :
    (∀ (x : X.State) (tr back : List X.Instr), ¬ X.read (X.run tr x) ≤ X.read x →
      X.run back (X.run tr x) ≠ x) ∧
    (∀ room : Set X.State, room.Finite → X.Closed room → (∀ x, starts x → x ∈ room) →
      ∃ s i, s ∈ room ∧ X.Exits s i ∧ 1 ≤ X.cost i ∧ ¬ X.KeepsApart room i) ∧
    ((∀ i, X.StepInjective i) →
      ∃ x tr, starts x ∧ ∀ (room : Finset X.State) (T : ℕ),
        (∀ n ≤ T, X.turns tr n x ∈ room) → T + 1 ≤ room.card) :=
  ⟨fun _ _ back up => X.no_return H.2.1 back up,
   fun _ fin cl begin => X.toll_on_the_merge H fin cl begin,
   fun inj => X.room_for_turns H inj⟩

end System

/-- The smallest member: one switch that stays on, pressed for one. -/
def latch : System Bool where
  State := Bool
  Instr := Unit
  step := fun _ _ => true
  cost := fun _ => 1
  read := id

theorem latch_member : latch.Member (fun s => s = false) := by
  refine ⟨fun _ _ _ => le_rfl, ?_, false, [()], rfl, ?_⟩
  · intro s i
    cases s
    · show (false : Bool) ≤ true
      decide
    · exact le_rfl
  · show ¬ ((true : Bool) ≤ false)
    decide

/-- The same switch pressed for nothing is not a member. -/
def freeLatch : System Bool := { latch with cost := fun _ => 0 }

theorem freeLatch_not_member (starts : Bool → Prop) : ¬ freeLatch.Member starts := by
  intro H
  have paid := H.1 false () (show ¬ ((true : Bool) ≤ false) by decide)
  exact absurd paid (by decide)

#print axioms System.no_return
#print axioms System.floor
#print axioms System.raise_merges
#print axioms System.toll_on_the_merge
#print axioms System.no_finite_room
#print axioms System.room_for_turns
#print axioms System.root
#print axioms latch_member
#print axioms freeLatch_not_member
