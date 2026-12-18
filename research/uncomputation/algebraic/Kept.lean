import Machine
import Calls
import chains.BinaryChain

/- Two programs that erase nothing, built as machines.

   A worker has a board and moves on it. Beside the board sits a record,
   open or kept. The record is the reading. `Keep` is the only priced move
   and the only move that can raise the reading, and it raises it only when
   the board holds the answer. This is the construction used for the strip,
   the tree and the registers in research/frame.

   The three-bit tree program of Calls.lean and the two-bit chain program
   of BinaryChain.lean are members built this way. Their boards start
   holding anything and every move on the board is one to one. -/
namespace Kept

variable {Board Move : Type}

abbrev machine (act : Move → Board → Board) (holds : Board → Bool) : System Bool where
  State := Board × Bool
  Instr := Option Move
  step := fun s m => match m with
    | some m => (act m s.1, s.2)
    | none => if holds s.1 then (s.1, true) else s
  cost := fun m => match m with
    | some _ => 0
    | none => 1
  read := Prod.snd

/-- The board after a list of moves. -/
def work (act : Move → Board → Board) (p : List Move) (b : Board) : Board :=
  p.foldl (fun r m => act m r) b

theorem work_append (act : Move → Board → Board) (p q : List Move) (b : Board) :
    work act (p ++ q) b = work act q (work act p b) :=
  List.foldl_append ..

theorem run_work (act : Move → Board → Board) (holds : Board → Bool) (p : List Move)
    (b : Board) (r : Bool) :
    (machine act holds).run (p.map some) (b, r) = (work act p b, r) := by
  induction p generalizing b with
  | nil => rfl
  | cons m p ih => exact ih (act m b)

theorem total_work (act : Move → Board → Board) (holds : Board → Bool) (p : List Move) :
    (machine act holds).total (p.map some) = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    show 0 + (machine act holds).total (p.map some) = 0
    rw [ih]

/-- Only `Keep` can raise the reading, and it costs one. -/
theorem toll (act : Move → Board → Board) (holds : Board → Bool) : (machine act holds).Toll := by
  intro s m up
  cases m with
  | none => exact le_rfl
  | some m => exact absurd (le_refl s.2) up

theorem grows (act : Move → Board → Board) (holds : Board → Bool) : (machine act holds).Grows := by
  intro s m
  cases m with
  | some m => exact le_refl s.2
  | none =>
    show s.2 ≤ (if holds s.1 then (s.1, true) else s).2
    split
    · exact Bool.le_true _
    · exact le_refl s.2

/-- The priced move sends the open state and the kept state to one. -/
theorem keep_merges (act : Move → Board → Board) (holds : Board → Bool) (b : Board)
    (h : holds b = true) :
    (machine act holds).step (b, false) none = (machine act holds).step (b, true) none := by
  show (if holds b then (b, true) else (b, false)) = (if holds b then (b, true) else (b, true))
  simp [h]

/-- If every move on the board is one to one, every unpriced instruction is. -/
theorem free_moves_lose_nothing (act : Move → Board → Board) (holds : Board → Bool)
    (inj : ∀ m, Function.Injective (act m)) (m : Move) :
    Function.Injective fun s => (machine act holds).step s (some m) := by
  intro s t e
  have e' : (act m s.1, s.2) = (act m t.1, t.2) := e
  obtain ⟨board, record⟩ := Prod.mk.inj e'
  exact Prod.ext (inj m board) record

/-- A worker that can reach a board holding the answer is a member, and
    its run that keeps the answer has total price one. -/
theorem member (act : Move → Board → Board) (holds : Board → Bool) (start : Board)
    (p : List Move) (h : holds (work act p start) = true) :
    (machine act holds).Member (fun s => s = (start, false)) ∧
    (machine act holds).total (p.map some ++ [none]) = 1 ∧
    (machine act holds).read ((machine act holds).run (p.map some ++ [none]) (start, false)) = true := by
  have r : (machine act holds).run (p.map some ++ [none]) (start, false) =
      (work act p start, true) := by
    rw [System.run_append, run_work]
    show (if holds (work act p start) then (work act p start, true)
      else (work act p start, false)) = _
    simp [h]
  refine ⟨⟨toll act holds, grows act holds, (start, false), p.map some ++ [none], rfl, ?_⟩, ?_, ?_⟩
  · rw [r]
    show ¬ (true ≤ false)
    decide
  · rw [System.total_append, total_work]
    rfl
  · rw [r]

/-! ## The two-bit chain program -/

/-- Two bits that start holding anything follow a chain of one-bit tables of
    any length. The machine is a member, every move on the two bits is one
    to one, and the run that keeps the answer has total price one. -/
theorem chain (f : BinaryChain.Tables) (x : Bool) (is : List Nat) (s : BinaryChain.Pair) :
    let X := machine (BinaryChain.step f x)
      (fun b => b == BinaryChain.add false (BinaryChain.value f x is) s)
    X.Member (fun u => u = (s, false)) ∧
    (∀ g, Function.Injective (BinaryChain.step f x g)) ∧
    ∃ tr, X.total tr = 1 ∧ X.read (X.run tr (s, false)) = true := by
  intro X
  have len : 2 * is.length ≤ is.length * (is.length + 1) := by
    rw [Nat.mul_succ, Nat.two_mul]
    exact Nat.add_le_add_right (Nat.le_mul_self is.length) is.length
  obtain ⟨p, -, good⟩ := BinaryChain.uniform is.length is len false
  have at_end : work (BinaryChain.step f x) p s =
      BinaryChain.add false (BinaryChain.value f x is) s := good f x s
  have h : (fun b => b == BinaryChain.add false (BinaryChain.value f x is) s)
      (work (BinaryChain.step f x) p s) = true := by
    simp [at_end]
  obtain ⟨m, t, r⟩ := member (BinaryChain.step f x)
    (fun b => b == BinaryChain.add false (BinaryChain.value f x is) s) s p h
  exact ⟨m, fun g => Function.LeftInverse.injective (BinaryChain.reversible f x g), _, t, r⟩

/-! ## The three-bit tree program -/

open Calls

/-- The moves of the tree program on its three bits. -/
inductive Op
  | add (g : Table)
  | flip (x : Bool)
  | rot

def Op.act : Op → Bits → Bits
  | .add g, s => addQ g s
  | .flip x, s => (s.1 ^^ x, s.2)
  | .rot, s => Calls.rot s

def onLeft (c : List Op) : List Op := [Op.rot] ++ c ++ [Op.rot, Op.rot]
def onRight (c : List Op) : List Op := [Op.rot, Op.rot] ++ c ++ [Op.rot]

/-- The program of Calls.lean written out as a list of moves. -/
def code : {h : ℕ} → Tree h → List Op
  | _, .leaf x => [Op.flip x]
  | _, .node f l r =>
    [Op.add (q f 0)] ++ onLeft (code l) ++ [Op.add (q f 1)] ++ onRight (code r) ++
      [Op.add (q f 2)] ++ onLeft (code l) ++ [Op.add (q f 3)] ++ onRight (code r)

theorem code_runs {h : ℕ} (t : Tree h) (s : Bits) : work Op.act (code t) s = program t s := by
  induction t generalizing s with
  | leaf x => rfl
  | node f l r hl hr =>
    simp only [code, onLeft, onRight, work_append, hl, hr]
    rfl

theorem op_injective (o : Op) : Function.Injective o.act := by
  cases o with
  | add g =>
    refine Function.LeftInverse.injective (g := Op.act (.add g)) fun s => ?_
    obtain ⟨a, b, c⟩ := s
    show ((a ^^ g b c) ^^ g b c, b, c) = (a, b, c)
    cases a <;> cases g b c <;> rfl
  | flip x =>
    refine Function.LeftInverse.injective (g := Op.act (.flip x)) fun s => ?_
    obtain ⟨a, b, c⟩ := s
    cases a <;> cases x <;> rfl
  | rot =>
    refine Function.LeftInverse.injective (g := fun s => Calls.rot (Calls.rot s)) fun s => ?_
    obtain ⟨a, b, c⟩ := s
    rfl

/-- Three bits that start holding anything give the root of a tree of any
    height. The machine is a member, every move on the three bits is one to
    one, and the run that keeps the answer has total price one. -/
theorem tree {h : ℕ} (t : Tree h) (s : Bits) :
    let X := machine Op.act (fun b => b == (s.1 ^^ value t, s.2))
    X.Member (fun u => u = (s, false)) ∧
    (∀ o : Op, Function.Injective o.act) ∧
    ∃ tr, X.total tr = 1 ∧ X.read (X.run tr (s, false)) = true := by
  intro X
  have good : (fun b => b == (s.1 ^^ value t, s.2)) (work Op.act (code t) s) = true := by
    simp [code_runs, restore]
  obtain ⟨m, c, r⟩ := member Op.act (fun b => b == (s.1 ^^ value t, s.2)) s (code t) good
  exact ⟨m, op_injective, _, c, r⟩

#print axioms keep_merges
#print axioms free_moves_lose_nothing
#print axioms member
#print axioms chain
#print axioms tree
end Kept
