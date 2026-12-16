import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.Group

/- A gate may read one input and apply a permutation. The lower
   bound works for any group. The order of execution for concrete
   permutations is recorded in exampleWord below. -/
namespace Calls

variable {G : Type} [Group G]
abbrev Gate (G : Type) := ℕ × (Bool → G)
abbrev Word (G : Type) := List (Gate G)
def reads (p : Word G) (i : ℕ) := (p.map Prod.fst).count i

def run (f : ℕ → Bool) : Word G → G
 | [] => 1
 | (a,u)::p => u (f a) * run f p

omit [Group G] in
@[simp] lemma reads_cons (i a : ℕ) (u : Bool → G) (p : Word G) :
    reads ((a,u)::p) i = (if a = i then 1 else 0) + reads p i := by
  simp [reads, List.count_cons, Nat.add_comm]

omit [Group G] in
@[simp] lemma reads_app (i : ℕ) (p q : Word G) :
    reads (p ++ q) i = reads p i + reads q i := by
  simp [reads]

@[simp] lemma run_app (f : ℕ → Bool) (p q : Word G) :
    run f (p ++ q) = run f p * run f q := by
  induction p with
  | nil => simp [run]
  | cons a p ih => rcases a with ⟨i,u⟩; simp [run, ih, mul_assoc]

lemma ignores {p : Word G} {i : ℕ} (h : reads p i = 0)
    {f g : ℕ → Bool} (e : ∀ a, a ≠ i → f a = g a) : run f p = run g p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨j,u⟩
    simp only [reads_cons] at h
    have ne : j ≠ i := by intro eq; simp [eq] at h
    rw [run, run, e j ne, ih (by omega)]



def Rect (a b c d : G) := d = b * a⁻¹ * c ∨ d = c * a⁻¹ * b
def Apart (i : ℕ) (a b : ℕ → Bool) := ∀ j, j ≠ i → a j = b j

/- With two singly read bits in a segment, three settings determine
   the fourth. Which product works depends on the order of the reads. -/
theorem rectangle {a b c d : ℕ → Bool} {i j : ℕ} (ne : i ≠ j)
    (ab : Apart i a b) (cd : Apart i c d) (ac : Apart j a c) (bd : Apart j b d)
    {p : Word G} (hi : reads p i ≤ 1) (hj : reads p j ≤ 1) :
    Rect (run a p) (run b p) (run c p) (run d p) := by
  induction p with
  | nil => simp [Rect, run]
  | cons z p ih =>
    rcases z with ⟨k,u⟩
    simp only [reads_cons] at hi hj
    simp only [run]
    by_cases ki : k = i
    · subst k
      have hi' : reads p i = 0 := by simp at hi; omega
      left
      rw [← ac i ne, ← bd i ne, ← ignores hi' ab, ← ignores hi' cd]
      group
    by_cases kj : k = j
    · subst k
      have hj' : reads p j = 0 := by simp at hj; omega
      right
      rw [← ab j ne.symm, ← cd j ne.symm, ← ignores hj' ac, ← ignores hj' bd]
      group
    rw [← ab k ki, ← cd k ki, ← ac k kj]
    rcases ih (by omega) (by omega) with h|h
    · left; rw [h]; group
    · right; rw [h]; group

lemma central {x y a b c d : G} (r : Rect a b c d)
    (A : x * a * y = a) (B : x * b * y = b) (C : x * c * y = c) : x * d * y = d := by
  have aux : ∀ m n : G, x * m * y = m → x * n * y = n →
      x * (m * a⁻¹ * n) * y = m * a⁻¹ * n := by
    intro m n hm hn
    calc
      _ = (x*m*y) * (x*a*y)⁻¹ * (x*n*y) := by group
      _ = _ := by rw [hm, A, hn]
  rcases r with h|h
  · rw [h]; exact aux b c B C
  · rw [h]; exact aux c b C B


def Detects (n : ℕ) (p : Word G) :=
  ∀ f, run f p = 1 ↔ ∃ j, j < n ∧ f j = false

lemma rotate {p q : Word G} {n : ℕ} (h : Detects n (p ++ q)) :
    Detects n (q ++ p) := by
  intro f
  rw [← h f, run_app, run_app, mul_eq_one_comm]

omit [Group G] in
lemma cut (p : Word G) (i : ℕ) (h : 0 < reads p i) :
    ∃ a u b, p = a ++ (i,u)::b ∧ reads a i = 0 := by
  induction p with
  | nil => simp [reads] at h
  | cons g p ih =>
    rcases g with ⟨j,v⟩
    by_cases e : j = i
    · exact ⟨[], v, p, by simp [e, reads]⟩
    simp [e] at h
    obtain ⟨a,u,b,r,s⟩ := ih h
    exact ⟨(j,v)::a, u, b, by rw [r]; simp [e,s]⟩

def off (i : ℕ) (f : ℕ → Bool) (j : ℕ) := if j = i then false else f j

lemma once {n i : ℕ} (hi : i < n) (hn : 2 ≤ n) {p : Word G}
    (h : Detects n p) : 2 ≤ reads p i := by
  let f := fun _ : ℕ => true
  have neg : run f p ≠ 1 := by simp [h f, f]
  have yes : run (off i f) p = 1 := (h _).mpr ⟨i, hi, by simp [off]⟩
  by_cases hz : reads p i = 0
  · exact (neg ((ignores hz (f:=f) (g:=off i f) (by intro a ne; simp [off,ne])).trans yes)).elim
  obtain ⟨a,u,b,r,s⟩ := cut p i (by omega)
  subst p
  simp only [reads_app,reads_cons,if_true] at *
  by_contra! small
  have e : reads b i = 0 := by omega
  let j := if i = 0 then 1 else 0
  have hj : j < n := by unfold j; split <;> omega
  have ne : j ≠ i := by unfold j; split <;> omega
  have same (g : ℕ → Bool) (q : Word G) (c : reads q i = 0) :
      run (off i g) q = run g q :=
    ignores c (by intro k d; simp [off,d])
  have eq : run (off i (off j f)) (a ++ (i,u)::b) = run (off j f) (a ++ (i,u)::b) :=
    ((h _).mpr ⟨i,hi,by simp [off]⟩).trans ((h _).mpr ⟨j,hj,by simp [off]⟩).symm
  simp only [run_app,run,same _ _ s,same _ _ e] at eq yes
  simp [off,ne.symm,f] at eq
  apply neg
  simpa [run,f,off,eq] using yes

/- Read i just twice, with segments a and b in between. Holding i at
   zero must give the identity. Cancel b to test the other setting. -/
lemma stable {n i : ℕ} {a b : Word G} {u v : Bool → G} (hi : i < n)
    (s : reads a i = 0) (t : reads b i = 0)
    (h : Detects n ((i,u)::(a ++ (i,v)::b))) (f : ℕ → Bool) (onx : f i = true) :
    (u false)⁻¹ * u true * run f a * (v true * (v false)⁻¹) = run f a ↔
      ∃ j, j < n ∧ f j = false := by
  have eq := (h (off i f)).mpr ⟨i,hi,by simp [off]⟩
  have E : Apart i (off i f) f := by intro k d; simp [off,d]
  rw [run,run_app,run,ignores s E,ignores t E,show off i f i=false by simp [off]] at eq
  rw [← h f, run,run_app,run,onx,← eq]
  have cancel (x y : G) : x = y ↔ u false * (x * (v false * run f b)) =
      u false * (y * (v false * run f b)) := by simp
  rw [cancel _ (run f a)]
  simp [mul_assoc]

theorem scarce {n i j k : ℕ} {a b : Word G} {u v : Bool → G}
    (hi : i < n) (hj : j < n) (hk : k < n)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (s : reads a i = 0) (t : reads b i = 0)
    (h : Detects n ((i,u)::(a ++ (i,v)::b))) :
    reads a j ≤ 1 → reads a k ≤ 1 → False := by
  intro pj pk
  let f := fun _ : ℕ => true
  have r := rectangle (a:=off j (off k f)) (b:=off k f) (c:=off j f) (d:=f)
    jk (by intro x ne; simp [off,ne]) (by intro x ne; simp [off,ne])
    (by intro x ne; simp [off,ne]) (by intro x ne; simp [off,ne]) pj pk
  have use := stable hi s t h
  have impossible := (use f rfl).mp
    (central r ((use _ (by simp [off,ij,ik,f])).mpr ⟨j,hj,by simp [off]⟩)
      ((use _ (by simp [off,ik,f])).mpr ⟨k,hk,by simp [off]⟩)
      ((use _ (by simp [off,ij,f])).mpr ⟨j,hj,by simp [off]⟩))
  simp [f] at impossible

omit [Group G] in
lemma twice {p : Word G} {i : ℕ} (r : reads p i = 2) :
    ∃ a u b v c, p = a ++ (i,u)::(b ++ (i,v)::c) ∧
        reads a i = 0 ∧ reads b i = 0 ∧ reads c i = 0 := by
  obtain ⟨a,u,d,E,A⟩ := cut p i (by omega)
  have e : reads d i = 1 := by simp [E,A] at r; omega
  obtain ⟨b,v,c,F,B⟩ := cut d i (by omega)
  exact ⟨a,u,b,v,c,by rw [E,F],A,B,by simpa [F,B] using e⟩

lemma touches {n i j : ℕ} {a b : Word G} {u v : Bool → G}
    (hi : i < n) (hj : j < n) (ij : i ≠ j)
    (s : reads a i = 0) (t : reads b i = 0)
    (h : Detects n ((i,u)::(a ++ (i,v)::b))) : 1 ≤ reads a j := by
  by_contra! none
  let f := fun _ : ℕ => true
  have E := (stable hi s t h (off j f) (by simp [off,ij,f])).mpr ⟨j,hj,by simp [off]⟩
  have J : Apart j (off j f) f := by intro k ne; simp [off,ne]
  rw [ignores (p:=a) (i:=j) (by omega) J] at E
  have impossible := (stable hi s t h f rfl).mp E
  simp [f] at impossible

theorem pair {n i j k : ℕ} {p : Word G}
    (h : Detects n p) (hi : i < n) (hj : j < n) (hk : k < n)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ci : reads p i = 2) (cj : reads p j = 2) : 4 ≤ reads p k := by
  obtain ⟨a,u,b,v,c,E,A,B,C⟩ := twice ci
  rw [E] at h cj ⊢
  have t : reads (c ++ a) i = 0 := by simp [A,C]
  have H := rotate h
  simp only [List.cons_append,List.append_assoc] at H
  have P := scarce hi hj hk ij ik jk B t H
  have H' : Detects n ((i,v)::((c ++ a) ++ (i,u)::b)) := by
    have q : Detects n (((i,u)::b) ++ ((i,v)::(c ++ a))) := by simpa using H
    exact rotate q
  have Q := scarce hi hj hk ij ik jk t B H'
  have R := touches hi hj ij B t H
  have S := touches hi hj ij t B H'
  rw [reads_app] at S
  simp [ij,ik] at cj P Q ⊢
  omega


open Finset
omit [Group G] in
lemma budget (p : Word G) (S : Finset ℕ) : ∑ i ∈ S, reads p i ≤ p.length := by
  induction p with
  | nil => simp [reads]
  | cons g p ih =>
    rcases g with ⟨i,u⟩
    simp only [reads_cons, sum_add_distrib, List.length_cons]
    rw [sum_ite_eq]
    split <;> omega

omit [Group G] in
lemma segment (a : Word G) (S : Finset ℕ)
    (h : ∀ j ∈ S, 1 ≤ reads a j)
    (e : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → reads a j ≤ 1 → reads a k ≤ 1 → False) :
    2*S.card ≤ a.length + 1 := by
  by_cases small : ∃ j ∈ S, reads a j ≤ 1
  · obtain ⟨j,hj,b⟩ := small
    have c : ∑ k ∈ S.erase j, 2 ≤ ∑ k ∈ S.erase j, reads a k := by
      apply sum_le_sum
      intro k hk
      obtain ⟨ne,mem⟩ := mem_erase.mp hk
      by_contra! smallk; exact e j hj k mem ne.symm b (by omega)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem hj] at c
    have d := budget a S
    rw [← add_sum_erase S _ hj] at d
    have := h j hj
    omega
  · push Not at small
    have c : ∑ _k ∈ S, 2 ≤ ∑ k ∈ S, reads a k := sum_le_sum (fun k hk => small k hk)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at c
    have := budget a S
    omega


lemma cut_bound {n i : ℕ} {a b : Word G} {u v : Bool → G}
    (hi : i < n) (s : reads a i = 0) (t : reads b i = 0)
    (h : Detects n ((i,u)::(a ++ (i,v)::b))) :
    2*(n-1) ≤ a.length + 1 := by
  have d := segment a ((range n).erase i)
    (fun j hj => touches hi (mem_range.mp (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm s t h)
    (fun j hj k hk => fun ne => scarce hi (mem_range.mp (mem_erase.mp hj).2)
      (mem_range.mp (mem_erase.mp hk).2) (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm ne s t h)
  rwa [card_erase_of_mem (mem_range.mpr hi),card_range] at d

theorem lower {n : ℕ} {p : Word G} (hn : 2 ≤ n) (h : Detects n p) :
    min (3*n) (4*n-4) ≤ p.length := by
  by_cases hit : ∃ i, i < n ∧ reads p i = 2
  · obtain ⟨i,hi,ci⟩ := hit
    obtain ⟨a,u,b,v,c,E,A,B,C⟩ := twice ci
    rw [E] at h ⊢
    have t : reads (c ++ a) i = 0 := by simp [A,C]
    have H := rotate h
    simp only [List.cons_append,List.append_assoc] at H
    have P := cut_bound hi B t H
    have H' : Detects n ((i,v)::((c ++ a) ++ (i,u)::b)) := by
      have q : Detects n (((i,u)::b) ++ ((i,v)::(c ++ a))) := by simpa using H
      exact rotate q
    have Q := cut_bound hi t B H'
    simp only [List.length_append,List.length_cons] at Q ⊢
    omega
  · have c : ∑ _k ∈ range n, 3 ≤ ∑ k ∈ range n, reads p k := by
      apply sum_le_sum
      intro k hk
      have a := once (mem_range.mp hk) hn h
      have b : reads p k ≠ 2 := fun e => hit ⟨k,mem_range.mp hk,e⟩
      omega
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_range] at c
    have := budget p (range n)
    omega

theorem fork {p : Word G} (h : Detects 3 p) : 8 ≤ p.length :=
  lower (n:=3) (by decide) h

/- Charge a child query its full implementation cost. Constant operations
   remain in the length. The left and right slots have labels 0 and 1. -/
def charge (p : Word G) (l r : ℕ) :=
  p.length + reads p 0 * (l-1) + reads p 1 * (r-1)

theorem weighted {p : Word G} (h : Detects 3 p) (l r : ℕ) :
    4 + 2*l + 2*r ≤ charge p l r := by
  have a := fork h
  have b := Nat.mul_le_mul_right (l-1) (once (i:=0) (by decide) (by decide) h)
  have c := Nat.mul_le_mul_right (r-1) (once (i:=1) (by decide) (by decide) h)
  unfold charge
  omega

def time : ℕ → ℕ
  | 0 => 1
  | k+1 => 4 + 4*time k

/- Whole charges completed child calls. Only the necessary AND test
   is imposed at each fork here. The upper construction below also
   returns the correct toggle on arbitrary Boolean tables. -/
inductive Whole (G : Type) [Group G] : ℕ → ℕ → Prop
  | leaf (t : ℕ) (pos : 1 ≤ t) : Whole G 0 t
  | node {k l r : ℕ} (p : Word G) (test : Detects 3 p)
    (left : Whole G k l) (right : Whole G k r) : Whole G (k+1) (charge p l r)

theorem whole {k t : ℕ} (p : Whole G k t) : time k ≤ t := by
  induction p with
  | leaf t pos => exact pos
  | @node k l r p test _ _ hl hr =>
    have := weighted test l r
    rw [time]
    omega

theorem formula (k : ℕ) : 3 * time k + 4 = 7 * 4^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [time,pow_succ,← mul_assoc,← ih]; omega

/- The same four addends as regprog.boc_q, for every truth table
   and every starting triple (out,x,y). -/
abbrev Bits := Bool × Bool × Bool
abbrev Table := Bool → Bool → Bool

def swapX (l : Bool) (s : Bits) : Bits := (s.1, s.2.1 ^^ l, s.2.2)
def swapY (r : Bool) (s : Bits) : Bits := (s.1, s.2.1, s.2.2 ^^ r)
def addQ (q : Table) (s : Bits) : Bits := (s.1 ^^ q s.2.1 s.2.2, s.2)
def q (f : Table) (i : ℕ) (x y : Bool) :=
  let a := f false false
  let b := a ^^ f true false
  let c := a ^^ f false true
  let d := b ^^ f false true ^^ f true true
  let w := d && x && y
  match i with
  | 0 => w ^^ (b && x) ^^ a
  | 1 => w ^^ (b && x) ^^ (c && y)
  | 2 => w ^^ (c && y)
  | _ => w

def eight (f : Table) (l r : Bool) (s : Bits) :=
  s |> addQ (q f 0) |> swapX l |> addQ (q f 1) |> swapY r |>
    addQ (q f 2) |> swapX l |> addQ (q f 3) |> swapY r

theorem correct (f : Table) (l r : Bool) (s : Bits) :
    eight f l r s = (s.1 ^^ f l r, s.2) := by
  have all : ∀ a b c d l r o x y : Bool,
      let g : Table := fun i j => if i then (if j then d else c) else (if j then b else a)
      eight g l r (o,x,y) = (o ^^ g l r,x,y) := by decide
  have eq : (fun i j : Bool =>
      if i then (if j then f true true else f true false)
      else (if j then f false true else f false false)) = f := by
    funext i j; cases i <;> cases j <;> rfl
  specialize all (f false false) (f false true) (f true false) (f true true)
      l r s.1 s.2.1 s.2.2
  dsimp only at all
  rw [eq] at all; cases l <;> cases r <;> exact all


abbrev P := Equiv.Perm Bits
def togX (l : Bool) : P :=
  ⟨swapX l, swapX l, by rintro ⟨o,x,y⟩; cases l <;> cases x <;> rfl,
    by rintro ⟨o,x,y⟩; cases l <;> cases x <;> rfl⟩
def togY (r : Bool) : P :=
  ⟨swapY r, swapY r, by rintro ⟨o,x,y⟩; cases r <;> cases y <;> rfl,
    by rintro ⟨o,x,y⟩; cases r <;> cases y <;> rfl⟩
def togQ (g : Table) : P :=
  ⟨addQ g, addQ g, by rintro ⟨o,x,y⟩; simp [addQ],
    by rintro ⟨o,x,y⟩; simp [addQ]⟩

def andGate (i : ℕ) (z : Bool) := togQ (q (fun x y => z && x && y) i)
-- Permutation products execute the rightmost operation first.
def exampleWord : Word P :=
  [(1,togY),(2,andGate 3),(0,togX),(2,andGate 2),
   (1,togY),(2,andGate 1),(0,togX),(2,andGate 0)]

theorem meets : Detects 3 exampleWord := by
  intro f
  have action (s : Bits) :
      run f exampleWord s = (s.1 ^^ (f 2 && f 0 && f 1),s.2) :=
    correct (fun x y => f 2 && x && y) (f 0) (f 1) s
  constructor
  · intro h
    have E := action (false,false,false)
    rw [h] at E
    by_cases a : f 0 = false
    · exact ⟨0, by decide,a⟩
    by_cases b : f 1 = false
    · exact ⟨1,by decide,b⟩
    exact ⟨2,by decide,by simpa [a,b] using E.symm⟩
  · rintro ⟨j,hj,e⟩
    apply Equiv.ext
    intro s
    rw [action]
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [e]

theorem attain (k : ℕ) : Whole P k (time k) := by
  induction k with
  | zero => exact .leaf _ (by decide)
  | succ k ih =>
    have R := Whole.node exampleWord meets ih ih
    have t : 1 ≤ time k := by
      cases k with
      | zero => decide
      | succ k => rw [time];omega
    have eq : charge exampleWord (time k) (time k) = time (k+1) := by
      change 8 + 2*(time k-1) + 2*(time k-1) = _
      rw [time]; omega
    rwa [eq] at R


/- A rotation below just renames which register a recursive call targets.
   No physical swap is charged or performed. -/
inductive Tree : ℕ → Type
  | leaf (x : Bool) : Tree 0
  | node {h : ℕ} (f : Table) (l r : Tree h) : Tree (h+1)

def value : {h : ℕ} → Tree h → Bool
  | _, .leaf x => x
  | _, .node f l r => f (value l) (value r)

def rot (s : Bits) : Bits := (s.2.1,s.2.2,s.1)
def left (a : Bits → Bits) (s : Bits) := rot (rot (a (rot s)))
def right (a : Bits → Bits) (s : Bits) := rot (a (rot (rot s)))

def program : {h : ℕ} → Tree h → Bits → Bits
  | _, .leaf x => fun s => (s.1 ^^ x,s.2)
  | _, .node f l r => fun s =>
    s |> addQ (q f 0) |> left (program l) |> addQ (q f 1) |> right (program r) |>
        addQ (q f 2) |> left (program l) |> addQ (q f 3) |> right (program r)

theorem restore {h : ℕ} (t : Tree h) (s : Bits) :
    program t s = (s.1 ^^ value t,s.2) := by
  induction t generalizing s with
  | leaf x => rfl
  | node f l r hl hr =>
    have L : left (program l) = swapX (value l) := by
      funext a; unfold left; rw [hl]; rfl
    have R : right (program r) = swapY (value r) := by
      funext a; unfold right; rw [hr]; rfl
    rw [program,L,R]
    exact correct f (value l) (value r) s

#print axioms rectangle
#print axioms pair
#print axioms lower
#print axioms fork
#print axioms weighted
#print axioms whole
#print axioms formula
#print axioms correct
#print axioms meets
#print axioms attain
#print axioms restore
end Calls
