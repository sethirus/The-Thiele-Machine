import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/- A reduction from persistent reversible pebbling to visiting.
   The test vertex has unrestricted fan-in. -/
namespace VisitReduction
open Finset
variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {G : A → Finset A} {s : ℕ} {x : Finset A}

inductive Play (G : A → Finset A) (s : ℕ) : Finset A → Prop where
  | start : Play G s ∅
  | put {x a} : Play G s x → a ∉ x → G a ⊆ x → x.card < s → Play G s (insert a x)
  | lift {x a} : Play G s (insert a x) → a ∉ x → G a ⊆ x → Play G s x

theorem bound (h : Play G s x) : x.card ≤ s := by
  induction h with
  | start => simp
  | put _ e _ l _ => rw [card_insert_of_notMem e]; exact l
  | lift _ e _ ih => rw [card_insert_of_notMem e] at ih; omega

def visit (G : A → Finset A) (s : ℕ) (r : A) := ∃ x, Play G s x ∧ r ∈ x

theorem ready {r : A} (h : visit G s r) :
    ∃ x, Play G s x ∧ r ∉ x ∧ G r ⊆ x ∧ x.card < s := by
  obtain ⟨x,h,a⟩ := h
  induction h with
  | start => simp at a
  | @put x u p e c l ih =>
    rcases mem_insert.mp a with rfl | old
    · exact ⟨x,p,e,c,l⟩
    · exact ih old
  | lift _ _ _ ih => exact ih (mem_insert_of_mem a)

def pad (B : Type) [Fintype B] := (univ : Finset B).map (Function.Embedding.some)
def test (B : Type) [Fintype B] (G : A → Finset A) (r : A) :
    A ⊕ Option B → Finset (A ⊕ Option B)
  | .inl a => (G a).disjSum ∅
  | .inr (.some _) => ∅
  | .inr none => ({r} : Finset A).disjSum (pad B)

theorem left (a : A) (z : Finset (A ⊕ B)) :
    (insert (.inl a) z).toLeft = insert a z.toLeft := by ext; simp

theorem right (b : B) (z : Finset (A ⊕ B)) :
    (insert (.inr b) z).toLeft = z.toLeft := by ext; simp

variable [Fintype B]

theorem project {r : A} {z : Finset (A ⊕ Option B)} (p : Play (test B G r) s z) :
    Play G s z.toLeft := by
  induction p with
  | start =>
    rw [show (∅ : Finset (A ⊕ Option B)).toLeft = ∅ by ext; simp]
    exact .start
  | @put x a h e c l ih =>
    cases a with
    | inr b => rw [right]; exact ih
    | inl a =>
      rw [left]
      refine .put ih (by simpa using e) (fun u hu => ?_) (lt_of_le_of_lt card_toLeft_le l)
      simpa using c (a := Sum.inl u) (by simp [test,hu])
  | @lift x a h e c ih =>
    cases a with
    | inr b => rw [right] at ih; exact ih
    | inl a =>
      rw [left] at ih
      refine .lift ih (by simpa using e) (fun u hu => ?_)
      simpa using c (a := Sum.inl u) (by simp [test,hu])

theorem keep (B : Type) [Fintype B] [DecidableEq B] (r : A) (h : Play G s x) :
    Play (test B G r) s (x.disjSum ∅) := by
  have e (x : Finset A) (a : A) : (insert a x).disjSum (∅ : Finset (Option B)) =
      insert (.inl a) (x.disjSum ∅) := by ext y; cases y <;> simp
  have c (x : Finset A) (a : A) (l : G a ⊆ x) :
      test B G r (.inl a) ⊆ x.disjSum ∅ := by
    rintro (u|u) hu <;> simp [test] at *
    exact l hu
  induction h with
  | start => simpa using (Play.start : Play (test B G r) s ∅)
  | put _ m l u ih =>
    rw [e]
    exact .put ih (by simpa) (c _ _ l) (by simpa)
  | lift _ m l ih =>
    rw [e] at ih
    exact .lift ih (by simpa) (c _ _ l)

theorem fill (B : Type) [Fintype B] [DecidableEq B] (r : A)
    (h : Play G (Fintype.card B + 2) {r}) (u : Finset (Option B)) (hu : u ⊆ pad B) :
    Play (test B G r) (Fintype.card B + 2) (({r} : Finset A).disjSum u) := by
  induction u using Finset.induction_on with
  | empty => exact keep B r h
  | @insert a u m ih =>
    have i := ih ((subset_insert _ _).trans hu)
    have v := hu (mem_insert_self a u)
    cases a with
    | none => simp [pad] at v
    | some b =>
      rw [show ({r} : Finset A).disjSum (insert (some b) u) =
        insert (.inr (some b)) (({r} : Finset A).disjSum u) by ext y; cases y <;> simp]
      apply Play.put i (by simpa) (by simp [test])
      have w := card_le_card ((subset_insert _ _).trans hu)
      simp [pad] at w
      simp
      omega

theorem reduction (B : Type) [Fintype B] [DecidableEq B] (G : A → Finset A) (r : A) :
    Play G (Fintype.card B + 2) {r} ↔
    visit (test B G r) (Fintype.card B + 2) (.inr none) := by
  constructor
  · intro h
    have p := fill B r h (pad B) (Subset.refl _)
    exact ⟨_, .put (a := .inr none) p (by simp [pad]) (Subset.refl _)
      (by simp [pad]; omega), mem_insert_self _ _⟩
  · intro h
    obtain ⟨z,p,_,c,l⟩ := ready h
    have e : test B G r (.inr none) = z := by
      apply eq_of_subset_of_card_le c
      simp [test,pad]
      omega
    have a := project p
    rw [← e,test,toLeft_disjSum] at a
    exact a
end VisitReduction
#print axioms VisitReduction.bound
#print axioms VisitReduction.ready
#print axioms VisitReduction.left
#print axioms VisitReduction.right
#print axioms VisitReduction.project
#print axioms VisitReduction.keep
#print axioms VisitReduction.fill
#print axioms VisitReduction.reduction

namespace VisitReduction
open Finset
variable {A : Type} [DecidableEq A] {G : A → Finset A} {s : ℕ} {x : Finset A}

-- Reverse any reachable prefix while holding r. Skip toggles of r itself.
theorem undo (r : A) (h : Play G s x) :
    Play G (s+1) (insert r x) → Play G (s+1) {r} := by
  induction h with
  | start => simp
  | @put x a p e c l ih =>
    intro h
    by_cases eq : a = r
    · subst a
      exact ih (by simpa using h)
    rw [insert_comm] at h
    exact ih (.lift h (by simp [eq, e]) (c.trans (subset_insert _ _)))
  | @lift x a p e c ih =>
    intro h
    apply ih
    by_cases eq : a = r
    · subst a
      simpa using h
    rw [insert_comm]
    have le := bound p
    rw [card_insert_of_notMem e] at le
    exact .put h (by simp [eq, e]) (c.trans (subset_insert _ _))
      (by have := card_insert_le r x; omega)

theorem extra {r : A} (h : visit G s r) : Play G (s+1) {r} := by
  obtain ⟨x,p,a⟩ := h
  apply undo r p
  rw [insert_eq_of_mem a]
  clear a
  induction p with
  | start => exact .start
  | put _ e c l ih => exact .put ih e c (by omega)
  | lift _ e c ih => exact .lift ih e c

-- A promise with a gap of two in the persistent price suffices.
theorem gap {r : A} (h : Play G s {r} ∨ ¬Play G (s+1) {r}) :
    visit G s r ↔ Play G s {r} := by
  exact ⟨fun v => h.resolve_right (not_not.mpr (extra v)), fun p => ⟨_,p,by simp⟩⟩

-- Use the published product price as an explicit premise.
theorem productPrice {B : Type} [DecidableEq B] {H : B → Finset B}
    {r : A} {t : B} {p : ℕ}
    (price : ∀ k, Play G k {r} ↔ p ≤ k)
    (square : ∀ k, Play H k {t} ↔ 2*p+1 ≤ k) :
    visit H (2*s+1) t ↔ Play G s {r} := by
  rw [price]
  constructor
  · intro v
    have := (square _).mp (extra v)
    omega
  · exact fun h => ⟨_, (square _).mpr (by omega), by simp⟩

end VisitReduction

#print axioms VisitReduction.undo
#print axioms VisitReduction.extra
#print axioms VisitReduction.gap
#print axioms VisitReduction.productPrice
