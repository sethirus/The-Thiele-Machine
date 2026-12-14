import MaskCap

/- At even width ignore one preassigned position. On a tie that
   makes a deterministic choice without any knowledge of the noise. -/
noncomputable section
open Majority Finset
namespace DropLast
variable {n l : ℕ}

def kept (i : Option (Fin n)) (m : Word n) := i.elim m (fun j => m.erase j)
def applies (l : ℕ) (i : Option (Fin n)) := Odd l ∧ n = l+i.toList.length
def wins (l : ℕ) (i : Option (Fin n)) (m : Word n) := l < 2*(kept i m).card
instance (l : ℕ) (i : Option (Fin n)) (m : Word n) : Decidable (wins l i m) := by
  unfold wins
  infer_instance

theorem chooseSlot (n : ℕ) (pos : 0 < n) :
    ∃ l, ∃ i : Option (Fin n), applies l i := by
  by_cases h : Odd n
  · exact ⟨n,none,h,rfl⟩
  · refine ⟨n-1,some ⟨0,pos⟩,?_,?_⟩
    · rw [Nat.odd_iff] at h ⊢
      omega
    · change n=n-1+1
      omega

theorem sides {i : Option (Fin n)} (h : applies l i) (m : Word n) :
    (wins l i m → n ≤ 2*m.card) ∧ (¬wins l i m → 2*m.card ≤ n) := by
  obtain ⟨⟨a,rfl⟩,e⟩ := h
  cases i with
  | none =>
    simp only [wins,kept,Option.elim_none]
    change n = 2*a+1+0 at e
    omega
  | some j =>
    change n = 2*a+1+1 at e
    unfold wins
    change (2*a+1 < 2*(m.erase j).card → _) ∧ (¬2*a+1 < 2*(m.erase j).card → _)
    by_cases b : j ∈ m
    · rw [card_erase_of_mem b]; omega
    · rw [erase_eq_of_notMem b]; omega

def part (p : ℝ) (l k : ℕ) :=
  if l < 2*k then p^k*(1-p)^(l-k) else 0

theorem sum_part (p : ℝ) (u : Word n) (e : u.card=l) :
    (∑ m ∈ u.powerset, part p l m.card) = Majority.failure p l := by
  have a : Majority.failure p l =
      ∑ m ∈ (univ : Word l).powerset, part p l m.card := by
    rw [Majority.failure,sum_filter]
    rfl
  rw [a,sum_powerset_apply_card,sum_powerset_apply_card,e,card_univ,Fintype.card_fin]

theorem value {i : Option (Fin n)} (h : applies l i) (p : ℝ) :
    (∑ m : Word n, if wins l i m then weight p m else 0) = Majority.failure p l := by
  rw [← Mask.all]
  cases i with
  | none =>
    have e : n=l := h.2
    subst n
    exact sum_part p univ (by simp)
  | some j =>
    let u := (univ : Word n).erase j
    have a : j ∉ u := notMem_erase _ _
    have total : n=l+1 := h.2
    have b : u.card=l := by simp [u,total]
    rw [← sum_part p u b, show (univ : Word n) = insert j u from (insert_erase (mem_univ _)).symm,
      sum_powerset_insert a,← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have sub := mem_powerset.mp hm
    have small := card_le_card sub
    rw [b] at small
    have outside := notMem_mono sub a
    change (if l < 2*(m.erase j).card then weight p m else 0) +
        (if l < 2*((insert j m).erase j).card then weight p (insert j m) else 0) = _
    rw [erase_insert outside,erase_eq_of_notMem outside,part,weight,weight,card_insert_of_notMem outside]
    rw [show n-(m.card+1)=l-m.card by omega,show n-m.card=l-m.card+1 by omega,pow_succ,pow_succ]
    split <;> ring

#print axioms chooseSlot
#print axioms sides
#print axioms sum_part
#print axioms value
end DropLast
