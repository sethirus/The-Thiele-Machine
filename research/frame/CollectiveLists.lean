import Majority
import CollectiveGain

/- Number a string by its pole and by its position in that pole's
   distance-ordered list. Both lists use the same tie order. -/
noncomputable section
open Finset CollectiveRank CollectiveGain CollectiveWash
namespace CollectiveLists
variable {n k : ℕ}

abbrev group (n h : ℕ) := ↥(powersetCard h (univ : Finset (Fin n)))

def tie (n h : ℕ) : group n h ≃ Fin (n.choose h) :=
  Fintype.equivFinOfCardEq (by simp [group])

def position (s : Finset (Fin n)) :=
  before n s.card + ((tie n s.card) ⟨s,by simp⟩).val

theorem place (s : Finset (Fin n)) : located n s.card (position s) := by
  have b := ((tie n s.card) ⟨s,by simp⟩).isLt
  unfold located position before
  rw [sum_range_succ]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left b _⟩

theorem order {i j : ℕ} (le : i ≤ j) : before n i ≤ before n j :=
  sum_le_sum_of_subset (range_mono le)

theorem unique : Function.Injective (position (n := n)) := by
  intro s t e
  obtain ⟨a,b⟩ := place s
  obtain ⟨c,d⟩ := place t
  have eq : s.card = t.card := by
    rcases lt_trichotomy s.card t.card with lt|eq|gt
    · have := order (n := n) (show s.card+1 ≤ t.card by omega)
      omega
    · exact eq
    · have := order (n := n) (show t.card+1 ≤ s.card by omega)
      omega
  have shared (u : Finset (Fin n)) (m : ℕ) (h : u.card = m) :
      position u = before n m + ((tie n m) ⟨u,by simp [h]⟩).val := by subst m; rfl
  rw [shared s _ eq, shared t _ rfl] at e
  exact congrArg Subtype.val ((tie n t.card).injective (Fin.ext (Nat.add_left_cancel e)))

theorem half (odd : Odd n) (s : Majority.Note n) : position s.val < 2^(n-1) := by
  obtain ⟨m,rfl⟩ := odd
  have h := s.property
  have le : s.val.card+1 ≤ m+1 := by omega
  apply lt_of_lt_of_le (place s.val).2
  apply (order le).trans
  rw [before, Nat.sum_range_choose_halfway, Nat.add_sub_cancel, pow_mul]
  norm_num

def index (odd : Odd n) : Majority.Note n ≃ Fin (2^(n-1)) :=
  Equiv.ofBijective (fun s => ⟨position s.val, half odd s⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr (by
      constructor
      · exact fun x y h => Subtype.ext (unique (congrArg Fin.val h))
      obtain ⟨m,rfl⟩ := odd
      rw [Majority.notes, Fintype.card_fin, Nat.add_sub_cancel]))

def minus (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun x := univ.filter fun i => x i = false
  invFun s i := decide (i ∉ s)
  left_inv x := by funext i; simp
  right_inv s := by ext; simp

def lists (odd : Odd n) : Word n ≃ Bool × Fin (2^(n-1)) :=
  (minus n).trans ((Majority.pairing odd).trans (Equiv.prodCongr (Equiv.refl _) (index odd)))

theorem paired (odd : Odd n) (x : Word n) :
    lists odd (fun i => !(x i)) = (!(lists odd x).1, (lists odd x).2) := by
  have e : minus n (fun i => !(x i)) = (minus n x)ᶜ := by ext; simp [minus]
  simp only [lists, Equiv.trans_apply, e]
  rw [show Majority.pairing odd (minus n x)ᶜ = _ from Majority.paired odd (minus n x)]
  rfl

end CollectiveLists
#print axioms CollectiveLists.place
#print axioms CollectiveLists.order
#print axioms CollectiveLists.unique
#print axioms CollectiveLists.half
#print axioms CollectiveLists.paired

namespace CollectiveLists
variable {n : ℕ}

theorem margin (hn : 0 < n) (x : Word n) :
    √n * excess x = n - 2 * ((minus n x).card : ℝ) := by
  have eq (i : Fin n) : vote (x i) = 1 - (if x i = false then (2:ℝ) else 0) := by
    cases x i <;> norm_num [vote]
  have p : 0 < √(n:ℝ) := by positivity
  rw [excess, mul_div_cancel₀ _ p.ne', sum_congr rfl (fun i _ => eq i), sum_sub_distrib,
    ← sum_filter]
  simp [minus, mul_comm]

theorem size (odd : Odd n) (x : Word n) :
    ∃ h ≤ n, √n * |excess x| = (n:ℝ)-2*h ∧ located n h (lists odd x).2.val := by
  have hn : 0 < n := by obtain ⟨_,rfl⟩ := odd; omega
  have e := margin hn x
  rw [← abs_of_nonneg (Real.sqrt_nonneg (n:ℝ)), ← abs_mul, e]
  change ∃ h ≤ n, _ ∧ located n h (position (Majority.vote odd (minus n x)).2.val)
  unfold Majority.vote
  have l := card_le_univ (minus n x)
  rw [Fintype.card_fin] at l
  split
  next h =>
    refine ⟨_,l, abs_of_nonneg ?_, place (minus n x)⟩
    exact sub_nonneg.mpr (by exact_mod_cast h.le)
  next h =>
    refine ⟨_,card_le_univ _ |>.trans (le_of_eq (Fintype.card_fin _)), ?_, place (minus n x)ᶜ⟩
    rw [card_compl, Fintype.card_fin, Nat.cast_sub l, abs_of_nonpos (sub_nonpos.mpr ?_)]
    · ring
    · exact_mod_cast le_of_not_gt h

theorem leading (odd : Odd n) (x : Word n) (h : (lists odd x).1 = false) :
    0 ≤ excess x := by
  have hn : 0 < n := by obtain ⟨_,rfl⟩ := odd; omega
  have v : 2*(minus n x).card < n := by
    change (Majority.vote odd (minus n x)).1 = false at h
    unfold Majority.vote at h
    split at h <;> simp_all
  have p : 0 < √(n:ℝ) := by positivity
  apply nonneg_of_mul_nonneg_right _ p
  rw [margin hn x]
  exact sub_nonneg.mpr (by exact_mod_cast v.le)

def compress (odd : Odd n) (k : ℕ) (x : Word n) : Word n :=
  let r := (lists odd x).2
  (lists odd).symm (false,⟨r.val / 2^(k-3),(Nat.div_le_self _ _).trans_lt r.isLt⟩)

theorem prepares (odd : Odd n) (k : ℕ) (x : Word n) :
    0 ≤ excess (compress odd k x) ∧
    ranked n k |excess x| (excess (compress odd k x)) := by
  have pos := leading odd (compress odd k x) (by simp [compress])
  obtain ⟨i,hi,m,a⟩ := size odd x
  obtain ⟨j,hj,w,b⟩ := size odd (compress odd k x)
  rw [abs_of_nonneg pos] at w
  exact ⟨pos,i,j,_,hi,hj,m,w,a,by simpa only [compress, Equiv.apply_symm_apply] using b⟩
end CollectiveLists
#print axioms CollectiveLists.margin
#print axioms CollectiveLists.size
#print axioms CollectiveLists.leading
#print axioms CollectiveLists.prepares
