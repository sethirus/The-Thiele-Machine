import ReserveGap
import FixedWheel
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp

/- The two-ticket machine of 92i. Each open place names a button.
   The single shut place is none. All places are permitted starts. -/
open Finset OutsideRoom DeskForever ReserveGap
namespace ReserveDesk

abbrev Key (m : ℕ) := Fin (m+2)
abbrev State (m : ℕ) := Option (Key m)
variable {m : ℕ}

def key (m i : ℕ) : Key m := ⟨min i (m+1), by omega⟩
def slot (m i : ℕ) : State m := some (key m i)
def arrivals (a : Key m) : Finset (State m) :=
  if a.val = 0 then {slot m (m+1)}
  else if a.val = 1 then {slot m 0, slot m m, slot m (m+1)}
  else {slot m (a.val-2), slot m (a.val-1)}

def move (a : Key m) (s : State m) : State m :=
  if s = some a then none else if s ∈ arrivals a then some a else s

lemma away (hm : 2 ≤ m) (a : Key m) : some a ∉ arrivals a := by
  intro hx
  unfold arrivals at hx
  split_ifs at hx <;> simp only [slot,key,mem_insert,mem_singleton,Option.some.injEq, Fin.ext_iff] at hx <;> omega

lemma shut (a : Key m) : none ∉ arrivals a := by
  unfold arrivals
  split_ifs <;> simp [slot]

theorem reading (m : ℕ) :
    (∀ (a : Key m) (s : State m), s = none → move a s = none) ∧
    (∀ a : Key m, some a ≠ none ∧ move a (some a) = none) := by
  exact ⟨fun a s h => by simp [h,move,shut],fun a => by simp [move]⟩

lemma pile_open (hm : 2 ≤ m) (a : Key m) :
    univ.filter (fun x => move a x = some a) = arrivals a := by
  ext x
  by_cases eq : x = some a
  · simp [eq,move,away hm]
  · by_cases hx : x ∈ arrivals a <;> simp [move,eq,hx]

lemma pile_shut (a : Key m) :
    univ.filter (fun x => move a x = none) = {none, some a} := by
  ext x
  by_cases eq : x = some a
  · simp [eq,move]
  · by_cases hn : x = none
    · simp [hn,move,shut]
    · by_cases hx : x ∈ arrivals a <;> simp [move,eq,hn,hx]

lemma lists (hm : 2 ≤ m) (r : State m → ℕ) :
    (∀ a : Key m, ∑ x ∈ arrivals a, r x ≤ r (some a)*2) ↔
    (r (slot m (m+1)) ≤ r (slot m 0) * 2 ∧
     r (slot m 0) + r (slot m m) + r (slot m (m+1)) ≤ r (slot m 1) * 2 ∧
     ∀ i < m, r (slot m i) + r (slot m (i+1)) ≤ r (slot m (i+2))*2) := by
  have diff (i j : ℕ) (h : i < j) (hj : j ≤ m+1) : slot m i ≠ slot m j := by
    simp [slot,key,Fin.ext_iff]; omega
  have zero : ∑ x ∈ arrivals (key m 0), r x = r (slot m (m+1)) := by
    simp [arrivals,key]
  have one : ∑ x ∈ arrivals (key m 1), r x =
      r (slot m 0) + r (slot m m) + r (slot m (m+1)) := by
    have h : (key m 1).val = 1 := by simp [key]
    simp [arrivals,h,diff 0 m (by omega) (by omega),
      diff 0 (m+1) (by omega) le_rfl,diff m (m+1) (by omega) le_rfl,add_assoc]
  have later (i) (hi : i < m) : ∑ x ∈ arrivals (key m (i+2)), r x =
      r (slot m i) + r (slot m (i+1)) := by
    have h : (key m (i+2)).val = i+2 := min_eq_left (by omega)
    simp [arrivals,h,diff i (i+1) (by omega) (by omega)]
  constructor
  · intro all
    refine ⟨zero.ge.trans (all _),one.ge.trans (all _),
      fun i hi => (later i hi).ge.trans (all _)⟩
  · rintro ⟨a,b,c⟩ ⟨i,hi⟩
    have lift : (⟨i,hi⟩ : Key m) = key m i := Fin.ext (min_eq_left (by omega)).symm
    rw [lift]
    match i with
    | 0 => rw [zero]; exact a
    | 1 => rw [one]; exact b
    | i+2 => rw [later i (by omega)]; exact c i (by omega)

abbrev Allow (m : ℕ) := fun _ : Key m => (2 : ℕ)
abbrev Safe (m : ℕ) := Reserve univ (@move m) (Allow m)
def Forever (m W : ℕ) := ∃ F, ∀ T, Works univ (@move m) (Allow m) W T F

lemma machine (m W : ℕ) :
    Forever m W ↔ ∃ r, Safe m r ∧ ∀ x, r x ≤ W := by
  have pos : ∀ a, 0 < Allow m a := fun _ => by simp [Allow]
  have starts : (univ : Finset (State m)).Nonempty := ⟨none,mem_univ _⟩
  constructor
  · rintro ⟨F,h⟩
    have bd (t) := (exact_room univ (@move m) _ pos starts W t).mp ⟨F,h t⟩
    obtain ⟨t,eq⟩ := stable univ (@move m) _ bd
    refine ⟨need univ (@move m) (Allow m) t,⟨?_,?_⟩,bd t⟩
    · intro x _
      simpa [need] using grow univ (@move m) (Allow m) x (Nat.zero_le t)
    · intro a y
      apply (divide (pos a)).mp
      have h' := (eq y).le
      rw [need] at h'
      exact Finset.sup_le_iff.mp (max_le_iff.mp h').2 a (mem_univ a)
  · rintro ⟨u,hu,bd⟩
    apply (FixedWheel.test univ (@move m) _ pos starts W).mpr
    have bound (t x) : need univ (@move m) (Allow m) t x ≤ u x := by
      induction t generalizing x with
      | zero => simpa [need] using hu.1 x (mem_univ _)
      | succ t ih =>
        rw [need]
        exact max_le (ih _) (Finset.sup_le_iff.mpr fun a _ =>
          (divide (pos a)).mpr ((sum_le_sum fun i _ => ih i).trans (hu.2 a x)))
    exact fun x => (bound _ x).trans (bd x)

lemma safe (hm : 2 ≤ m) (r : State m → ℕ) (one : ∀ x, 1 ≤ r x)
    (last : ∀ a, r (some a) ≤ r none)
    (pay : ∀ a : Key m, ∑ x ∈ arrivals a, r x ≤ r (some a)*2) : Safe m r := by
  refine ⟨fun x _ => one x,fun a y => ?_⟩
  change (∑ x ∈ univ.filter (fun x => move a x = y), r x) ≤ r y * 2
  cases y with
  | none =>
    rw [pile_shut]
    simp only [sum_insert (by simp : (none : State m) ∉ ({some a} : Finset _)),sum_singleton]
    have := last a
    omega
  | some b =>
    by_cases e : b = a
    · subst b; rw [pile_open hm]; exact pay a
    have sub : univ.filter (fun x => move a x = some b) ⊆ {some b} := by
      intro x hx
      have he := (mem_filter.mp hx).2
      unfold move at he
      rw [mem_singleton]
      split_ifs at he <;> grind
    refine (sum_le_sum_of_subset sub).trans ?_
    rw [sum_singleton]; omega

theorem lower (hm : 2 ≤ m) {W : ℕ} (h : Forever m W) :
    low m + 2^m ≤ (W : ℤ) := by
  obtain ⟨r,ok,bd⟩ := (machine m W).mp h
  have pay (a : Key m) : ∑ x ∈ arrivals a, r x ≤ r (some a)*2 := by
    rw [← pile_open hm]; exact ok.2 _ _
  obtain ⟨x,y,z⟩ := (lists hm r).mp pay
  apply minimum (u := fun i => (r (slot m i) : ℤ))
  refine ⟨fun i _ => ?_,?_,?_,fun i hi => ?_⟩
  · have := ok.1 (slot m i) (mem_univ _)
    have := bd (slot m i)
    dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · specialize z i hi
    dsimp; omega

def budget (m : ℕ) := (low m + 2^m).toNat
def countAt (m : ℕ) : State m → ℕ
  | none => budget m
  | some i => (row m i.val).toNat

lemma shifted (i : ℕ) (hi : i ≤ m+1) :
    (countAt m (slot m i) : ℤ) = row m i := by
  have := (attain m).1 i hi
  simp [slot,key,countAt,min_eq_left hi, Int.toNat_of_nonneg (by omega : 0 ≤ row m i)]

lemma range_row (m i : ℕ) (hi : i ≤ m+1) : low m ≤ row m i := by
  induction i using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one =>
    have p : (0:ℤ) < 2^m := by positivity
    have e : ReserveGap.row m 1 = low m + 2^m := by simp [ReserveGap.row]
    omega
  | more i ih jh =>
    have := walk m i (by omega)
    specialize ih (by omega)
    specialize jh (by omega)
    omega

lemma bound (m : ℕ) (s : State m) :
    (low m).toNat ≤ countAt m s ∧ countAt m s ≤ budget m := by
  have p : (0:ℤ) < 2^m := by positivity
  cases s with
  | none => simp [countAt,budget]
  | some i =>
    have r := range_row m i.val (by omega)
    have h := (attain m).1 i.val (by omega)
    simp only [countAt,budget]; omega

theorem construct (hm : 2 ≤ m) : Safe m (countAt m) := by
  have p := (small m).2
  apply safe hm _ (fun s => by have := (bound m s).1; omega)
    (fun a => (bound m (some a)).2)
  apply (lists hm _).mpr
  obtain ⟨_,a,b,z⟩ := attain m
  have h0 := shifted (m:=m) 0 (by omega)
  have h1 := shifted (m:=m) 1 (by omega)
  have hm' := shifted (m:=m) m (by omega)
  have he := shifted (m:=m) (m+1) le_rfl
  refine ⟨by omega,by omega,fun i hi => ?_⟩
  have e := shifted (m:=m) i (by omega)
  have e' := shifted (m:=m) (i+1) (by omega)
  have e'' := shifted (m:=m) (i+2) (by omega)
  specialize z i hi
  omega

theorem fractions (hm : 2 ≤ m) :
    ∃ v, RealReserve univ (@move m) (Allow m) v ∧ ∀ x, v x ≤ 3 := by
  let a := (low m).toNat
  have hi := small m
  have ap : 0 < a := by unfold a; omega
  have pos : (0:ℝ) < a := by exact_mod_cast ap
  have q := asReal univ (@move m) (Allow m) (construct hm)
  refine ⟨fun x => (countAt m x : ℝ) / a,⟨fun x => by positivity,?_,?_⟩,?_⟩
  · intro x _
    rw [le_div_iff₀ pos,one_mul]
    exact_mod_cast (bound m x).1
  · intro i y
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_right_comm _ (↑a : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_right (q.2.2 i y) (inv_nonneg.mpr pos.le)
  · intro x
    rw [div_le_iff₀ pos]
    have h : countAt m x ≤ 3 * a := by
      have l := (bound m x).2
      unfold budget at l
      unfold a
      omega
    exact_mod_cast h

theorem gap (hm : 2 ≤ m) :
    (∃ v, RealReserve univ (@move m) (Allow m) v ∧ ∀ x, v x ≤ 3) ∧
    (∀ W, Forever m W ↔ budget m ≤ W) ∧
    3 * (budget m : ℤ) = 5 * 2^m + (-1)^m := by
  have p : (0:ℤ) < 2^m := by positivity
  have l := (small m).2
  refine ⟨fractions hm,fun W => ⟨fun h => ?_,fun w => ?_⟩,?_⟩
  · have := lower hm h
    unfold budget; omega
  · exact (machine m W).mpr ⟨countAt m,construct hm,fun x => (bound m x).2.trans w⟩
  · rw [budget,Int.toNat_of_nonneg (by omega)]
    linarith [formula m]

#print axioms reading
#print axioms machine
#print axioms lower
#print axioms construct
#print axioms fractions
#print axioms gap
end ReserveDesk
