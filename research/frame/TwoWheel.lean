import ReserveDesk
import TwoSettings

/- Two forward arrows on a cycle of p+4 open places. Redirect the arrow
   from the last place to zero to its predecessor. The shut place and
   every open place can be the start, with the same blank wheel. -/
open Finset OutsideRoom DeskForever TwoSettings
namespace TwoWheel

abbrev Button (p : ℕ) := ReserveDesk.Key (p+2)
abbrev State (p : ℕ) := ReserveDesk.State (p+2)
abbrev place (p i : ℕ) := ReserveDesk.slot (p+2) i
abbrev key (p i : ℕ) := ReserveDesk.key (p+2) i
abbrev tickets (p : ℕ) := fun _ : Button p => (2 : ℕ)

variable {p : ℕ}

def arrivals (a : Button p) : Finset (State p) :=
  if a.val = 0 then {place p (p+2)}
  else if a.val = 1 then {place p 0, place p (p+3)}
  else if a.val = p+2 then {place p p, place p (p+1), place p (p+3)}
  else {place p (a.val-2), place p (a.val-1)}

def move (a : Button p) (x : State p) :=
  if x = some a then none else if x ∈ arrivals a then some a else x

lemma away (a : Button p) : some a ∉ arrivals a := by
  intro hx
  unfold arrivals at hx
  split_ifs at hx <;>
    simp only [place, ReserveDesk.slot, ReserveDesk.key, mem_insert, mem_singleton,
      Option.some.injEq, Fin.ext_iff] at hx <;> omega

lemma shut (a : Button p) : none ∉ arrivals a := by
  unfold arrivals
  split_ifs <;> simp [place, ReserveDesk.slot]

theorem reading (a : Button p) : move a none = none ∧ move a (some a) = none := by
  simp [move, shut]

lemma incoming (a : Button p) :
    univ.filter (fun x => move a x = some a) = arrivals a := by
  ext x
  by_cases eq : x = some a
  · simp [eq,move,away]
  · by_cases hx : x ∈ arrivals a <;> simp [move,eq,hx]

/- Compute the open pile tests once for both the real and the integer reserve. -/
lemma lists {R : Type} [Semiring R] [PartialOrder R] (r : State p → R) :
    (∀ a : Button p, ∑ x ∈ arrivals a, r x ≤ r (some a)*2) ↔
    (r (place p (p+2)) ≤ r (place p 0)*2 ∧
     r (place p 0) + r (place p (p+3)) ≤ r (place p 1)*2 ∧
     r (place p p) + r (place p (p+1)) + r (place p (p+3)) ≤ r (place p (p+2))*2 ∧
     r (place p (p+1)) + r (place p (p+2)) ≤ r (place p (p+3))*2 ∧
     ∀ i < p, r (place p i) + r (place p (i+1)) ≤ r (place p (i+2))*2) := by
  have diff (i j : ℕ) (h : i < j) (hj : j ≤ p+3) : place p i ≠ place p j := by
    simp [place, ReserveDesk.slot, ReserveDesk.key, Fin.ext_iff]; omega
  have val (i : ℕ) (h : i ≤ p+3) : (key p i).val = i := min_eq_left h
  have zero : ∑ x ∈ arrivals (key p 0), r x = r (place p (p+2)) := by
    simp [arrivals, val 0 (by omega)]
  have one : ∑ x ∈ arrivals (key p 1), r x = r (place p 0) + r (place p (p+3)) := by
    simp [arrivals, val 1 (by omega), diff 0 (p+3) (by omega) le_rfl]
  have peak : ∑ x ∈ arrivals (key p (p+2)), r x =
      r (place p p) + r (place p (p+1)) + r (place p (p+3)) := by
    simp [arrivals, val (p+2) (by omega), diff p (p+1) (by omega) (by omega),
      diff p (p+3) (by omega) le_rfl, diff (p+1) (p+3) (by omega) le_rfl, add_assoc]
  have last : ∑ x ∈ arrivals (key p (p+3)), r x =
      r (place p (p+1)) + r (place p (p+2)) := by
    simp [arrivals, val (p+3) le_rfl, diff (p+1) (p+2) (by omega) (by omega)]
  have mid (i : ℕ) (hi : i < p) : ∑ x ∈ arrivals (key p (i+2)), r x =
      r (place p i) + r (place p (i+1)) := by
    simp [arrivals, val (i+2) (by omega), hi.ne, diff i (i+1) (by omega) (by omega)]
  constructor
  · intro all
    exact ⟨zero.ge.trans (all _), one.ge.trans (all _), peak.ge.trans (all _),
      last.ge.trans (all _), fun i hi => (mid i hi).ge.trans (all _)⟩
  · rintro ⟨a,b,c,d,e⟩ ⟨i,hi⟩
    have lift : (⟨i,hi⟩ : Button p) = key p i := Fin.ext (val i (by omega)).symm
    rw [lift]
    by_cases l : i = p+3
    · rw [l,last]; exact d
    by_cases h : i = p+2
    · rw [h,peak]; exact c
    match i with
    | 0 => rw [zero]; exact a
    | 1 => rw [one]; exact b
    | i+2 => rw [mid i (by omega)]; exact e i (by omega)

def Forever (p W : ℕ) := ∃ F, ∀ T, Works univ (@move p) (tickets p) W T F

abbrev Safe (p : ℕ) := Reserve univ (@move p) (tickets p)
def width (p : ℕ) := (2 * base p).toNat
def count (p : ℕ) : State p → ℕ
  | none => width p
  | some i => (counts p i.val).toNat

lemma base_pos (p : ℕ) : 0 < base p := by
  unfold base
  have := (ReserveGap.small (p+1)).2
  positivity

lemma count_bounds (p : ℕ) (x : State p) :
    base p ≤ (count p x : ℤ) ∧ count p x ≤ width p := by
  have := base_pos p
  cases x with
  | none => simp only [count, width]; omega
  | some i =>
    have lo := (attainTwo p).2 i.val (by omega)
    have hi := (attainTwo p).1.1 i.val (by omega)
    simp only [count, width]; omega

lemma actual (i : ℕ) (hi : i ≤ p+3) :
    (count p (place p i) : ℤ) = counts p i := by
  have h := (attainTwo p).1.1 i hi
  simp only [place, ReserveDesk.slot, ReserveDesk.key, count]
  rw [min_eq_left hi, Int.toNat_of_nonneg (by omega)]

theorem construct (p : ℕ) : Safe p (count p) := by
  have pay : ∀ a : Button p, ∑ x ∈ arrivals a, count p x ≤ count p (some a)*2 := by
    apply (lists _).mpr
    obtain ⟨_,h0,h1,h2,h3,g⟩ := (attainTwo p).1
    have i0 := actual (p:=p) 0 (by omega)
    have i1 := actual (p:=p) 1 (by omega)
    have j0 := actual (p:=p) p (by omega)
    have j1 := actual (p:=p) (p+1) (by omega)
    have j2 := actual (p:=p) (p+2) (by omega)
    have j3 := actual (p:=p) (p+3) le_rfl
    refine ⟨by omega, by omega, by omega, by omega, fun i hi => ?_⟩
    have t := actual (p:=p) i (by omega)
    have u := actual (p:=p) (i+1) (by omega)
    have v := actual (p:=p) (i+2) (by omega)
    specialize g i hi
    omega
  refine ⟨fun x _ => ?_, fun a y => ?_⟩
  · have := base_pos p
    have := (count_bounds p x).1
    omega
  change (∑ x ∈ univ.filter (fun x => move a x = y), count p x) ≤ count p y * 2
  cases y with
  | none =>
    have eq : univ.filter (fun x => move a x = none) = {none, some a} := by
      ext x
      by_cases hit : x = some a
      · simp [hit,move]
      by_cases stop : x = none
      · simp [stop,reading]
      by_cases hx : x ∈ arrivals a <;> simp [move,hit,stop,hx]
    rw [eq, sum_insert (by simp : (none : State p) ∉ ({some a} : Finset _)), sum_singleton]
    have e : count p (some a) ≤ count p none := (count_bounds p _).2
    omega
  | some b =>
    by_cases hit : b = a
    · subst b; rw [incoming]; exact pay a
    have sub : univ.filter (fun x => move a x = some b) ⊆ {some b} := by
      intro x hx
      have he := (mem_filter.mp hx).2
      unfold move at he
      rw [mem_singleton]
      split_ifs at he <;> grind
    refine (sum_le_sum_of_subset sub).trans ?_
    rw [sum_singleton]; omega

theorem whole (p W : ℕ) : Forever p W ↔ width p ≤ W := by
  have pos : ∀ a, 0 < tickets p a := fun _ => by simp [tickets]
  have starts : (univ : Finset (State p)).Nonempty := ⟨none, mem_univ _⟩
  constructor
  · rintro ⟨F,h⟩
    have bd t := (exact_room univ (@move p) _ pos starts W t).mp ⟨F,h t⟩
    obtain ⟨t,eq⟩ := stable univ (@move p) _ bd
    let r := need univ (@move p) (tickets p) t
    have pay (a : Button p) : ∑ x ∈ arrivals a, r x ≤ r (some a)*2 := by
      rw [← incoming]
      apply (divide (pos a)).mp
      have h' := (eq (some a)).le
      rw [need] at h'
      exact Finset.sup_le_iff.mp (max_le_iff.mp h').2 a (mem_univ a)
    obtain ⟨a,b,c,d,e⟩ := (lists r).mp pay
    suffices 2 * base p ≤ (W : ℤ) by unfold width; omega
    apply minimumTwo (u := fun i => (r (place p i) : ℤ))
    refine ⟨fun i _ => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · have lo : 1 ≤ r (place p i) := by
        simpa [need] using grow univ (@move p) (tickets p) (place p i) (Nat.zero_le t)
      have up : r (place p i) ≤ W := bd t _
      dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · specialize e i hi; dsimp; omega
  · intro fits
    apply (FixedWheel.test univ (@move p) _ pos starts W).mpr
    have bound (t x) : need univ (@move p) (tickets p) t x ≤ count p x := by
      induction t generalizing x with
      | zero => simpa [need] using (construct p).1 x (mem_univ _)
      | succ t ih =>
        rw [need]
        exact max_le (ih _) (Finset.sup_le_iff.mpr fun a _ =>
          (divide (pos a)).mpr ((sum_le_sum fun i _ => ih i).trans ((construct p).2 a x)))
    exact fun x => (bound _ x).trans ((count_bounds p x).2.trans fits)

/- The actual graph has the two ordinary forward arrows until the last
   two places. The penultimate wraps to zero and the last points back. -/
theorem graph (x a : Button p) :
    some x ∈ arrivals a ↔
      (x.val ≤ p+1 ∧ (a.val = x.val+1 ∨ a.val = x.val+2)) ∨
      (x.val = p+2 ∧ (a.val = p+3 ∨ a.val = 0)) ∨
      (x.val = p+3 ∧ (a.val = p+2 ∨ a.val = 1)) := by
  unfold arrivals
  split_ifs <;> simp only [place, ReserveDesk.slot, ReserveDesk.key, mem_insert,
    mem_singleton, Option.some.injEq, Fin.ext_iff] <;> omega

theorem fractional (p : ℕ) (W : ℝ) :
    (∃ v, RealReserve univ (@move p) (tickets p) v ∧ ∀ x, v x ≤ W) ↔ 2 ≤ W := by
  constructor
  · rintro ⟨v,ok,bd⟩
    have pay (a : Button p) : ∑ x ∈ arrivals a, v x ≤ v (some a)*2 := by
      rw [← incoming]
      simpa [tickets] using (ok.2.2 a (some a))
    obtain ⟨a,b,c,d,e⟩ := (lists v).mp pay
    let u i := v (place p i)
    have telescope (j : ℕ) (hj : j ≤ p) : u 0 + 2*u 1 ≤ u j + 2*u (j+1) := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        specialize ih (by omega)
        have s : u j + u (j+1) ≤ u (j+2)*2 := e j hj
        linarith
    have h := telescope p le_rfl
    unfold u at h
    have one := ok.2.1 (place p 0) (mem_univ _)
    linarith [bd (place p (p+2))]
  · intro fits
    let a := (base p).toNat
    have pos : 0 < (a : ℝ) := by
      have : 0 < a := by have := base_pos p; unfold a; omega
      exact_mod_cast this
    have q := asReal univ (@move p) (tickets p) (construct p)
    refine ⟨fun x => (count p x : ℝ) / a,⟨fun x => by positivity,?_,?_⟩,?_⟩
    · intro x _
      rw [le_div_iff₀ pos,one_mul]
      have e : a ≤ count p x := by have := (count_bounds p x).1; unfold a; omega
      exact_mod_cast e
    · intro i y
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [mul_right_comm _ (↑a : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right (q.2.2 i y) (inv_nonneg.mpr pos.le)
    · intro x
      apply le_trans _ fits
      rw [div_le_iff₀ pos]
      have e : count p x ≤ 2*a := by
        have b := (count_bounds p x).2
        unfold width at b
        unfold a
        omega
      exact_mod_cast e

theorem size (p : ℕ) : 3*(width p : ℤ) = 20*2^p - 2*(-1)^p := by
  have h := base_pos p
  rw [width, Int.toNat_of_nonneg (by omega)]
  linarith [TwoSettings.value p]

theorem difference (p : ℕ) :
    (ReserveDesk.budget (p+2) : ℤ) - width p = (-1)^p := by
  have h := (ReserveDesk.gap (m := p+2) (by omega)).2.2
  rw [pow_add, pow_add] at h
  linarith [size p]

theorem example23 : Forever 18 1747626 ∧ ¬Forever 18 1747625 := by
  rw [whole, whole]
  have s := size 18
  norm_num at s
  omega

#print axioms reading
#print axioms graph
#print axioms construct
#print axioms whole
#print axioms fractional
#print axioms size
#print axioms difference
#print axioms example23
end TwoWheel
