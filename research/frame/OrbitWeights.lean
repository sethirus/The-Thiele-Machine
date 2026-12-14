import OrbitClock

/- A group of mass zero may have no sign. Normalize its zero pile by a fair
   distribution and prove that multiplying back recovers zero. A whole
   family of mass zero can then be dropped from the day. -/
noncomputable section
open BranchLaw PairLaw Chance OrbitMap Real Finset
namespace Signed

variable {n d : ℕ}
abbrev Row (d : ℕ) := Fin d → ℝ

def total (w : Row d) := ∑ i, w i
def plus (z : Row d) (i : Fin d) := max (z i) 0
def minus (z : Row d) (i : Fin d) := max (-z i) 0
def divide (w : Row d) (i : Fin d) :=
  if total w = 0 then one (Fin d) else w i / total w

theorem normalize (r : Action n (Fin d)) {w : Row d} (hw : ∀ i, 0 ≤ w i) :
    Law (divide w) ∧ ∀ i, total w * divide w i = w i := by
  have t : 0 ≤ total w := sum_nonneg fun i _ => hw i
  by_cases e : total w = 0
  · have : Nonempty (Fin d) := ⟨r.point⟩
    refine ⟨⟨fun i => by simp only [divide,if_pos e]; exact (pos r).le,?_⟩,fun i => ?_⟩
    · have nz : d ≠ 0 := by have := r.point.isLt; omega
      simp [divide,e,one,nz]
    · have b : w i ≤ total w := single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)
      rw [e,zero_mul]
      exact le_antisymm (hw i) (b.trans_eq e)
  refine ⟨⟨fun i => by rw [divide,if_neg e];exact div_nonneg (hw i) t,?_⟩,fun i => ?_⟩
  · simp only [divide,if_neg e,← sum_div]
    exact div_self e
  rw [divide,if_neg e,mul_div_cancel₀ _ e]

theorem net (z : Row d) (i : Fin d) : plus z i - minus z i = z i ∧
    minus z i + plus z i = |z i| := by
  unfold plus minus
  rcases le_total 0 (z i) with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]

theorem covered (z : Row d) (hz : 0 ≤ total z) : total (minus z) ≤ total (plus z) := by
  apply sub_nonneg.mp
  unfold total at *
  rw [← sum_sub_distrib]
  simp_rw [fun i => (net z i).1];exact hz

structure Weights (n d : ℕ) where
  r : Action n (Fin d)
  z : Row d
  w : Row d
  bound : ∀ i, |z i| ≤ 2*w i
  wash : 0 ≤ total z

variable (a : Weights n d)

theorem nonneg (i : Fin d) : 0 ≤ a.w i := by linarith [a.bound i,abs_nonneg (a.z i)]

def packet (h : 0 < total a.w) : Packet.Family n where
  size := d
  act := a.r
  N := divide (minus a.z)
  P := divide (plus a.z)
  q := divide a.w
  neg := (normalize a.r (w := minus a.z) (fun _ => le_max_right _ _)).1
  pos := (normalize a.r (w := plus a.z) (fun _ => le_max_right _ _)).1
  ref := (normalize a.r (nonneg a)).1
  u := total (minus a.z)
  v := total (plus a.z)
  s := total a.w
  present := h
  nonneg := sum_nonneg (fun _ _ => le_max_right _ _)
  cover := covered a.z a.wash
  limit i := by
    rw [(normalize a.r (w := minus a.z) (fun _ => le_max_right _ _)).2,
        (normalize a.r (w := plus a.z) (fun _ => le_max_right _ _)).2,
        (net a.z i).2,mul_assoc,(normalize a.r (nonneg a)).2]
    exact a.bound i

def washed (_i : Fin d) := total a.w * one (Fin d)
def charge := ∑ i, term (a.w i) (washed a i)
def loss (p : ℝ) := total (minus a.z) - total (minus (Piles.after a.r p a.z))

theorem cost (h : 0 < total a.w) : Packet.cost (packet a h) = charge a := by
  change total a.w * divU (divide a.w) (one (Fin d)) = _
  rw [divU,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have f := (normalize a.r (nonneg a)).2 i
  rw [term,term,washed,← mul_assoc,f]
  by_cases e : a.w i = 0
  · simp [e]
  have b : divide a.w i ≠ 0 := right_ne_zero_of_mul (f.trans_ne e)
  rw [log_mul h.ne' (pos a.r).ne']
  conv_rhs => rhs;lhs;rw [← f,log_mul h.ne' b]
  ring

theorem exact (h : 0 < total a.w) (p : ℝ) : Packet.loss p (packet a h) = loss a p := by
  have m := (normalize a.r (w := minus a.z) (fun _ => le_max_right _ _)).2
  have b := (normalize a.r (w := plus a.z) (fun _ => le_max_right _ _)).2
  have diff (i : Fin d) : total (plus a.z) * Piles.after a.r p (divide (plus a.z)) i -
      total (minus a.z) * Piles.after a.r p (divide (minus a.z)) i =
      Piles.after a.r p a.z i := by
    unfold Piles.after
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, mul_left_comm (total (minus a.z)),← mul_sub,b,m,(net a.z _).1]
  change total (minus a.z) - ∑ i, max (-(total (plus a.z) * Piles.after a.r p (divide (plus a.z)) i -
    total (minus a.z) * Piles.after a.r p (divide (minus a.z)) i)) 0 = _
  simp only [diff]
  rfl

theorem empty (e : total a.w = 0) (p : ℝ) :
    total (minus a.z) = 0 ∧ charge a = 0 ∧ loss a p = 0 := by
  have w (i : Fin d) := (normalize a.r (nonneg a)).2 i
  simp only [e,zero_mul] at w
  have z (i : Fin d) : a.z i = 0 := abs_nonpos_iff.mp (by linarith [a.bound i,w i])
  simp [charge,loss,minus,total,Piles.after,z,← w,term]
#print axioms normalize
#print axioms packet
#print axioms cost
#print axioms exact
#print axioms empty
end Signed

noncomputable section
open Finset Signed Tuesdays OrbitMap Chance
namespace PositiveDay

variable {n d : ℕ}

theorem wash (r : Action n (Fin d)) (w : Row d) (i : Fin d) :
    (∑ m, w (r.run m i)) * fair n = total w * one (Fin d) := by
  rw [same r w]
  exact average r w

theorem covers (r : Action n (Fin d)) (z : Row d) (i : Fin d)
    (h : 0 ≤ (∑ m, z (r.run m i)) * fair n) : 0 ≤ total z := by
  rw [wash] at h
  exact nonneg_of_mul_nonneg_left h (pos r)

variable {K : Type} [Fintype K] {size : K → ℕ} (a : ∀ i, Weights n (size i))

abbrev Active := { i : K // 0 < total (a i).w }

def number : Fin (Fintype.card (Active a)) ≃ Active a := (Fintype.equivFin _).symm

def families (j : Fin (Fintype.card (Active a))) :=
  packet (a (number a j).val) (number a j).property

theorem sum (f : K → ℝ) (off : ∀ i, total (a i).w = 0 → f i = 0) :
    (∑ j, f (number a j).val) = ∑ i, f i := by
  rw [Equiv.sum_comp (number a) (fun j => f j.val)]
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < total (a i).w) f
  have e : (∑ i : {i : K // ¬0 < total (a i).w}, f i.val) = 0 :=
    sum_eq_zero fun i _ => off i.val (le_antisymm (le_of_not_gt i.property)
      (sum_nonneg fun j _ => Signed.nonneg _ j))
  rw [e,add_zero] at h
  exact h

theorem before : (∑ j, (families a j).u) = ∑ i, total (minus (a i).z) :=
  sum a (fun i => total (minus (a i).z)) fun i e => (empty (a i) e 0).1

theorem budget : (∑ j, (families a j).s) = ∑ i, total (a i).w :=
  sum a (fun i => total (a i).w) fun _ e => e

theorem cost : (∑ j, Packet.cost (families a j)) = ∑ i, charge (a i) := by
  simp only [families,Signed.cost]
  exact sum a (fun i => charge (a i)) fun i e => (empty (a i) e 0).2.1

theorem missing (p : ℝ) : (∑ j, Packet.loss p (families a j)) =
    (∑ i, total (minus (a i).z)) - ∑ i, total (minus (Piles.after (a i).r p (a i).z)) := by
  simp only [families,Signed.exact]
  rw [← sum_sub_distrib]
  exact sum a (fun i => Signed.loss (a i) p) fun i e => (empty (a i) e p).2.2

theorem build {δ C : ℝ} (cn : 0 ≤ C)
    (gap : δ ≤ ∑ i, total (minus (a i).z)) (full : ∑ i, total (a i).w = 1)
    (room : (∑ i, charge (a i)) ≤ C) :
    ∃ day : Day n δ, day.C = C ∧ ∀ p, Tuesdays.loss p day =
      (∑ i, total (minus (a i).z)) - ∑ i, total (minus (Piles.after (a i).r p (a i).z)) :=
  ⟨⟨_,families a,C,cn,gap.trans_eq (before a).symm,(budget a).trans full,
    (cost a).trans_le room⟩,rfl,missing a⟩
#print axioms wash
#print axioms covers
#print axioms sum
#print axioms before
#print axioms budget
#print axioms cost
#print axioms missing
#print axioms build
end PositiveDay
