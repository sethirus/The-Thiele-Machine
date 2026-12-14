import OrbitCoins

noncomputable section
open Prefix PairLaw Finset
namespace BranchLaw

variable {I : Type} [Fintype I]

def Law (P : I → ℝ) := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def parent (P : I × Bool → ℝ) (x : I) := mass fun i => P (x,i)

theorem earlier {P : I × Bool → ℝ} (h : Law P) : Law (parent P) := by
  refine ⟨fun x => pos (fun i => h.1 (x,i)),?_⟩
  have e := h.2
  rw [Fintype.sum_prod_type] at e
  simpa only [Fintype.sum_bool,parent,mass] using e

def divU (P : I → ℝ) (u : ℝ) := ∑ x, term (P x) u

def rate (P : I × Bool → ℝ) (x : I) := bias (offset fun i => P (x,i))

theorem chain {P : I × Bool → ℝ} (h : Law P) {u : ℝ} (hu : 0 < u) :
    divU P (u*(1/2)) = divU (parent P) u + ∑ x, parent P x * rate P x := by
  unfold divU
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_congr rfl fun x _ => Prefix.price hu (fun i => h.1 (x,i))

def child (p : ℝ) (P B : I × Bool → ℝ) (J : I → I → ℝ) (x y : I × Bool) :=
  Leaf.grow p (J x.1 y.1) (fun i => P (x.1,i)) (fun j => B (y.1,j)) x.2 y.2

variable {P B : I × Bool → ℝ} {J : I → I → ℝ} {p : ℝ}

theorem rows (h : Law P) (r : ∀ x, ∑ y, J x y = parent P x) (x : I × Bool) :
    ∑ y, child p P B J x y = P x := by
  rw [Fintype.sum_prod_type]
  unfold child
  simp_rw [Leaf.rows, ← sum_mul, r]
  exact law (fun i => h.1 (x.1,i)) x.2

theorem cols (h : Law B) (c : ∀ y, ∑ x, J x y = parent B y) (y : I × Bool) :
    ∑ x, child p P B J x y = B y := by
  rw [Fintype.sum_prod_type]
  unfold child
  simp_rw [Leaf.cols, ← sum_mul, c]
  exact law (fun j => h.1 (y.1,j)) y.2
#print axioms earlier
#print axioms chain
#print axioms rows
#print axioms cols
end BranchLaw
end

noncomputable section
open PairLaw BranchLaw Finset
namespace BranchCost

variable {I : Type} [Fintype I]

def cross (J H : I → I → ℝ) := ∑ x, ∑ y, term (J x y) (H x y)

def ref (p : ℝ) (H : I → I → ℝ) (x y : I × Bool) :=
  H x.1 y.1 * Cells.coin p x.2 y.2

theorem expand (f : I × Bool → I × Bool → ℝ) :
    ∑ x, ∑ y, f x y = ∑ x, ∑ y, ∑ i, ∑ j, f (x,i) (y,j) := by
  simp_rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

theorem next_bound {p u : ℝ} (hp : 0 < p) (half : p ≤ 1/2) (hu : 0 < u)
    {P B : I × Bool → ℝ} (hP : Law P) (hB : Law B)
    {J H : I → I → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (hH : ∀ x y, 0 < H x y)
    (r : ∀ x, ∑ y, J x y = parent P x) (c : ∀ y, ∑ x, J x y = parent B y)
    (old : cross J H ≤ Cells.price p * (divU (parent P) u + divU (parent B) u)) :
    cross (child p P B J) (ref p H) ≤
    Cells.price p * (divU P (u*(1/2)) + divU B (u*(1/2))) := by
  unfold cross
  rw [expand]
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    Leaf.bound hp half (hJ x y) (hH x y) (fun i => hP.1 (x,i)) (fun j => hB.1 (y,j))) ?_
  simp_rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  have a : (∑ x, ∑ y, J x y * rate P x) = ∑ x, parent P x * rate P x := by
    simp_rw [← sum_mul,r]
  have b : (∑ x, ∑ y, J x y * rate B y) = ∑ y, parent B y * rate B y := by
    rw [sum_comm]
    simp_rw [← sum_mul,c]
  rw [chain hP hu,chain hB hu]
  unfold rate at a b
  rw [a,b]
  unfold cross at old
  unfold rate
  linarith
#print axioms expand
#print axioms next_bound
end BranchCost
end

/- Each enlargement adds a pair of bits. The distributions to couple
   can have arbitrary dependence between bits, including impossible
   prefixes. Only the reference law factors over positions. -/
noncomputable section
open BranchLaw BranchCost PairLaw Finset
namespace Couple
variable {I : Type} [Fintype I]

def Fits (p u : ℝ) (H : I → I → ℝ) :=
  0 < u ∧ (∀ x y, 0 < H x y) ∧
  ∀ P B : I → ℝ, Law P → Law B →
    ∃ J : I → I → ℝ, (∀ x y, 0 ≤ J x y) ∧
      (∀ x, ∑ y, J x y = P x) ∧ (∀ y, ∑ x, J x y = B y) ∧
      cross J H ≤ Cells.price p * (divU P u + divU B u)

theorem start (p : ℝ) : Fits p 1 (fun (_ _ : Unit) => 1) := by
  refine ⟨by norm_num,fun _ _ => by norm_num,?_⟩
  intro P B h g
  have a : P () = 1 := by simpa using h.2
  have b : B () = 1 := by simpa using g.2
  refine ⟨fun _ _ => 1,fun _ _ => by norm_num,?_,?_,?_⟩
  · rintro ⟨⟩;simp [a]
  · rintro ⟨⟩;simp [b]
  · simp [divU,cross,a,b,term]

theorem step {p u : ℝ} (hp : 0 < p) (half : p ≤ 1/2)
    {H : I → I → ℝ} (h : Fits p u H) : Fits p (u*(1/2)) (ref p H) := by
  obtain ⟨hu,hH,old⟩ := h
  refine ⟨by positivity,?_,?_⟩
  · exact fun x y => mul_pos (hH _ _) (lt_of_lt_of_le (by positivity : 0 < p/2)
      (Cells.floor half _ _))
  intro P B hP hB
  obtain ⟨J,hJ,r,c,l⟩ := old _ _ (earlier hP) (earlier hB)
  exact ⟨child p P B J, fun x y => Leaf.valid half (hJ _ _) (fun i => hP.1 (x.1,i))
    (fun j => hB.1 (y.1,j)) x.2 y.2,rows hP r,cols hB c,
    next_bound hp half hu hP hB hJ hH r c l⟩
#print axioms start
#print axioms step
end Couple
end

open BranchLaw BranchCost Couple PairLaw Finset Real
noncomputable section
namespace Paid

theorem cell {x z t u q : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (ht : 0 ≤ t)
    (hu : 0 < u) (hq : 0 < q) (support : t = 0 → x = 0) (a : ℝ) (ha : 0 ≤ a)
    (seen : x ≠ 0 → a = 1) :
    x - (z * t / u * a)/q ≤ term x z - x*(log t - log u) + x * log q := by
  by_cases h : x = 0
  · rw [h]
    simp only [term,zero_mul,zero_sub,sub_zero,add_zero,neg_nonpos]
    positivity
  have pt := ht.lt_of_ne fun e => h (support e.symm)
  rw [seen h,mul_one]
  have c := Tilt.term (y := z*t/u) 0 hx (by positivity) hq
    (fun e => absurd e (by positivity))
  rw [neg_zero,exp_zero,mul_one,log_div (by positivity) hu.ne',log_mul hz.ne' pt.ne'] at c
  unfold term
  linarith

variable {I : Type} [Fintype I]
def read (H : I → I → ℝ) (P a : I → ℝ) (u : ℝ) :=
  ∑ x, ∑ y, H x y * P x / u * a y

theorem row {J H : I → I → ℝ} {P a : I → ℝ} {u q : ℝ} (hu : 0 < u) (hq : 0 < q)
    (h : Law P) (ha : ∀ y, 0 ≤ a y) (pos : ∀ x y, 0 < H x y)
    (nonneg : ∀ x y, 0 ≤ J x y) (r : ∀ x, ∑ y, J x y = P x)
    (seen : ∀ x y, J x y ≠ 0 → a y = 1) (x : I) :
    P x - (∑ y, H x y * P x / u * a y)/q ≤
    (∑ y, term (J x y) (H x y)) - term (P x) u + P x * log q := by
  have sup (y : I) (e : P x = 0) : J x y = 0 := by
    have t := single_le_sum (s := univ) (f := J x) (fun j _ => nonneg x j) (mem_univ y)
    rw [r,e] at t
    exact le_antisymm t (nonneg x y)
  have t := sum_le_sum (s := univ) fun y _ =>
    cell (nonneg x y) (pos x y) (h.1 x) hu hq (sup y) _ (ha y) (seen x y)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,← sum_mul,r] at t
  exact t
#print axioms cell
#print axioms row
end Paid
end

noncomputable section
open Paid BranchLaw BranchCost Couple PairLaw Finset Real
namespace Seen

variable {I : Type} [Fintype I] {P a : I → ℝ} {H : I → I → ℝ} {u : ℝ}

theorem witness {f : I → ℝ} (pos : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra! no
  exact pos.not_ge (sum_nonpos fun i _ => no i)

theorem positive (hu : 0 < u) (pos : ∀ x y, 0 < H x y)
    (h : Law P) (ha : ∀ y, 0 ≤ a y) (hit : 0 < ∑ y, a y) :
    0 < read H P a u := by
  obtain ⟨x,hx⟩ := witness (show 0 < ∑ x, P x by rw [h.2];norm_num)
  obtain ⟨y,hy⟩ := witness hit
  have e (i j : I) : 0 ≤ H i j * P i / u * a j :=
    mul_nonneg (div_nonneg (mul_nonneg (pos _ _).le (h.1 _)) hu.le) (ha _)
  apply sum_pos' (fun i _ => sum_nonneg fun j _ => e i j)
  refine ⟨x,mem_univ _,sum_pos' (fun j _ => e x j) ⟨y,mem_univ _,?_⟩⟩
  exact mul_pos (div_pos (mul_pos (pos _ _) hx) hu) hy

theorem entropy (h : Law P) (hu : 0 < u) (unit : ∑ _ : I, u = 1) :
    0 ≤ divU P u := by
  have t (i : I) : P i - u ≤ term (P i) u := by
    simpa [term] using Tilt.term (y := u) 0 (h.1 i) hu.le (by norm_num : (0:ℝ)<1)
      (fun e => absurd e hu.ne')
  have z := sum_le_sum (s := univ) fun i _ => t i
  rwa [sum_sub_distrib,h.2,unit,sub_self] at z

theorem compare (hu : 0 < u) (pos : ∀ x y, 0 < H x y)
    (h : Law P) (ha : ∀ y, 0 ≤ a y) (hit : 0 < ∑ y, a y)
    {J : I → I → ℝ} (nonneg : ∀ x y, 0 ≤ J x y)
    (r : ∀ x, ∑ y, J x y = P x) (seen : ∀ x y, J x y ≠ 0 → a y = 1) :
    -log (read H P a u) ≤ cross J H - divU P u := by
  have hq := positive hu pos h ha hit
  have t := sum_le_sum (s := univ) fun x _ => row hu hq h ha pos nonneg r seen x
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_mul,h.2] at t
  unfold cross divU
  unfold Paid.read at *
  rw [div_self hq.ne'] at t
  linarith
#print axioms positive
#print axioms entropy
#print axioms compare
end Seen
end

noncomputable section
open PairLaw BranchLaw BranchCost Paid Finset Real
namespace Wide
variable {I : Type} [Fintype I] {u p : ℝ} {P a : I → ℝ} {H : I → I → ℝ}

theorem select (hu : 0 < u) (binary : ∀ y, a y = 0 ∨ a y = 1)
    (hit : 1/2 ≤ (∑ y, a y)*u) :
    ∃ B, Law B ∧ divU B u ≤ log 2 ∧ ∀ y, B y ≠ 0 → a y = 1 := by
  let s := ∑ y, a y
  have hs : 0 < s := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hit) hu.le
  let B (y : I) := a y / s
  have one : ∑ y, B y = 1 := by
    unfold B
    rw [← sum_div]
    exact div_self hs.ne'
  have e (y : I) : term (B y) u = B y * log (1/(s*u)) := by
    rcases binary y with h|h
    · simp [term,B,h]
    unfold term B
    rw [h,log_div one_ne_zero (mul_pos hs hu).ne',log_div one_ne_zero hs.ne',log_mul hs.ne' hu.ne']
    ring
  refine ⟨B,⟨fun y => div_nonneg (by rcases binary y with h|h <;> norm_num [h]) hs.le,one⟩,?_,?_⟩
  · unfold divU
    simp_rw [e,← sum_mul,one,one_mul]
    exact log_le_log (by positivity) ((div_le_iff₀ (by positivity : 0<s*u)).mpr
      (by unfold s;linarith))
  intro y g
  exact (binary y).resolve_left (fun h => g (by simp [B,h]))

theorem event (hp : 0 < p) (half : p ≤ 1/2) (h : Couple.Fits p u H)
    (unit : ∑ _ : I, u = 1) (l : Law P) (binary : ∀ y, a y = 0 ∨ a y = 1)
    (hit : 1/2 ≤ (∑ y, a y)*u) :
    exp (-(Cells.price p*(divU P u + log 2))) ≤ Paid.read H P a u := by
  obtain ⟨hu,pos,f⟩ := h
  have ha (i : I) : 0 ≤ a i := by rcases binary i with k|k <;> norm_num [k]
  have hs := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hit) hu.le
  obtain ⟨B,hB,b,keep⟩ := select hu binary hit
  obtain ⟨J,hJ,r,c,d⟩ := f _ _ l hB
  have e (x y : I) (g : J x y ≠ 0) : a y = 1 := by
    apply keep
    have i := single_le_sum (s := univ) (f := fun z => J z y) (fun z _ => hJ z y) (mem_univ x)
    rw [c] at i
    exact ((lt_of_le_of_ne (hJ x y) (Ne.symm g)).trans_le i).ne'
  have z := Seen.compare hu pos l ha hs hJ r e
  have cap := (Cells.sizes hp half).trans' (by positivity : 0 ≤ 1/p)
  have o := mul_le_mul_of_nonneg_left (add_le_add_right b (divU P u)) cap
  rw [← le_log_iff_exp_le (Seen.positive hu pos l ha hs)]
  linarith [Seen.entropy l hu unit]
#print axioms select
#print axioms event
end Wide
end
