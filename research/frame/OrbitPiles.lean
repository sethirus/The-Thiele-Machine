import OrbitWords

noncomputable section
open CubeLaw Chance OrbitMap BranchLaw Real Finset
namespace Families

variable {n : ℕ} {I : Type} [Fintype I]

def chance (r : Action n I) (p : ℝ) (P a : I → ℝ) :=
  ∑ i, P i * ∑ m, throws p m * a (r.run m i)

theorem total (p : ℝ) (n : ℕ) : ∑ m : Bits n, throws p m = 1 := by
  let f (_ : Fin n) (b : Bool) := if b then p else 1-p
  change (∑ m : Bits n, ∏ i, f i (m i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) f]
  simp [f]

variable {p : ℝ} {N P a : I → ℝ}

theorem prob (r : Action n I) (hp : 0 < p) (half : p ≤ 1/2)
    (h : Law P) (ha : ∀ i, 0 ≤ a i) : 0 ≤ chance r p P a := by
  refine sum_nonneg fun i _ => mul_nonneg (h.1 i) (sum_nonneg fun m _ => mul_nonneg ?_ (ha _))
  exact prod_nonneg fun j _ => by split <;> linarith

theorem outside (r : Action n I) (p : ℝ) (h : Law P) (a : I → ℝ) :
    chance r p P (fun i => 1-a i) = 1 - chance r p P a := by
  unfold chance
  simp_rw [mul_sub, mul_one, sum_sub_distrib, total, mul_sub, mul_one, sum_sub_distrib, h.2]

theorem unit (I : Type) [Fintype I] [Nonempty I] : ∑ _ : I, one I = 1 := by
  simp [one,Fintype.card_ne_zero]

theorem bound (r : Action n I) (hp : 0 < p) (half : p ≤ 1/2)
    (hN : Law N) (hP : Law P) (ha : ∀ i, a i = 0 ∨ a i = 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    u * exp (-(Cells.price p*(divU N (one I) + divU P (one I) + log 2))) ≤
    u * chance r p N (fun i => 1-a i) + v * chance r p P a := by
  have : Nonempty I := ⟨r.point⟩
  have ax (i : I) : 1-a i = 0 ∨ 1-a i = 1 := by
    rcases ha i with h|h <;> simp [h]
  have cost := (Cells.sizes hp half).trans' (by positivity : 0 ≤ 1/p)
  have low := Seen.entropy hN (pos r) (unit I)
  have high := Seen.entropy hP (pos r) (unit I)
  by_cases t : 1/2 ≤ (∑ i, a i)*one I
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hu
      (prob r hp half hN (fun i => by rcases ax i with h|h <;> norm_num [h]))))
    refine mul_le_mul hv (le_trans ?_ (OrbitTest.event r hp half hP ha t))
      (exp_pos _).le (hu.trans hv)
    rw [exp_le_exp]
    linarith [mul_nonneg cost low]
  · have hit : 1/2 ≤ (∑ i, (1-a i))*one I := by
      rw [sum_sub_distrib,sub_mul,sum_mul]
      simp_rw [one_mul]
      rw [unit]
      linarith
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (hu.trans hv)
      (prob r hp half hP (fun i => by rcases ha i with h|h <;> norm_num [h]))))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (OrbitTest.event r hp half hN ax hit)) hu
    rw [exp_le_exp]
    linarith [mul_nonneg cost high]
#print axioms total
#print axioms prob
#print axioms outside
#print axioms bound
end Families
end

noncomputable section
open CubeLaw Chance OrbitMap BranchLaw Real Finset Families
namespace Piles
variable {n : ℕ} {I : Type} [Fintype I]

def after (r : Action n I) (p : ℝ) (P : I → ℝ) (y : I) :=
  ∑ m, throws p m * P ((r.run m).symm y)

theorem readout (r : Action n I) (p : ℝ) (P a : I → ℝ) :
    (∑ y, after r p P y * a y) = chance r p P a := by
  unfold after chance
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← Equiv.sum_comp (r.run m) (fun y => throws p m * P ((r.run m).symm y) * a y)]
  exact sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply];ring

def negative (z : ℝ) : ℝ := if z < 0 then 1 else 0

theorem measured (z : ℝ) : max (-z) 0 = -z * negative z := by
  unfold negative
  split
  · rw [mul_one,max_eq_left (by linarith)]
  · rw [mul_zero,max_eq_right (by linarith)]

def lost (r : Action n I) (p u v : ℝ) (N P : I → ℝ) :=
  u - ∑ i, max (-(v * after r p P i - u * after r p N i)) 0

theorem exact_loss (r : Action n I) (p u v : ℝ) {N : I → ℝ} (hN : Law N) (P : I → ℝ) :
    let a := fun i => negative (v * after r p P i - u * after r p N i)
    lost r p u v N P =
    u * chance r p N (fun i => 1-a i) + v * chance r p P a := by
  dsimp only
  rw [outside r p hN,← readout,← readout]
  unfold lost
  simp_rw [measured,neg_sub,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  ring

theorem account (r : Action n I) {p : ℝ} (hp : 0 < p) (half : p ≤ 1/2)
    {N P : I → ℝ} (hN : Law N) (hP : Law P)
    {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    u * exp (-(Cells.price p*(divU N (one I) + divU P (one I) + log 2))) ≤
    lost r p u v N P := by
  rw [exact_loss r p u v hN]
  apply Families.bound r hp half hN hP _ hu hv
  intro i
  unfold negative
  split <;> simp
#print axioms readout
#print axioms exact_loss
#print axioms account
end Piles
end

noncomputable section
open BranchLaw PairLaw Real Finset
namespace Ticket

theorem entry {x t q : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t*x ≤ q) (u : ℝ) :
    t*term x u + x*(t*log t) ≤ t*x*(log q-log u) := by
  rcases hx.eq_or_lt with e|a
  · simp [← e,term]
  rcases ht.eq_or_lt with e|b
  · simp [← e,term]
  have c := log_le_log (mul_pos b a) h
  rw [log_mul b.ne' a.ne'] at c
  unfold term
  linarith [mul_le_mul_of_nonneg_left c (mul_pos b a).le]

variable {I K : Type} [Fintype I] [Fintype K]
theorem sort {t : K → ℝ} {P : K → I → ℝ} {q : I → ℝ} (ht : Law t)
    (hP : ∀ i, Law (P i)) (sum : ∀ j, ∑ i, t i * P i j = q j) (u : ℝ) :
    (∑ i, t i * divU (P i) u) + (∑ i, t i * log (t i)) ≤ divU q u := by
  have single (i : K) (j : I) : t i * P i j ≤ q j := by
    rw [← sum j]
    exact single_le_sum (f := fun k => t k * P k j)
      (fun k _ => mul_nonneg (ht.1 k) ((hP k).1 j)) (mem_univ _)
  have b := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    entry ((hP i).1 j) (ht.1 i) (single i j) u
  have total (i : K) := (hP i).2
  simp_rw [sum_add_distrib,← sum_mul,← mul_sum,total,one_mul] at b
  conv_rhs at b => rw [sum_comm]
  simp_rw [← sum_mul,sum] at b
  exact b
#print axioms entry
#print axioms sort
end Ticket
end

noncomputable section
open Real BranchLaw PairLaw OrbitMap Finset
namespace Tickets

variable {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
theorem fee {t : K → ℝ} (ht : Law t) :
    -(∑ i, t i * log (t i)) ≤ log (Fintype.card K) := by
  have pos : 0 < one K := by unfold one;positivity
  have unit : ∑ _ : K, one K = 1 := by simp [one,Fintype.card_ne_zero]
  have h := Seen.entropy ht pos unit
  unfold divU term at h
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,ht.2,one_mul,one,log_inv] at h
  linarith

theorem bill {t : K → ℝ} {P : K → I → ℝ} {q : I → ℝ} (ht : Law t)
    (hP : ∀ i, Law (P i)) (cover : ∀ j, ∑ i, t i * P i j = q j) (u : ℝ) :
    (∑ i, t i * divU (P i) u) ≤ divU q u + log (Fintype.card K) := by
  linarith [Ticket.sort ht hP cover u,fee ht]

theorem signed [Nonempty I] {t : Fin 3 → ℝ} {P : Fin 3 → I → ℝ} {q : I → ℝ}
    (ht : Law t) (hP : ∀ i, Law (P i)) (cover : ∀ j, ∑ i, t i * P i j = q j) :
    t 0 * divU (P 0) (one I) + t 1 * divU (P 1) (one I) ≤ divU q (one I) + log 3 := by
  have pos : 0 < one I := by unfold one;positivity
  have unit : ∑ _ : I, one I = 1 := by simp [one,Fintype.card_ne_zero]
  have z := mul_nonneg (ht.1 2) (Seen.entropy (hP 2) pos unit)
  have b := bill ht hP cover (one I)
  norm_num [Fin.sum_univ_succ] at b
  linarith
#print axioms fee
#print axioms bill
#print axioms signed
end Tickets
end

noncomputable section
open BranchLaw PairLaw Real OrbitMap Finset
namespace SpareTicket

variable {I : Type} [Fintype I] {N P q : I → ℝ} {a b : ℝ}

theorem rest (n : Law N) (p : Law P) (h : Law q)
    (le : ∀ i, a * N i + b * P i ≤ q i) :
    0 ≤ 1-(a+b) ∧ ∃ R : I → ℝ, Law R ∧
      ∀ i, a * N i + b * P i + (1-(a+b))*R i = q i := by
  let d i := q i - (a*N i+b*P i)
  have pos (i : I) : 0 ≤ d i := sub_nonneg.mpr (le i)
  have e : ∑ i, d i = 1-(a+b) := by
    unfold d
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,h.2,n.2,p.2,mul_one,mul_one]
  have c : 0 ≤ 1-(a+b) := e ▸ (sum_nonneg fun i _ => pos i)
  refine ⟨c,?_⟩
  rcases c.eq_or_lt with z|z
  · refine ⟨q,h,fun i => ?_⟩
    have g := single_le_sum (s := univ) (f := d) (fun j _ => pos j) (mem_univ i)
    rw [e,← z] at g
    unfold d at g
    rw [← z,zero_mul,add_zero]
    linarith [le i]
  refine ⟨fun i => d i / (1-(a+b)),⟨fun i => div_nonneg (pos i) z.le,?_⟩,?_⟩
  · rw [← sum_div,e,div_self z.ne']
  intro i
  rw [mul_div_cancel₀ _ z.ne']
  unfold d
  ring

theorem pay [Nonempty I] (n : Law N) (p : Law P) (h : Law q)
    (u : 0 ≤ a) (v : 0 ≤ b) (le : ∀ i, a * N i + b * P i ≤ q i) :
    a*divU N (one I) + b*divU P (one I) ≤ divU q (one I) + log 3 := by
  obtain ⟨c,R,r,hR⟩ := rest n p h le
  let t : Fin 3 → ℝ := ![a,b,1-(a+b)]
  let L : Fin 3 → I → ℝ := ![N,P,R]
  have ht : Law t := by
    constructor
    · intro i
      fin_cases i
      · exact u
      · exact v
      · exact c
    · simp [t,Fin.sum_univ_succ];ring
  have hL (i : Fin 3) : Law (L i) := by
    fin_cases i
    · exact n
    · exact p
    · exact r
  have full (i : I) : ∑ j, t j * L j i = q i := by
    simp [t,L,Fin.sum_univ_succ,← add_assoc,hR]
  exact Tickets.signed ht hL full
#print axioms rest
#print axioms pay
end SpareTicket
end

noncomputable section
open PairLaw BranchLaw Chance OrbitMap Real Finset
namespace PileLoss

theorem tangent {I : Type} [Fintype I] {w d loss : I → ℝ} {k c x δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hk : 0 ≤ k) (mass : δ ≤ ∑ i, w i)
    (budget : (∑ i, w i * d i) ≤ x * ∑ i, w i)
    (step : ∀ i, w i * exp (-(k*(d i+c))) ≤ loss i) :
    δ * exp (-(k*(x+c))) ≤ ∑ i, loss i := by
  let z := -(k*(x+c))
  have h (i : I) : exp z * (w i + k*(x*w i-w i*d i)) ≤ loss i := by
    have e := mul_le_mul_of_nonneg_left (add_one_le_exp (-(k*(d i+c))-z))
      (mul_nonneg (exp_pos z).le (hw i))
    rw [exp_sub] at e
    have eq : exp z * w i * (exp (-(k*(d i+c))) / exp z) = w i * exp (-(k*(d i+c))) := by
      field_simp
    rw [eq] at e
    refine le_trans (le_of_eq ?_) (e.trans (step i))
    unfold z
    ring
  have g := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum] at g
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mass.trans (le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr budget)))) (exp_pos z).le) g

variable {I : Type} [Fintype I]

theorem charge [Nonempty I] {N P q : I → ℝ} (n : Law N) (p : Law P) (h : Law q)
    {u v s : ℝ} (u0 : 0 ≤ u) (uv : u ≤ v) (s0 : 0 < s)
    (le : ∀ i, u * N i + v * P i ≤ 2*s*q i) :
    u*(divU N (one I) + divU P (one I)) ≤ 2*s*(divU q (one I) + log 3) := by
  have c : 0 < 2*s := by positivity
  have f (i : I) : u/(2*s)*N i+v/(2*s)*P i ≤ q i := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,← add_div,div_le_iff₀ c,mul_comm (q i)]
    apply le
  have d := SpareTicket.pay n p h (div_nonneg u0 c.le) (div_nonneg (u0.trans uv) c.le) f
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ c] at d
  have l := Seen.entropy p (by unfold one;positivity : 0 < one I) (Families.unit I)
  linarith [mul_le_mul_of_nonneg_right uv l]
#print axioms tangent
#print axioms charge
end PileLoss
end

noncomputable section
open BranchLaw Chance OrbitMap Real Finset
namespace Packet

/- One family of directions. q is the conditional reference reading,
   s its total probability. u and v are unconditional signed pile sizes.
   Weight-zero families may be omitted when supplying the data. -/
structure Family (n : ℕ) where
  size : ℕ
  act : Action n (Fin size)
  N : (Fin size) → ℝ
  P : (Fin size) → ℝ
  q : (Fin size) → ℝ
  neg : Law N
  pos : Law P
  ref : Law q
  u : ℝ
  v : ℝ
  s : ℝ
  present : 0 < s
  nonneg : 0 ≤ u
  cover : u ≤ v
  limit : ∀ i, u*N i + v*P i ≤ 2*s*q i

variable {n : ℕ}

def loss (p : ℝ) (g : Family n) := Piles.lost g.act p g.u g.v g.N g.P
def cost (g : Family n) := g.s * divU g.q (one (Fin g.size))
def both (g : Family n) := divU g.N (one (Fin g.size)) + divU g.P (one (Fin g.size))

theorem paid (g : Family n) : g.u * both g ≤ 2*(cost g + g.s*log 3) := by
  have : Nonempty (Fin g.size) := ⟨g.act.point⟩
  refine le_trans (PileLoss.charge g.neg g.pos g.ref g.nonneg g.cover g.present g.limit) ?_
  unfold cost
  exact le_of_eq (by ring)

theorem layer {K : Type} [Fintype K] (g : K → Family n)
    {p δ C : ℝ} (hp : 0 < p) (half : p ≤ 1/2)
    (dp : 0 < δ) (cn : 0 ≤ C)
    (reserve : δ ≤ ∑ i, (g i).u)
    (full : ∑ i, (g i).s = 1) (room : (∑ i, cost (g i)) ≤ C) :
    δ * exp (-(Cells.price p * (2*(C + log 3)/δ + log 2))) ≤ ∑ i, loss p (g i) := by
  have nonneg := (Cells.sizes hp half).trans' (by positivity : 0 ≤ 1/p)
  apply PileLoss.tangent (d := fun i => both (g i)) (fun i => (g i).nonneg) nonneg reserve
  · have le := sum_le_sum (s := univ) fun i _ => paid (g i)
    rw [← mul_sum,sum_add_distrib,← sum_mul,full,one_mul] at le
    have e : 0 ≤ log 3 := log_nonneg (by norm_num)
    have f := mul_le_mul_of_nonneg_left reserve (by positivity : 0 ≤ 2*(C+log 3)/δ)
    rw [div_mul_cancel₀ _ dp.ne'] at f
    linarith
  · intro i
    exact Piles.account (g i).act hp half (g i).neg (g i).pos (g i).nonneg (g i).cover
#print axioms paid
#print axioms layer
end Packet
end
