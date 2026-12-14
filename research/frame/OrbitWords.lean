import OrbitPairs

noncomputable section
open PairLaw BranchLaw BranchCost Couple Finset
namespace CubeLaw
variable {I A : Type} [Fintype I] [Fintype A] {u p : ℝ}

theorem move (e : I ≃ A) {H : A → A → ℝ}
    (h : Fits p u (fun i j => H (e i) (e j))) : Fits p u H := by
  obtain ⟨hu,pos,ok⟩ := h
  refine ⟨hu,fun x y => by simpa using pos (e.symm x) (e.symm y),?_⟩
  intro P B hP hB
  have law (f : A → ℝ) (h : Law f) : Law (fun i => f (e i)) :=
    ⟨fun i => h.1 _,(e.sum_comp f).trans h.2⟩
  obtain ⟨J,hJ,r,c,cost⟩ := ok _ _ (law P hP) (law B hB)
  refine ⟨fun x y => J (e.symm x) (e.symm y),fun x y => hJ _ _,?_,?_,?_⟩
  · intro x
    rw [e.symm.sum_comp (J (e.symm x)),r,Equiv.apply_symm_apply]
  · intro y
    rw [e.symm.sum_comp (fun i => J i (e.symm y)),c,Equiv.apply_symm_apply]
  · unfold cross divU
    rw [← e.sum_comp (fun x => ∑ y, term (J (e.symm x) (e.symm y)) (H x y)),
      ← e.sum_comp (fun x => term (P x) u),← e.sum_comp (fun x => term (B x) u)]
    refine le_trans (le_of_eq ?_) cost
    apply sum_congr rfl
    intro i _
    rw [← e.sum_comp (fun y => term (J (e.symm (e i)) (e.symm y)) (H (e i) y))]
    simp only [Equiv.symm_apply_apply]

abbrev Bits (n : ℕ) := Fin n → Bool
def noise (p : ℝ) {n : ℕ} (x y : Bits n) := ∏ i, Cells.coin p (x i) (y i)

theorem cube (hp : 0 < p) (half : p ≤ 1/2) (n : ℕ) :
    Fits p ((1/2)^n) (@noise p n) := by
  induction n with
  | zero =>
    let e : Unit ≃ Bits 0 := ⟨fun _ => Fin.elim0,fun _ => (),fun _ => rfl,
      fun _ => funext fun i => Fin.elim0 i⟩
    apply move e
    simpa [noise] using start p
  | succ n ih =>
    let e : Bits n × Bool ≃ Bits (n+1) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => Bool)
    have g (x : Bits n × Bool) : e x = Fin.cons x.2 x.1 := rfl
    have f : (fun i j => noise p (e i) (e j)) = ref p (@noise p n) := by
      funext i j
      simp [noise,g,Fin.prod_univ_succ,ref,mul_comm]
    apply move e
    rw [pow_succ,f]
    exact step hp half ih
#print axioms move
#print axioms cube
end CubeLaw
end

noncomputable section
open CubeLaw PairLaw BranchLaw Finset Real
namespace Chance

variable {n : ℕ}
def fair (n : ℕ) : ℝ := (1/2)^n
def change (x m : Bits n) : Bits n := fun i => xor (x i) (m i)
def throws (p : ℝ) (m : Bits n) : ℝ := ∏ i, if m i then p else 1-p

theorem permute (x : Bits n) (f : Bits n → ℝ) : ∑ m, f (change x m) = ∑ m, f m := by
  have h (m : Bits n) : change x (change x m) = m := by
    funext i
    unfold change
    cases x i <;> cases m i <;> rfl
  exact Equiv.sum_comp (⟨change x,change x,h,h⟩ : Equiv.Perm _) f

theorem product (p : ℝ) (x m : Bits n) :
    noise p x (change x m) = fair n * throws p m := by
  unfold noise fair throws
  rw [show ((1:ℝ)/2)^n = ∏ _ : Fin n, (1:ℝ)/2 by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold change Cells.coin
  cases x i <;> cases m i <;> simp <;> ring

theorem unit (n : ℕ) : ∑ _ : Bits n, fair n = 1 := by
  simp [fair,Bits]

theorem event {p : ℝ} (hp : 0 < p) (half : p ≤ 1/2)
    {P a : Bits n → ℝ} (h : Law P) (binary : ∀ y, a y = 0 ∨ a y = 1)
    (hit : 1/2 ≤ (∑ y, a y)*fair n) :
    exp (-(Cells.price p*(divU P (fair n) + log 2))) ≤
      ∑ x, P x * ∑ m, throws p m * a (change x m) := by
  refine le_trans (Wide.event hp half (cube hp half n) (unit n) h binary hit) (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  rw [← permute x (fun y => noise p x y * P x / fair n * a y),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [product]
  have e : 0 < fair n := by unfold fair;positivity
  field_simp
#print axioms permute
#print axioms product
#print axioms unit
#print axioms event
end Chance
end

noncomputable section
open CubeLaw Chance PairLaw BranchLaw Finset Real
namespace OrbitMap
variable {n : ℕ} {I : Type} [Fintype I]

structure Action (n : ℕ) (I : Type) where
  point : I
  run : Bits n → Equiv.Perm I
  after : ∀ x m s, run (change x m) s = run m (run x s)
  reach : ∀ s, ∃ x, run x point = s

def index (r : Action n I) (x : Bits n) := r.run x r.point
def one (I : Type) [Fintype I] := (Fintype.card I : ℝ)⁻¹

omit [Fintype I] in
theorem same (r : Action n I) (f : I → ℝ) (y : I) :
    ∑ m, f (r.run m y) = ∑ m, f (index r m) := by
  obtain ⟨x,rfl⟩ := r.reach y
  have h := permute x (fun m => f (index r m))
  simpa only [index,r.after] using h

theorem pos (r : Action n I) : 0 < one I := by
  have : Nonempty I := ⟨r.point⟩
  unfold one
  positivity

theorem average (r : Action n I) (f : I → ℝ) :
    (∑ x, f (index r x)) * fair n = (∑ y, f y) * one I := by
  have : Nonempty I := ⟨r.point⟩
  have a : ∑ _ : I, one I = 1 := by
    simp [one,Fintype.card_ne_zero]
  have b (m : Bits n) : ∑ i, f (r.run m i) = ∑ i, f i := Equiv.sum_comp (r.run m) f
  calc
    _ = ∑ i : I, (∑ m, f (r.run m i)) * fair n * one I := by
      simp_rw [same r f,← mul_sum,a,mul_one]
    _ = _ := by
      rw [← sum_mul,← sum_mul,sum_comm]
      simp_rw [b]
      rw [sum_mul,← mul_sum,unit,mul_one]

def lift (r : Action n I) (P : I → ℝ) (x : Bits n) :=
  P (index r x) * fair n / one I

theorem expect (r : Action n I) (P f : I → ℝ) :
    (∑ x, lift r P x * f (index r x)) = ∑ y, P y * f y := by
  have e := average r (fun y => P y * f y)
  rw [← div_eq_iff (pos r).ne'] at e
  rw [← e,sum_mul,sum_div]
  exact sum_congr rfl fun x _ => by unfold lift;ring
#print axioms same
#print axioms average
#print axioms expect
end OrbitMap
end

noncomputable section
open CubeLaw Chance BranchLaw OrbitMap PairLaw Real Finset
namespace OrbitTest
variable {n : ℕ} {I : Type} [Fintype I]

theorem lifted (r : Action n I) {P : I → ℝ} (l : Law P) : Law (OrbitMap.lift r P) := by
  constructor
  · exact fun x => div_nonneg (mul_nonneg (l.1 _) (by unfold fair;positivity)) (pos r).le
  · simpa [l.2] using expect r P (fun _ => 1)

theorem cost (r : Action n I) {P : I → ℝ} (l : Law P) :
    divU (OrbitMap.lift r P) (fair n) = divU P (one I) := by
  refine Eq.trans ?_ (expect r P (fun i => log (P i)-log (one I)))
  apply sum_congr rfl
  intro x _
  unfold term OrbitMap.lift
  rcases (l.1 (index r x)).eq_or_lt with h|h
  · simp [← h]
  have g : 0 < fair n := by unfold fair;positivity
  rw [log_div (mul_pos h g).ne' (pos r).ne',log_mul h.ne' g.ne']
  ring

theorem event (r : Action n I) {p : ℝ} (hp : 0 < p) (half : p ≤ 1/2)
    {P a : I → ℝ} (l : Law P) (binary : ∀ i, a i = 0 ∨ a i = 1)
    (hit : 1/2 ≤ (∑ i, a i)*one I) :
    exp (-(Cells.price p*(divU P (one I) + log 2))) ≤
    ∑ i, P i * ∑ m, throws p m * a (r.run m i) := by
  have e := Chance.event hp half (lifted r l) (fun x => binary (index r x))
    (hit.trans_eq (average r a).symm)
  rw [cost r l] at e
  have t (x m : Bits n) : index r (change x m) = r.run m (index r x) :=
    r.after x m r.point
  simp_rw [t] at e
  exact e.trans_eq (expect r P (fun i => ∑ m, throws p m * a (r.run m i)))
#print axioms lifted
#print axioms cost
#print axioms event
end OrbitTest
end

noncomputable section
open CubeLaw BranchLaw Chance Real Finset
namespace Unequal

/- Making one label mean just one word need not give an action on
   labels. For every starting word the probability of hitting the
   all-zero word is the probability of its own mask. -/
theorem unique {n : ℕ} (x m : Bits n) :
    change x m = (fun _ => false) ↔ m = x := by
  constructor
  · intro e
    funext i
    have h := congrFun e i
    unfold change at h
    cases hx : x i <;> cases hm : m i <;> simp [hx,hm] at *
  · rintro rfl
    funext i
    unfold change
    cases m i <;> rfl

theorem upper (x : Bits 128) : throws (1/4) x ≤ ((3:ℝ)/4)^128 := by
  unfold throws
  rw [show ((3:ℝ)/4)^128 = ∏ _ : Fin 128, (3:ℝ)/4 by simp [div_pow]]
  apply prod_le_prod
  · intro i _
    split <;> norm_num
  · intro i _
    split <;> norm_num

theorem low : ((3:ℝ)/4)^128 < exp (-(Cells.price (1/4) * (0 + log 2))) := by
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have k : Cells.price (1/4) ≤ 48 := by
    unfold Cells.price
    rw [show (2:ℝ)/(1/4)=2^3 by norm_num,log_pow]
    norm_num
    linarith
  have a : ((3:ℝ)/4)^128 < (2^48:ℝ)⁻¹ := by norm_num
  refine a.trans_le ?_
  rw [← exp_log (by positivity : 0 < (2^48:ℝ)⁻¹),exp_le_exp,log_inv,log_pow]
  norm_num
  linarith [mul_le_mul_of_nonneg_right k (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem fail {P : Bits 128 → ℝ} (h : Law P) :
    (∑ x, P x * throws (1/4) x) < exp (-(Cells.price (1/4) * (0 + log 2))) := by
  refine lt_of_le_of_lt (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (upper x) (h.1 x)) ?_
  rw [← sum_mul,h.2,one_mul]
  exact low
#print axioms unique
#print axioms upper
#print axioms low
#print axioms fail
end Unequal
end
