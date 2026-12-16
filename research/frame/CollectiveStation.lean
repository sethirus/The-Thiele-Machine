import CollectiveDiagonal
import AgeHistory

/- Hold a write command throughout the remote past. Use its fixed
   distribution as the initial law of any finite blank suffix. -/
noncomputable section
open Filter Finset CollectiveOptimum CollectiveWires CollectiveLists CollectiveWash
  AgeChannel AgeEcho AgeHistory
open scoped Topology
namespace CollectiveStation
variable {k n : ℕ} {q : ℝ} {g : Equiv.Perm (Joint k n)}
  {enough : 3 ≤ k} {odd : Odd n}

abbrev update (q : ℝ) (g : Equiv.Perm (Joint k n)) (enough : 3 ≤ k)
    (cmd : Bool × Bool) := step q (split k n).symm g (input enough cmd)

theorem fixed (lo : 0 < q) (hi : q < 1) (g : Equiv.Perm (Joint k n))
    (enough : 3 ≤ k) (b : Bool) :
    ∃ p, Law p ∧ update q g enough (true,b) p = p := by
  let p : Joint k n → ℝ := fun x => if x = default then 1 else 0
  have hp : Law p := by constructor <;> simp [p]; intros; split <;> simp
  let z := input enough (true,b)
  let f := step q (split k n).symm g
  let r := fun m => back f m (fun _ => z) p
  obtain ⟨w,hw,h⟩ := reservoir lo hi (split k n).symm g (fun _ => z) hp
  have lim (i) : Tendsto (fun m => r m i) atTop (𝓝 (w i)) :=
    h (fun _ => p) (fun _ => hp) i
  refine ⟨w,hw,?_⟩
  funext y
  have t : Tendsto (fun m => f z (r m) y) atTop (𝓝 (f z w y)) := by
    simp only [f,expand]
    exact tendsto_finset_sum _ fun i _ => (lim i).mul_const _
  exact tendsto_nhds_unique t ((lim y).comp (tendsto_add_atTop_nat 1))

def run (q : ℝ) (g : Equiv.Perm (Joint k n)) (enough : 3 ≤ k)
    (p : Joint k n → ℝ) : ℕ → Joint k n → ℝ
  | 0 => p
  | d+1 => update q g enough (false,false) (run q g enough p d)

def command (b : Bool) (d i : ℕ) : Bool × Bool := if i < d then (false,false) else (true,b)

def echo (lo : 0 < q) (hi : q < 1) (b : Bool) {p : Joint k n → ℝ}
    (hp : Law p) (eq : update q g enough (true,b) p = p) (d : ℕ) :
    Echo (device enough g) q where
  state i := CollectiveDiagonal.state (device enough g).positive (run q g enough p (d-i))
  letter i := raw enough (command b d i)
  valid i := by
    apply CollectiveDiagonal.valid
    induction d-i with
    | zero => exact hp
    | succ j ih => exact mass lo hi _ _ _ ih
  allowed i := ⟨_,rfl⟩
  step i := by
    rw [show (device enough g).U = AgeNoise.unit g from rfl, CollectiveDiagonal.tick]
    apply congrArg (CollectiveDiagonal.state _)
    unfold command
    split
    · rw [show d-i = d-(i+1)+1 by omega,run]
    · rw [show d-i = 0 by omega,show d-(i+1) = 0 by omega,run]
      exact eq.symm

def flip (b : Bool) : Equiv.Perm (Bits n) where
  toFun := relative b
  invFun := relative b
  left_inv x := by funext i; simp [relative]
  right_inv x := by funext i; simp [relative]

theorem mirror (b : Bool) (x y : Bits n) :
    law q (relative b x) (relative b y) = law q x y := by
  apply prod_congr rfl
  intro i _
  cases b <;> cases h : x i <;> cases e : y i <;> simp [relative,h,e,bit,vote]

theorem turn (odd : Odd n) (b : Bool) (x : Bits n) :
    lists odd (relative b x) = (b ^^ (lists odd x).1, (lists odd x).2) := by
  cases b
  · simp [show relative false x = x by funext i; simp [relative]]
  · simp [show relative true x = (fun i => !(x i)) by funext i; simp [relative],paired]

theorem same (odd : Odd n) (b : Bool) (x : Bits n) :
    compress odd k (relative b x) = compress odd k x := by simp [compress,turn]

theorem factor (q : ℝ) (x y : Joint k n) :
    AgeNoise.kernel q (split k n).symm x y = law q x.1 y.1 * law q x.2 y.2 := by
  unfold AgeNoise.kernel
  rw [Fin.prod_univ_add]
  simp [split,law,CollectiveDiagonal.bitProb,Fin.append_left,Fin.append_right]

def read (p : Joint k n → ℝ) (f : Bits n → ℝ) := ∑ x, p x * f x.2

theorem marginal (q : ℝ) (x : Joint k n) (b : Bool) (f : Bits n → ℝ) :
    (∑ y, AgeNoise.kernel q (split k n).symm x y * f y.2) =
      ∑ y, law q (relative b x.2) y * f (relative b y) := by
  simp only [factor,Fintype.sum_prod_type,mul_assoc,← mul_sum,← sum_mul,CollectiveWash.unit,one_mul]
  rw [← Equiv.sum_comp (flip b) (fun y => law q x.2 y * f y)]
  simp only [flip,Equiv.coe_fn_mk,← mirror (q := q) b x.2 (relative b _)]
  simp [show ∀ y : Bits n, relative b (relative b y) = y from (flip b).left_inv]

theorem advance (works : executes enough odd g) (cmd : Bool × Bool)
    (p : Joint k n → ℝ) (f : Bits n → ℝ) :
    read (update q g enough cmd p) f =
      read p (fun x => ∑ y, law q (compress odd k x) y *
        f (relative (target cmd (lists odd x).1) y)) := by
  simp only [read,update,expand,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_assoc,← mul_sum]
  rw [marginal _ _ (target cmd (lists odd x.2).1), (output works cmd x.2).1]
end CollectiveStation

namespace CollectiveStation
variable {k n : ℕ} {q : ℝ} {g : Equiv.Perm (Joint k n)}
  {enough : 3 ≤ k} {odd : Odd n}

def dist (b : Bool) (p : Joint k n → ℝ) (x : Bits n) := ∑ u, p (u,relative b x)

theorem test (b : Bool) (p : Joint k n → ℝ) (f : Bits n → ℝ) :
    (∑ x, dist b p x * f x) = read p (fun x => f (relative b x)) := by
  simp only [dist,sum_mul,read,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (flip b) (fun x => p (u,x) * f (relative b x))]
  simp [flip,show ∀ x : Bits n, relative b (relative b x) = x from (flip b).left_inv]

theorem prob (b : Bool) {p : Joint k n → ℝ} (hp : Law p) : Law (dist b p) := by
  refine ⟨fun x => sum_nonneg (fun _ _ => hp.1 _),?_⟩
  simpa [read,hp.2] using test b p (fun _ => 1)

theorem stationary (works : executes enough odd g) {b : Bool} {p : Joint k n → ℝ}
    (eq : update q g enough (true,b) p = p) (f : Bits n → ℝ) :
    (∑ x, dist b p x * f x) = ∑ x, dist b p x * ∑ y, law q (compress odd k x) y * f y := by
  rw [test,test b p (fun x => ∑ y, law q (compress odd k x) y * f y)]
  conv => lhs; rw [← eq,advance works]
  simp only [target,if_true,same,show ∀ x : Bits n, relative b (relative b x) = x from
    (flip b).left_inv]
end CollectiveStation
#print axioms CollectiveStation.fixed
#print axioms CollectiveStation.mirror
#print axioms CollectiveStation.turn
#print axioms CollectiveStation.same
#print axioms CollectiveStation.factor
#print axioms CollectiveStation.marginal
#print axioms CollectiveStation.advance
#print axioms CollectiveStation.test
#print axioms CollectiveStation.prob
#print axioms CollectiveStation.stationary
