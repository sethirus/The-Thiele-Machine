import MaskSteps
import Parity
import WidthLaw

/- Convert a finite arithmetic certificate to an assertion
   about the actual two jobs in the width theorem. -/
noncomputable section
open Majority PairTest MaskRound MaskCap MaskCount MaskSteps SealedMemory
namespace MaskDecision
set_option maxRecDepth 4096
variable {n D : ℕ} {s : ℝ}

theorem ruleOut (hs : 0 ≤ s)
    (tooMany : 1/4 < (D:ℝ) * (common quarter s n - s/2)) :
    ¬WidthLaw.bell quarter (1/4) D n := by
  rintro ⟨a,h,e⟩
  linarith [watch n D s hs a h]

theorem acceptCards (odd : Odd n) (ok : (D:ℝ)*Majority.failure quarter n ≤ 1/4) :
    WidthLaw.bell quarter (1/4) D n := by
  refine ⟨fun _ => Alarm.block odd,fun _ _ => rfl, ?_⟩
  rw [ring]
  linarith

theorem halves {q : ℝ} (hi : q ≤ 1) (ok : 1-(D:ℝ)*2*q ≥ 73/100) :
    3/4 ≤ (1+(1-2*q)^(D*2))/2 := by
  have h := one_add_mul_le_pow (a := -(2*q)) (by linarith) D
  rw [← sub_eq_add_neg] at h
  have u : 73/100 ≤ (1-2*q)^D := by linarith
  rw [pow_mul]
  nlinarith [sq_nonneg ((1-2*q)^D-73/100)]

theorem store {t : ℕ} (odd : Odd n) (days : t+1 = D*2)
    (lo : 0 ≤ Majority.failure quarter n) (hi : Majority.failure quarter n ≤ 1)
    (ok : 1-(D:ℝ)*2*Majority.failure quarter n ≥ 73/100) :
    RefillRun.can quarter n (t*(n-1)) (t+1) (3/4) ∧
    WidthLaw.pair quarter (1/4) (t+1) n := by
  obtain ⟨enc,C,Λ,bill,h,u,score⟩ := Parity.protocol odd quarter t lo hi
  have a := halves hi ok
  rw [← days] at a
  exact ⟨⟨enc,C,Λ,bill,h,u,a.trans score⟩,⟨enc,C,Λ,(by norm_num : (1:ℝ)/2+1/4 ≤ 3/4).trans
    (a.trans score)⟩⟩

structure Line (n D : ℕ) (c r : ℝ) where
  s : ℝ
  d : ℝ
  h : ℝ
  days : 3 ≤ D
  price : 0 ≤ s
  lo : 0 < d
  high : d ≤ common quarter s n
  endpt : common quarter s n ≤ 1
  bh : s/(2*common quarter s n) ≤ h
  hc : h ≤ c
  pos : 0 < few D d
  target : h+(c-h)/few D d ≤ r

theorem useLine {j : ℕ} {c r : ℝ} (row : Line n D c r)
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (ρ : MState (WidthTest.Space n))
    (cap : Cap (run quarter Φ ρ j) c) :
    Cap (run quarter Φ ρ (j+D)) r :=
  certificate Φ ρ row.days row.price row.lo row.high row.endpt row.bh row.hc
    row.pos row.target cap

theorem three {x y z : ℕ} {c d r : ℝ} (first : Line n x 1 c)
    (second : Line n y c d) (third : Line n z d r) (low : r < 3/4) :
    ¬WidthLaw.pair quarter (1/4) (x+y+z) n := by
  rintro ⟨enc,Φ,Λ,succ⟩
  let ρ := Joined.start enc
  have a := useLine (j := 0) first Φ ρ (MaskBlock.capped _)
  rw [Nat.zero_add] at a
  have b := useLine second Φ ρ a
  have e := MaskBlock.result quarter Φ ρ (useLine third Φ ρ b) Λ
  unfold ρ at e
  linarith

#print axioms ruleOut
#print axioms acceptCards
#print axioms halves
#print axioms store
#print axioms useLine
#print axioms three
end MaskDecision
