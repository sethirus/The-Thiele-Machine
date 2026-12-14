import AgeKernel
import AgeLayout

/- The word kernel on physical digits gives exactly the twenty-face
   count used by the finite certificate, before any counts are grouped. -/
noncomputable section
open Finset AgeRisk AgeCoins
namespace ScoreFaces
variable {r : ℕ}

def chars : {r : ℕ} → Word r → List Bool
  | 0, _ => []
  | n+1, x => x 0 :: chars (r := n) (Fin.tail x)

theorem length (x : Word r) : (chars x).length = r := by
  induction r with
  | zero => rfl
  | succ n ih => simp [chars,ih]

theorem copies (b : Bool) (r : ℕ) :
    chars (r := r) (fun _ => b) = List.replicate r b := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [chars,List.replicate_succ]
    exact congrArg (b :: ·) ih

def chance (x y : Word r) := ∏ i, prob (9/10) (xor (x i) (y i))

theorem bit (b : Bool) (f : Bool → ℝ) :
    ∑ a, prob (9/10) (xor b a) * f a = (19*f b + f (!b))/20 := by
  cases b <;> simp [prob] <;> ring

theorem weighted (x : Word r) (f : List Bool → ℝ) :
    ∑ y, chance x y * f (chars y) = faces (chars x) f / 20^r := by
  induction r generalizing f with
  | zero => simp [chance,chars,faces,Word]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
      Fintype.sum_prod_type,sum_comm]
    have split (y : Word n) (a : Bool) :
        chance x (Fin.cons a y) * f (chars (Fin.cons a y)) =
          prob (9/10) (xor (x 0) a) * (chance (Fin.tail x) y * f (a :: chars y)) := by
      simp [chance,Fin.prod_univ_succ,chars,Fin.tail_def,mul_assoc]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,split,bit]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [chars,faces,pow_succ,mul_inv,← mul_assoc]
    simp only [div_eq_mul_inv] at ih
    rw [← ih]
    congr 1
    apply sum_congr rfl
    intro y _
    ring_nf

/-- Test both noisy rows jointly. The test need not be a function of
    their counts and may depend on the order of all the digits. -/
theorem pair (x z : Word r) (f : List Bool → List Bool → ℝ) :
    (∑ y, ∑ w, chance x y * chance z w * f (chars y) (chars w)) =
      faces (chars x) (fun a => faces (chars z) (f a)) / 20^(r+r) := by
  simp only [mul_assoc, ← mul_sum, weighted z]
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [weighted x (fun a => faces (chars z) (f a)), pow_add]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

theorem refresh (x : Word 15) (b : Bool) (f : AgeKernel.Readout) :
    (∑ y, ∑ w, chance x y * chance (r := 15) (fun _ => b) w *
      f (chars w) (AgeTable.joint (ones (chars w)) (ones (chars y)))) =
        AgeKernel.refresh f (chars x) b.toNat := by
  rw [pair x (fun _ => b) (fun a d => f d (AgeTable.joint (ones d) (ones a))),copies]
  cases b <;> rfl

/-- Retain the old row until the second vote. Each draw makes one
    fresh, independent error decision for every wire of both rows. -/
abbrev Test := Word 15 → Bool → ℝ

def again (f : Test) (x : Word 15) (b : Bool) :=
  ∑ y, ∑ w, chance x y * chance (r := 15) (fun _ => b) w *
    f w (AgeTable.joint (ones (chars w)) (ones (chars y)) == 1)

def walk (b : Bool) : ℕ → Test → ℝ
  | 0 => fun f => ∑ y, chance (r := 15) (fun _ => b) y *
        f y (AgeTable.first (ones (chars y)) == 1)
  | n+1 => fun f => walk b n (again f)

def observe (f : AgeKernel.Readout) : Test := fun x b => f (chars x) b.toNat

theorem run (b : Bool) (n : ℕ) (f : AgeKernel.Readout) :
    walk b n (observe f) = AgeKernel.experiment b.toNat n f := by
  induction n generalizing f with
  | zero =>
    have a (i : ℕ) : (AgeTable.first i == 1).toNat = AgeTable.first i := by
      unfold AgeTable.first; split <;> rfl
    simp only [walk,observe,a,AgeKernel.experiment]
    rw [weighted (r := 15) (fun _ => b) (fun z => f z (AgeTable.first (ones z))),copies]
    cases b <;> rfl
  | succ n ih =>
    have a (i j : ℕ) : (AgeTable.joint i j == 1).toNat = AgeTable.joint i j := by
      unfold AgeTable.joint; split <;> rfl
    change walk b n (again (observe f)) = AgeKernel.experiment b.toNat n (AgeKernel.refresh f)
    rw [← ih]
    apply congrArg (walk b n)
    funext x u
    simp only [again,observe,a]
    exact refresh x u f

theorem long_read : 11/1000 <
    walk true 32000000000 (observe AgeKernel.read) -
    walk false 32000000000 (observe AgeKernel.read) := by
  rw [run,run]
  exact AgeKernel.long_read

#print axioms length
#print axioms copies
#print axioms bit
#print axioms weighted
#print axioms pair
#print axioms refresh
#print axioms run
#print axioms long_read
end ScoreFaces
