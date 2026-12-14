import TwoSides
import Parity

/- Scores on a collection of paths. The path weights are unnormalized.
   Only a fixed physical decoder sees the memory, never the path. -/
noncomputable section
open scoped MatrixMap
open Finset Majority PairTest SealedMemory MaskRound TwoSides
namespace OddClock
set_option maxRecDepth 4096
abbrev Reader (n : ℕ) := CPTPMap (Wire n) Safe
abbrev Gate (n : ℕ) := CPTPMap (Wire n) (Wire n)
abbrev Scores (n : ℕ) := Reader n → ℝ
variable {n : ℕ} {F G : Scores n} {c d : ℝ}

inductive Mix (n : ℕ) : Scores n → ℝ → Prop
  | start (x : MState (WidthTest.Space n)) : Mix n (fun D => Round.score D x) 1
  | empty : Mix n (fun _ => 0) 0
  | add {f g : Scores n} {a b : ℝ} : Mix n f a → Mix n g b →
      Mix n (fun D => f D + g D) (a+b)
  | scale {f : Scores n} {a r : ℝ} : Mix n f a → 0 ≤ r → Mix n (fun D => r*f D) (r*a)

theorem cap (h : Mix n F c) (D : Reader n) : 0 ≤ F D ∧ F D ≤ c := by
  induction h with
  | start x => exact ((QuantumMemory.targetRead (pairs Safe)).measure
      (((CPTPMap.id (dIn := Safe)).prod D) x) true).2
  | empty => simp
  | add _ _ a b => exact ⟨add_nonneg a.1 b.1,add_le_add a.2 b.2⟩
  | scale _ p a => exact ⟨mul_nonneg p a.1,mul_le_mul_of_nonneg_left a.2 p⟩

theorem move (h : Mix n F c) (V : Gate n) : Mix n (fun D => F (D ∘ₘ V)) c := by
  induction h with
  | start x =>
    have e (D : Reader n) : Round.score (D ∘ₘ V) x =
        Round.score D (((CPTPMap.id (dIn := Safe)).prod V) x) := by
      rw [Round.score,Round.score,SealedMemory.prod_comp,CPTPMap.compose_eq]
    simp_rw [e]
    exact Mix.start _
  | empty => exact Mix.empty
  | add _ _ a b => exact Mix.add a b
  | scale _ p a => exact Mix.scale a p

theorem fair (h : Mix n F c) (D : Reader n) :
    ∑ m : Word n, weight (1/2) m * F (D ∘ₘ flip m) ≤ c/2 := by
  induction h with
  | start x =>
    have a := washed x D
    rw [total] at a
    simpa only [show (Mask.fair:ℝ)=1/2 from rfl, MaskRound.get,Round.score,
      SealedMemory.prod_comp,CPTPMap.compose_eq] using a
  | empty => simp
  | add _ _ a b =>
    simp only [mul_add,sum_add_distrib,add_div]
    exact add_le_add a b
  | scale _ p a =>
    simp only [mul_left_comm (weight _ _),← mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left a p

def part (p : ℝ) (V : Gate n) (s : Finset (Word n)) (f : Scores n) : Scores n :=
  fun D => ∑ m ∈ s, weight p m * f ((D ∘ₘ V) ∘ₘ flip m)

theorem part_mix (h : Mix n F c) {p : ℝ} (hp : 0 < p) (lt : p < 1/2)
    (V : Gate n) (s : Finset (Word n)) :
    Mix n (part p V s F) ((∑ m ∈ s, weight p m)*c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [part] using (Mix.empty (n:=n))
  | @insert m s hm ih =>
    unfold part
    simp only [sum_insert hm,add_mul]
    exact Mix.add (Mix.scale (move (move h (flip m)) V) (pos hp lt m)) ih

#print axioms cap
#print axioms move
#print axioms fair
#print axioms part_mix
end OddClock
noncomputable section
open scoped MatrixMap
open Finset Majority PairTest SealedMemory MaskRound TwoSides
namespace OddClock
set_option maxRecDepth 4096
variable {n : ℕ} {p : Prob} {F G : Scores n} {c d : ℝ}

def target (q : ℝ) (t : ℕ) := (1+(1-2*q)^t)/2

theorem leak (odd : Odd n) (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2)
    (f : Mix n F c) (g : Mix n G d) (k : ℝ) (hk : 0 ≤ k)
    (bound : ∀ D, G D ≤ k*(c-F D)) (V : Gate n) (D : Reader n) :
    part p V (good n) G D + part p V (bad n) F D ≤
      (k+odds p)*(((1-Majority.failure p n)*c + Majority.failure p n*d) -
        (part p V (good n) F D + part p V (bad n) G D)) := by
  let R := fun m => (D ∘ₘ V) ∘ₘ flip m
  have a : part p V (good n) G D ≤ k * ∑ m ∈ good n, weight p m * (c-F (R m)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro m _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bound _) (pos hp lt m)
  have b := TwoSides.line odd hp lt (fun m => F (R m))
    (fun m => cap f (R m)) (OddClock.fair f (D ∘ₘ V))
  have u : part p V (bad n) G D ≤ Majority.failure p n*d := by
    have z := (cap (part_mix g hp lt V (bad n)) D).2
    rwa [red] at z
  have ho : 0 ≤ odds p := div_nonneg hp.le (by linarith)
  refine (add_le_add a b).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hk ho)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,green]
  change _ - part p V (good n) F D ≤ _
  linarith

theorem step (x : MState (WidthTest.Space n)) (V : Gate n) (D : Reader n)
    (eq : ∀ A, Round.score A x = F A + G A) :
    Round.score D (((CPTPMap.id (dIn := Safe)).prod V)
      (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x)) =
    (part p V (good n) F D + part p V (bad n) G D) +
    (part p V (good n) G D + part p V (bad n) F D) := by
  have a := MaskRound.total x (D ∘ₘ V) p
  have e (m : Word n) : MaskRound.get x (D ∘ₘ V) (flip m) =
      F ((D ∘ₘ V) ∘ₘ flip m) + G ((D ∘ₘ V) ∘ₘ flip m) := by
    rw [← eq,MaskRound.get,Round.score,Round.score,← CPTPMap.compose_eq,← SealedMemory.prod_comp]
  simp_rw [e,mul_add,sum_add_distrib] at a
  rw [MaskRound.get,Round.score,SealedMemory.prod_comp,CPTPMap.compose_eq] at a
  rw [Round.score,a,← TwoSides.split (fun m => weight p m * F ((D ∘ₘ V) ∘ₘ flip m)),← TwoSides.split (fun m => weight p m * G ((D ∘ₘ V) ∘ₘ flip m))]
  unfold OddClock.part
  ring

theorem paths (odd : Odd n) (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2)
    (x : MState (WidthTest.Space n)) (Φ : ℕ → Gate n) (t : ℕ) :
    let c := target (Majority.failure p n) t
    ∃ F G : Scores n, Mix n F c ∧ Mix n G (1-c) ∧
      (∀ A, Round.score A (run p Φ x t) = F A + G A) ∧
      ∀ A, G A ≤ (t:ℝ)*odds p * (c-F A) := by
  induction t with
  | zero =>
    refine ⟨fun D => Round.score D x,fun _ => 0,?_,?_,?_,?_⟩
    · simpa [target] using Mix.start x
    · simpa [target] using (Mix.empty (n:=n))
    · intro A; simp [run]
    · intro A; simp
  | succ t ih =>
    obtain ⟨F,G,f,g,eq,b⟩ := ih
    let V := Φ t
    let q := Majority.failure p n
    let c := target q t
    have y : (1-q)*c+q*(1-c) = target q (t+1) := by
      unfold c target; rw [pow_succ]; ring
    have z : (1-q)*(1-c)+q*c = 1-target q (t+1) := by linarith
    refine ⟨fun D => part p V (good n) F D + part p V (bad n) G D,
      fun D => part p V (good n) G D + part p V (bad n) F D,?_,?_,?_,?_⟩
    · have h := Mix.add (part_mix f hp lt V (good n)) (part_mix g hp lt V (bad n))
      rw [green,red,y] at h
      exact h
    · have h := Mix.add (part_mix g hp lt V (good n)) (part_mix f hp lt V (bad n))
      rw [green,red,z] at h
      exact h
    · intro A
      rw [run_succ,noisyRun,← joint_noise]
      exact step (p:=p) _ V A eq
    · intro A
      have ho : 0 ≤ odds p := div_nonneg hp.le (by linarith)
      have h := leak odd hp lt f g _ (mul_nonneg (Nat.cast_nonneg _) ho) b V A
      rw [y] at h
      simpa only [Nat.cast_succ,add_mul,one_mul] using h

#print axioms leak
#print axioms step
#print axioms paths
theorem ceiling (odd : Odd n) (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2)
    (t : ℕ) (time : (t:ℝ)*p ≤ 1-p) (x : MState (WidthTest.Space n))
    (Φ : ℕ → Gate n) (D : Reader n) :
    PairTest.readout p Φ x D t ≤ target (Majority.failure p n) t := by
  obtain ⟨F,G,f,_,h,b⟩ := paths odd hp lt x Φ t
  have l : (t:ℝ)*odds p ≤ 1 := by
    rw [odds,← mul_div_assoc,div_le_one (by linarith : 0 < 1-(p:ℝ))]
    exact time
  change Round.score D (run p Φ x t) ≤ _
  rw [h]
  linarith [b D,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (cap f D).2)]

theorem exact_time (odd : Odd n) (hp : 0 < (p:ℝ)) (lt : (p:ℝ) < 1/2)
    (u : ℕ) (time : ((u+1:ℕ):ℝ)*p ≤ 1-p) :
    let result := target (Majority.failure p n) (u+1)
    RefillRun.can p n (u*(n-1)) (u+1) result ∧
      ∀ (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → Gate n) (D : Reader n),
        PairTest.readout p Φ (Joined.start enc) D (u+1) ≤ result := by
  have a : 0 ≤ Majority.failure p n := by
    rw [← red]
    exact sum_nonneg (fun i _ => pos hp lt i)
  have b : Majority.failure p n ≤ 1 := by
    have v : 0 ≤ ∑ i ∈ good n, weight p i := sum_nonneg (fun i _ => pos hp lt i)
    rw [green] at v
    linarith
  exact ⟨Parity.protocol odd p u a b,fun enc Φ D =>
    ceiling odd hp lt _ time (Joined.start enc) Φ D⟩

#print axioms ceiling
#print axioms exact_time
end OddClock
