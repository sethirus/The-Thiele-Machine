import Majority
import ThieleBook.SealedMemory

/- Work in coordinates. The untouched reference may have any number of
   labels. For each fixed error pattern its amplitudes factor through
   a single note independent of the logical input. -/
noncomputable section
open Majority Finset
namespace Vote
variable {l : ℕ}
abbrev Wire (l : ℕ) := Fin l → Bool

def sign (s : Word l) (i : Fin l) (b : Bool) : ℝ :=
  if i ∈ s ∧ b then -1 else 1

def column (s : Word l) (x : Wire l) : ℝ :=
  ∏ i, sign s i (x i) / Real.sqrt 2

theorem orthogonal (s t : Word l) :
    (∑ x : Wire l, column s x * column t x) = if s = t then 1 else 0 := by
  let f (i : Fin l) (b : Bool) :=
    sign s i b / Real.sqrt 2 * (sign t i b / Real.sqrt 2)
  have loc (i : Fin l) : ∑ b, f i b = if (i ∈ s ↔ i ∈ t) then 1 else 0 := by
    have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;>
      norm_num [f, sign, a, b, div_mul_div_comm, h]
  simp only [column, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin l => Bool) f]
  simp_rw [loc]
  split
  · next e => simp [e]
  · next e =>
      have : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
        by_contra! h
        exact e (Finset.ext h)
      obtain ⟨i, hi⟩ := this
      exact prod_eq_zero (mem_univ i) (if_neg hi)

def phase (s : Word l) (x : Wire l) := ∏ i, sign s i (x i)

theorem exchange (s : Word l) (x : Wire l) (b : Bool) :
    phase s x * column (if b then univ else ∅) x =
      column (if b then sᶜ else s) x := by
  unfold phase column
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  cases b <;> cases h : x i <;> by_cases a : i ∈ s <;> simp [sign, a, div_eq_mul_inv]

def recover (odd : Odd l) (v : Wire l → ℂ) (z : Bool × Note l) :=
  ∑ x, (column ((Majority.pairing odd).symm z) x : ℂ) * v x

theorem read (odd : Odd l) (t : Word l) (z : Bool × Note l) :
    recover odd (fun x => (column t x : ℂ)) z = if z = vote odd t then 1 else 0 := by
  have h : (Majority.pairing odd).symm z = t ↔ z = vote odd t :=
    (Majority.pairing odd).symm_apply_eq
  unfold recover
  have eq := congrArg Complex.ofReal (orthogonal ((Majority.pairing odd).symm z) t)
  simpa [h, apply_ite Complex.ofReal] using eq

theorem coherent {R : Type*} (odd : Odd l) (s : Word l) (a : R → Bool → ℂ)
    (r : R) (v : Bool) (m : Note l) :
    recover odd (fun x => (phase s x : ℂ) *
      (a r false * column ∅ x + a r true * column univ x)) (v,m) =
      if m = (vote odd s).2 then a r (decide (v ≠ (vote odd s).1)) else 0 := by
  have lin (x : Wire l) :
      (phase s x : ℂ) * (a r false * column ∅ x + a r true * column univ x) =
        a r false * column s x + a r true * column sᶜ x := by
    have p := congrArg Complex.ofReal (exchange s x false)
    have q := congrArg Complex.ofReal (exchange s x true)
    simp at p q
    rw [← p, ← q]
    ring
  simp_rw [lin]
  have e (u w : Wire l → ℂ) (z : Bool × Note l) :
      recover odd (fun x => a r false * u x + a r true * w x) z =
      a r false * recover odd u z + a r true * recover odd w z := by
    simp only [recover, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  rw [e, read, read, paired]
  cases h : (vote odd s).1 <;> cases v <;> simp [Prod.ext_iff, h]

theorem wrong (odd : Odd l) (s : Word l) :
    (vote odd s).1 = true ↔ l < 2*s.card := by
  obtain ⟨k, e⟩ := odd
  unfold vote
  split
  · simp; omega
  · simp; omega

theorem probability (odd : Odd l) (p : ℝ) :
    (∑ s ∈ (univ : Word l).powerset, if (vote odd s).1 then weight p s else 0) =
      failure p l := by
  unfold Majority.failure
  simp only [sum_filter, wrong]

theorem factors (s : Word l) (x : Wire l) :
    phase s x = ∏ i ∈ s, (if x i then (-1:ℝ) else 1) := by
  unfold phase
  rw [← prod_subset (subset_univ s) (show ∀ i ∈ univ, i ∉ s → sign s i (x i) = 1 from
    fun i _ h => by simp [sign, h])]
  exact prod_congr rfl fun i h => by simp [sign, h]

/-- The ensemble of fixed sign patterns has the independent dephasing
    multiplier on each pair of ordinary coordinates. -/
theorem mixture (p : ℝ) (x y : Wire l) :
    (∑ s ∈ (univ : Word l).powerset, weight p s * phase s x * phase s y) =
    ∏ i, if x i = y i then 1 else 1-2*p := by
  let f (i : Fin l) := p * (if x i then (-1:ℝ) else 1) * (if y i then (-1:ℝ) else 1)
  have localEq (i : Fin l) : (if x i = y i then 1 else 1-2*p) = f i + (1-p) := by
    unfold f
    cases x i <;> cases y i <;> simp <;> ring
  simp_rw [localEq]
  rw [prod_add f (fun _ => 1-p)]
  apply sum_congr rfl
  intro s _
  simp only [f, weight, factors, prod_mul_distrib, prod_const, Fintype.card_fin,
    ← compl_eq_univ_sdiff, card_compl]
  ring

open QuantumMemory SealedMemory in
/-- Connect the fixed patterns to the actual joint tick of 91b, including
    every off-diagonal reference entry. -/
theorem layer {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (p : Prob) (ρ : MState (R × Wire l)) (x y : R × Wire l) :
    (((CPTPMap.id (dIn := R)).prod (boxNoise p (List.finRange l))) ρ).m x y =
      ((∑ s ∈ (univ : Word l).powerset, weight p s * phase s x.2 * phase s y.2 : ℝ) : ℂ) *
        ρ.m x y := by
  rw [joint_noise, mixture]
  let f (i : Fin l) := if x.2 i = y.2 i then (1:ℝ) else 1-2*(p:ℝ)
  have h (t : List (Fin l)) (ht : t.Nodup) :
      (TickBudget.noisy (noise p) t ρ).m x y = ((∏ i ∈ t.toFinset, f i : ℝ) : ℂ) * ρ.m x y := by
    induction t with
    | nil => simp [TickBudget.noisy]
    | cons i t ih =>
      obtain ⟨h1,h2⟩ := List.nodup_cons.mp ht
      rw [TickBudget.noisy, noise, phase_entries, ih h2, List.toFinset_cons,
        prod_insert (mt List.mem_toFinset.mp h1), Complex.ofReal_mul, mul_assoc]
      simp [f, apply_ite Complex.ofReal]
  have full : (List.finRange l).toFinset = univ := by ext; simp
  have e := h (List.finRange l) (List.nodup_finRange l)
  rw [full] at e
  exact e

#print axioms layer

#print axioms mixture
#print axioms orthogonal
#print axioms exchange
#print axioms read
#print axioms coherent
#print axioms wrong
#print axioms probability
end Vote
