import AgeRate

/- Execute the actual reversible basis gate, including the first pulse,
   the common suffix and the final test. No assumption on the old rows.
   Noise on the discarded wires cannot affect the next memory state. -/
noncomputable section
open AgeRisk AgeRead
namespace AgeWires
variable {r L : ℕ}

inductive Control where
  | store (b : Bool)
  | warm
  | keep

abbrev Room (r : ℕ) := Word r × Word r
abbrev Whole (r : ℕ) := Control × Word r × Room r

def flip (b : Bool) (z : Word r) : Word r := fun i => xor (z i) b
def action (q : ℝ) (c : Control) (x y : Word r) :=
  match c with
  | .store b => b
  | .warm => first q x
  | .keep => joint q x y

theorem reversible (q : ℝ) (r : ℕ) :
    (∀ s : Whole r, Ages.back (action q) flip (Ages.gate (action q) flip s) = s) ∧
    (∀ s : Whole r, Ages.gate (action q) flip (Ages.back (action q) flip s) = s) := by
  apply Ages.permutation
  intro b z
  funext j
  simp [flip]

def tick (q : ℝ) (c : Control) (a d : Draw r) (xy : Room r) : Room r :=
  let out := Ages.gate (action q) flip (c, fun _ => false, xy)
  (fun i => xor (out.2.2.1 i) (a i).1, older d out.2.2.2)

theorem rows (q : ℝ) (c : Control) (a d : Draw r) (xy : Room r) :
    tick q c a d xy = (fresh a (action q c xy.1 xy.2), older d xy.1) := by
  simp [tick,Ages.gate,flip]
  rfl

/- At time zero the mask on the row that will never vote is arbitrary. -/
def run (q : ℝ) (w : Roll r L) (b : Bool) (old : Room r) (unused : Draw r) :
    ℕ → Room r
  | 0 => tick q (.store b) (get w 0) unused old
  | i+1 => tick q (if i = 0 then .warm else .keep) (get w (i+1)) (get w i)
      (run q w b old unused i)

def voteAt (q : ℝ) (w : Roll r L) (b : Bool) :=
  Ages.actual b (fun i => fresh (get w i)) (fun i => older (get w i))
    (first q) (joint q)

theorem trace (q : ℝ) (w : Roll r L) (b : Bool) (old : Room r)
    (unused : Draw r) (i : ℕ) :
    run q w b old unused (i+1) =
    (fresh (get w (i+1)) (voteAt q w b (i+1)),
     older (get w i) (fresh (get w i) (voteAt q w b i))) := by
  induction i with
  | zero => simp [run,rows,action,voteAt,Ages.actual]
  | succ i ih =>
    rw [run,rows,ih]
    simp [action,voteAt,Ages.actual]

def result (q : ℝ) (w : Roll r L) (b : Bool) (old : Room r) (unused : Draw r) :=
  let t := run q w b old unused L
  joint q t.1 t.2

theorem observe (q : ℝ) (w : Roll r L) (b : Bool) (old : Room r)
    (unused : Draw r) (pos : 0 < L) :
    result q w b old unused = read q b w := by
  cases L with
  | zero => omega
  | succ i =>
    unfold result
    rw [trace]
    rfl

def chance (q : ℝ) (r L : ℕ) (b : Bool) (old : Room r) (unused : Draw r) :=
  ∑ w : Roll r L, law q w * (if result q w b old unused = true then (1:ℝ) else 0)

theorem distinguish {q eps : ℝ} (lo : 0 < q) (hi : q < 1) (low : 0 < eps)
    (cap : eps < 1) (r L : ℕ) (pos : 0 < L)
    (old₁ old₀ : Room r) (extra₁ extra₀ : Draw r)
    (wide : Real.log (4/(1-eps)) < r * AgeRate.alpha q)
    (within : (L:ℝ) ≤ ((1-eps)/4) * Real.exp (r*(AgeRate.alpha q + AgeRate.alpha (q^2)))) :
    eps < chance q r L true old₁ extra₁ - chance q r L false old₀ extra₀ := by
  have e (b : Bool) (z : Room r) (a : Draw r) : chance q r L b z a = yes q r L b := by
    unfold chance yes
    apply Finset.sum_congr rfl
    intro w _
    rw [observe q w b z a pos]
  rw [e,e]
  exact AgeRate.suffix lo hi low cap r L wide within

def likelihood (q : ℝ) (x : Word r) (b : Bool) :=
  ∏ i, prob q (xor b (x i))

theorem constant {q : ℝ} (lo : 0 < q) (hi : q < 1) (x : Word r) (b : Bool) :
    price q x b * likelihood q x b = (root q / 2)^r := by
  unfold price likelihood
  rw [← Finset.prod_mul_distrib]
  trans ∏ _ : Fin r, root q/2
  · apply Finset.prod_congr rfl
    intro i _
    have h := prob_pos lo hi (xor b (x i))
    unfold ratio
    field_simp
  simp [div_pow]

theorem rule {q : ℝ} (lo : 0 < q) (hi : q < 1) (x y : Word r) :
    joint q x y = true ↔
      likelihood q x false * likelihood (q^2) y false <
      likelihood q x true * likelihood (q^2) y true := by
  have l : 0 < q^2 := by positivity
  have u : q^2 < 1 := by nlinarith
  let P (b : Bool) := price q x b * price (q^2) y b
  let F (b : Bool) := likelihood q x b * likelihood (q^2) y b
  have p (b : Bool) : 0 < P b :=
    mul_pos (AgeRisk.positive lo hi x b) (AgeRisk.positive l u y b)
  have f (b : Bool) : 0 < F b :=
    mul_pos (Finset.prod_pos fun i _ => prob_pos lo hi (xor b (x i)))
      (Finset.prod_pos fun i _ => prob_pos l u (xor b (y i)))
  have c (b : Bool) : P b * F b = (root q / 2)^r * (root (q^2)/2)^r := by
    unfold P F
    rw [mul_mul_mul_comm,constant lo hi,constant l u]
  unfold joint select
  rw [decide_eq_true_eq]
  change P true < P false ↔ F false < F true
  rw [← mul_lt_mul_iff_left₀ (f true), c true, ← c false, mul_lt_mul_iff_right₀ (p false)]

#print axioms constant
#print axioms rule
#print axioms reversible
#print axioms rows
#print axioms trace
#print axioms observe
#print axioms distinguish
end AgeWires
