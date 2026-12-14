import PinchOrder

/- Each matching pair of coordinates is a two-dimensional invariant
   subspace. Work with the inclusion, without choosing eigenvectors. -/
noncomputable section
open Matrix AxesGain SignGain CornerGain CrossGain
open scoped ComplexOrder MatrixOrder
namespace SliceGain
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ
local notation "Small" => Matrix Bool Bool ℂ

def loc (i : n) (b : Bool) : n ⊕ n := if b then Sum.inr i else Sum.inl i

def incl (i : n) : Matrix (n ⊕ n) Bool ℂ :=
  Matrix.of fun j b => if j = loc i b then 1 else 0

lemma read (X : Big) (i : n) (j : n ⊕ n) (b : Bool) :
    (X * incl i) j b = X j (loc i b) := by
  simp [Matrix.mul_apply, incl]

omit [Fintype n] in
lemma write (Y : Small) (i j : n) (a b : Bool) :
    (incl i * Y) (loc j a) b = if j = i then Y a b else 0 := by
  cases a <;> simp [Matrix.mul_apply, incl, loc]

lemma orth (i : n) : (incl i)ᴴ * incl i = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, incl, loc]

theorem pd {X : Big} {Y : Small} (hx : X.PosDef) (i : n) (e : X * incl i = incl i * Y) :
    Y.PosDef := by
  have l : Function.LeftInverse (incl i)ᴴ.mulVec (incl i).mulVec := by
    intro x
    rw [mulVec_mulVec, orth, one_mulVec]
  have h := hx.conjTranspose_mul_mul_same l.injective
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, orth, Matrix.one_mul] at h
  exact h

theorem split {X : Big} (hx : X.PosDef) (Y : n → Small)
    (e : ∀ i, X * incl i = incl i * Y i) :
    G hx = ∑ i, G (pd hx i (e i)) := by
  have d : ∀ i a, applyFn hx TaylorGain.g (loc i a) (loc i a) =
      applyFn (pd hx i (e i)) TaylorGain.g a a := by
    intro i a
    have h := TransportGain.intertwine hx (pd hx i (e i)) (incl i) (e i) TaylorGain.g
    rw [← read (applyFn hx TaylorGain.g) i (loc i a) a, h, write, if_pos rfl]
  have u := fun i => d i true
  have v := fun i => d i false
  simp only [loc, Bool.false_eq_true, if_false, if_true] at u v
  simp only [G, trace, diag_apply, Fintype.sum_sum_type, Fintype.sum_bool, Complex.re_sum,
    Complex.add_re, u, v, Finset.sum_add_distrib, add_comm]

def block (a b c d : n → ℂ) :=
  both (diagonal a) (diagonal b) + ends (diagonal c) (diagonal d)

def tile (a b c d : ℂ) : Small :=
  Matrix.of fun i j => if i then (if j then b else d) else (if j then c else a)

theorem isolate (a b c d : n → ℂ) (i : n) :
    block a b c d * incl i = incl i * tile (a i) (b i) (c i) (d i) := by
  ext j z
  rw [read]
  cases j with
  | inl j =>
    rw [show Sum.inl j = loc j false from rfl, write]
    cases z <;> by_cases h : j = i <;>
      simp [block, both, ends, fromBlocks, tile, loc, h]
  | inr j =>
    rw [show Sum.inr j = loc j true from rfl, write]
    cases z <;> by_cases h : j = i <;>
      simp [block, both, ends, fromBlocks, tile, loc, h]

theorem parts (a b c d : n → ℂ)
    (h : (block a b 0 0).PosDef) (k : (block a b c d).PosDef) :
    G k - G h = ∑ i,
      (G (pd k i (isolate a b c d i)) - G (pd h i (isolate a b 0 0 i))) := by
  rw [split k _ (isolate a b c d), split h _ (isolate a b 0 0), Finset.sum_sub_distrib]

/- Compare the original large gain directly with the sum for the
   paired coordinates. No simultaneous diagonalization of A and B. -/
theorem reduction {A B : Matrix n n ℂ} (c d : n → ℂ)
    (h : (both A B).PosDef) (v : (both A B + ends (diagonal c) (diagonal d)).PosDef) :
    ∃ (p : ∀ i, (tile (A i i) (B i i) 0 0).PosDef)
      (q : ∀ i, (tile (A i i) (B i i) (c i) (d i)).PosDef),
      G v - G h ≤ ∑ i, (G (q i) - G (p i)) := by
  obtain ⟨base, top, le⟩ := PinchOrder.pinching c d h v
  let a := fun i => A i i
  let b := fun i => B i i
  have zero : both (diagonal a) (diagonal b) = block a b 0 0 := by
    simp [block, ends]
  have decomp : ∀ X : Big, X = block a b 0 0 → ∀ hx : X.PosDef,
      ∃ p : ∀ i, (tile (a i) (b i) 0 0).PosDef, G hx = ∑ i, G (p i) := by
    rintro X rfl hx
    exact ⟨fun i => pd hx i (isolate a b 0 0 i), split hx _ (isolate a b 0 0)⟩
  obtain ⟨p, ep⟩ := decomp _ zero base
  refine ⟨p, fun i => pd top i (isolate a b c d i), ?_⟩
  rw [Finset.sum_sub_distrib, ← ep, ← split top _ (isolate a b c d)]
  exact le

#print axioms orth
#print axioms pd
#print axioms split
#print axioms isolate
#print axioms parts
#print axioms reduction
end SliceGain
