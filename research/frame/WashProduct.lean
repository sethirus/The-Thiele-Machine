import WashSite

/- An ordered product, starting with no wires. Each new contribution
   commutes with the entire previous product. -/
noncomputable section
open Matrix WashSite ShiftedGain BlockEnergy
open scoped ComplexOrder MatrixOrder
namespace WashProduct
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def extend (N : ℝ → Mat → Mat) (D : Mat → Mat) (q : ℝ) (X : Mat) :=
  wash D q (N q X)

inductive Product : (Mat → Mat) → (ℝ → Mat → Mat) → Prop where
  | empty : Product (fun _ => 0) (fun _ X => X)
  | append {L N D} : Product L N → Site D → (∀ q X, D (N q X) = N q (D X)) →
      Product (fun X => L X + D X) (extend N D)


omit [Fintype n] [DecidableEq n] in
lemma add {F G : Mat → Mat} (a : Lin F) (b : Lin G) : Lin (fun X => F X + G X) := by
  constructor
  · intro X Y
    rw [a.sum,b.sum]
    abel
  · intro q X
    rw [a.scale,b.scale,smul_add]

lemma laws {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N) : Lin L ∧ ∀ q, Lin (N q) := by
  induction h with
  | empty => exact ⟨⟨by simp, by simp⟩, fun _ => ⟨by simp, by simp⟩⟩
  | @append L N D _ hd _ ih =>
    have l := linear hd.kind
    refine ⟨add ih.1 l, fun q => add (ih.2 q) ?_⟩
    constructor
    · intro X Y
      simp only [(ih.2 q).sum, l.sum, smul_add]
    · intro r X
      simp only [(ih.2 q).scale, l.scale]
      rw [smul_comm]

theorem strict {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N) {X : Mat} (p : X.PosDef) {q : ℝ}
    (a : 0 < q) (b : q ≤ 1) : (N q X).PosDef := by
  induction h with
  | empty => exact p
  | append _ hd _ i => exact WashSite.strict hd i a b

theorem init {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N) (X : Mat) : N 1 X = X := by
  induction h with
  | empty => rfl
  | append _ _ _ i => simp [extend, wash, i]

theorem compose {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N) (q r : ℝ) (X : Mat) :
    N q (N r X) = N (q*r) X := by
  induction h with
  | empty => rfl
  | @append L N D p hd c i =>
    have e (Y : Mat) : N q (wash D r Y) = wash D r (N q Y) := by
      simp only [wash, ((laws p).2 q).sum, ((laws p).2 q).scale, c]
    rw [extend, extend, extend, e, i, twice hd]

theorem symmetric {L : Mat → Mat} {N : ℝ → Mat → Mat} (h : Product L N) (q : ℝ) (X Y : Mat) :
    pair (N q X) Y = pair X (N q Y) := by
  induction h generalizing Y with
  | empty => rfl
  | @append L N D p hd c i =>
    have ww (A : Mat) : pair (wash D q A) Y = pair A (wash D q Y) := by
      rw [wash, wash, swap, plus, scale, swap Y A, swap Y, WashSite.symmetric hd.kind,
        plus, scale]
    rw [extend, extend, ww, i]
    have l := (laws p).2 q
    rw [wash, wash, l.sum, l.scale, c]

end WashProduct
#print axioms WashProduct.laws
#print axioms WashProduct.strict
#print axioms WashProduct.init
#print axioms WashProduct.compose
#print axioms WashProduct.symmetric
