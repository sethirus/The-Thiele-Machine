import PinchGain

/- Repeated midpoint comparisons realize the full sign average. -/
noncomputable section
open Matrix AxesGain CornerGain SignGain PinchGain
open scoped ComplexOrder MatrixOrder
namespace PinchOrder
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

lemma midpoint (A B : Mat) (s : Finset n) (k : n) :
    (1/2 : ℝ) • both (mask s A) (mask s B) +
    (1/2 : ℝ) • both (turn k (mask s A)) (turn k (mask s B)) =
    both (mask (insert k s) A) (mask (insert k s) B) := by
  simp only [both, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, average]

theorem step {A B : Mat} (c d : n → ℂ) (s : Finset n) (k : n)
    (h : (both (mask s A) (mask s B)).PosDef)
    (v : (both (mask s A) (mask s B) + ends (diagonal c) (diagonal d)).PosDef) :
    ∃ (h' : (both (mask (insert k s) A) (mask (insert k s) B)).PosDef)
      (v' : (both (mask (insert k s) A) (mask (insert k s) B) +
        ends (diagonal c) (diagonal d)).PosDef), G v - G h ≤ G v' - G h' := by
  have e := move k (mask s A) (mask s B)
  have f := congrArg (fun M => M + ends (diagonal c) (diagonal d)) e
  dsimp only at f
  rw [← fixed k c d] at f
  rw [← map_add, fixed k c d] at f
  have h2 := TransportGain.positive (U k) h
  have v2 := TransportGain.positive (U k) v
  rw [e] at h2
  rw [f] at v2
  have half : (0:ℝ) ≤ 1/2 := by norm_num
  have one : (1/2:ℝ) + 1/2 = 1 := by norm_num
  have eq := concavity (diagonal c) (diagonal d) h v h2 v2 half half one
  rw [TransportGain.same _ v v2 f, TransportGain.same _ h h2 e,
    ← add_mul, one, one_mul] at eq
  have lift : ∀ X Y : Big, ∀ (hx : X.PosDef) (hy : Y.PosDef), G v - G h ≤ G hy - G hx →
      ∀ P Q : Big, X = P → Y = Q →
        ∃ (hp : P.PosDef) (hq : Q.PosDef), G v - G h ≤ G hq - G hp := by
    rintro X Y hx hy b _ _ rfl rfl
    exact ⟨hx, hy, b⟩
  refine lift _ _ _ _ eq _ _ (midpoint A B s k) ?_
  rw [smul_add, smul_add, add_add_add_comm, midpoint, ← add_smul, one, one_smul]

theorem remove {A B : Mat} (c d : n → ℂ)
    (h : (both A B).PosDef) (v : (both A B + ends (diagonal c) (diagonal d)).PosDef)
    (s : Finset n) : ∃ (h' : (both (mask s A) (mask s B)).PosDef)
      (v' : (both (mask s A) (mask s B) + ends (diagonal c) (diagonal d)).PosDef),
      G v - G h ≤ G v' - G h' := by
  induction s using Finset.induction_on with
  | empty =>
    rw [empty, empty]
    exact ⟨h, v, le_rfl⟩
  | @insert k s _ ih =>
    obtain ⟨h',v',prev⟩ := ih
    obtain ⟨p,q,next⟩ := step c d s k h' v'
    exact ⟨p, q, prev.trans next⟩

theorem pinching {A B : Mat} (c d : n → ℂ)
    (h : (both A B).PosDef) (v : (both A B + ends (diagonal c) (diagonal d)).PosDef) :
    let D := both (diagonal (fun i => A i i)) (diagonal (fun i => B i i))
    ∃ (p : D.PosDef) (q : (D + ends (diagonal c) (diagonal d)).PosDef),
      G v - G h ≤ G q - G p := by
  have e := remove c d h v Finset.univ
  rw [full, full] at e
  exact e

#print axioms midpoint
#print axioms step
#print axioms remove
#print axioms pinching
end PinchOrder
