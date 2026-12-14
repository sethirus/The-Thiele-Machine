import TileGain
import BlockGain

/- Pass from each actual trace difference to its rescaled value.
   A zero corner contributes nothing, even when other corners are positive. -/
noncomputable section
open Matrix SignGain SliceGain TileGain
open scoped ComplexOrder MatrixOrder
namespace WeightedGain
variable {ι : Type} [Fintype ι]

lemma unpack {X Y : Matrix Bool Bool ℂ} {z : ℝ × ℝ}
    (e : base z = X) (f : full z = Y) (u : X.PosDef) (v : Y.PosDef) :
    z ∈ domain ∧ J z = G v - G u := by
  subst X Y
  exact ⟨⟨u,v⟩, value u v⟩

lemma scaled {a b c : ℝ} (hc : 0 < c)
    (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef) :
    (a/c,b/c) ∈ domain ∧
    G q - G p = c^2 * J (a/c,b/c) + 2 * BlockGain.g c := by
  obtain ⟨u,v,e⟩ := ScaleGain.normalized hc p q
  obtain ⟨hz,r⟩ := unpack (z := (a/c,b/c)) (by simp [base] : base (a/c,b/c) =
    tile ((a : ℂ)/c) ((b : ℂ)/c) 0 0) (by simp [full] : full (a/c,b/c) =
    tile ((a : ℂ)/c) ((b : ℂ)/c) 1 1) u v
  refine ⟨hz, ?_⟩
  rw [e, r, BlockGain.g, TaylorGain.g, Real.log_pow]
  push_cast
  ring

lemma fallback {a b c : ℝ} (hc : 0 ≤ c)
    (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef)
    {z : ℝ × ℝ} (hz : z ∈ domain) :
    let x := if c = 0 then z else (a/c,b/c)
    x ∈ domain ∧ (c*x.1)^2 ≤ a^2 ∧ (c*x.2)^2 ≤ b^2 ∧
    G q - G p = c^2 * J x + 2 * BlockGain.g c := by
  rcases hc.eq_or_lt with h | h
  · subst c
    simp [hz, BlockGain.g, sq_nonneg]
  · obtain ⟨inside,eq⟩ := scaled h p q
    simp [h.ne', inside, eq, mul_div_cancel₀ _ h.ne']

theorem combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (x y u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (mass : ∑ i, u i ^ 2 = d*c^2)
    (left : ∑ i, x i ^ 2 ≤ d*a^2) (right : ∑ i, y i ^ 2 ≤ d*b^2)
    (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef)
    (s : ∀ i, (tile (x i) (y i) 0 0).PosDef)
    (t : ∀ i, (tile (x i) (y i) (u i) (u i)).PosDef) :
    ∑ i, (G (t i) - G (s i)) ≤
      d*(G q-G p) + 2*(∑ i, BlockGain.g (u i)) - 2*d*BlockGain.g c := by
  obtain ⟨ht,eq⟩ := scaled hc p q
  let z i := if u i = 0 then (a/c,b/c) else (x i/u i,y i/u i)
  have f := fun i => fallback (hu i) (s i) (t i) ht
  have le := BlockGain.compress ha hb hc hd u z mass
    ((Finset.sum_le_sum (fun i _ => (f i).2.1)).trans left)
    ((Finset.sum_le_sum (fun i _ => (f i).2.2.1)).trans right)
    TileGain.concavity monotonicity (fun i => (f i).1) ht
  have e : ∑ i, (G (t i) - G (s i)) =
      ∑ i, (u i ^ 2 * J (z i) + 2 * BlockGain.g (u i)) :=
    Finset.sum_congr rfl (fun i _ => (f i).2.2.2)
  rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, eq]
  linear_combination le

end WeightedGain
#print axioms WeightedGain.scaled
#print axioms WeightedGain.fallback
#print axioms WeightedGain.combine
