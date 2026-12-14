import CornerAxes

/- Rotate a general corner. Rotate its adjoint by the exchanged axes
   and keep the original trace gain and the sizes of all three blocks. -/
noncomputable section
open Matrix ShiftedGain AxesGain CrossGain CornerGain SignGain SliceGain CornerAxes
open scoped ComplexOrder MatrixOrder
namespace FreeCorner
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Big" => Matrix (n ⊕ n) (n ⊕ n) ℂ

def together (U V : unitary Mat) : unitary Big := by
  refine ⟨both U V, ?_⟩
  have l := U.property.1
  have r := U.property.2
  have k := V.property.1
  have j := V.property.2
  simp only [Matrix.star_eq_conjTranspose] at l r k j
  constructor <;> simp [both, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply, l, r, k, j, fromBlocks_one]

lemma sides (U V : unitary Mat) (A B : Mat) :
    axes (together U V) (both A B) = both (axes U A) (axes V B) := by
  simp [axes, together, both, Matrix.star_eq_conjTranspose,
    fromBlocks_conjTranspose, fromBlocks_multiply]

lemma corners (U V : unitary Mat) (C : Mat) (e : cross U V C = diagR (sv C)) :
    axes (together U V) (ends C Cᴴ) = ends (diagR (sv C)) (diagR (sv C)) := by
  have k : cross V U Cᴴ = diagR (sv C) := by
    rw [← adj, ← e]
    simp [cross, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp only [cross, Matrix.star_eq_conjTranspose] at e k
  simp [axes, together, both, ends, Matrix.star_eq_conjTranspose,
    fromBlocks_conjTranspose, fromBlocks_multiply, e, k]

theorem bound {A B C : Mat} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (left : pair A A = d*a^2) (right : pair B B = d*b^2)
    (size : pair C C = d*c^2) (h : (both A B).PosDef)
    (v : (both A B + ends C Cᴴ).PosDef) :
    ∃ (p : (tile a b 0 0).PosDef) (q : (tile a b c c).PosDef),
      G v - G h ≤ d*(G q-G p) + 2*(∑ i, BlockGain.g (sv C i)) - 2*d*BlockGain.g c := by
  obtain ⟨U,V,e⟩ := choose_axes C
  have mass : ∑ i, sv C i ^ 2 = d*c^2 := by
    rw [← norm_sq, ← e, iso, size]
  have E := sides U V A B
  have F := congrArg₂ (· + ·) E (corners U V C e)
  dsimp only at F
  rw [← map_add] at F
  have x := TransportGain.positive (together U V) h
  have y := TransportGain.positive (together U V) v
  rw [E] at x
  rw [F] at y
  rw [← TransportGain.same _ h x E, ← TransportGain.same _ v y F]
  exact JoinedGain.bound ha hb hc hd (sv C) (fun _ => Real.sqrt_nonneg _) mass
    ((preserve U A A).trans left) ((preserve V B B).trans right) x y

end FreeCorner
#print axioms FreeCorner.sides
#print axioms FreeCorner.corners
#print axioms FreeCorner.bound
