import AgeWires
import AgeSeries
import AgeSlots

/- From the age-dependent vote to an actual test, allowing different
   distributions of starting boards. -/
noncomputable section
open AgeRisk AgeShift AgeVotes Finset
namespace AgeRule
variable {r d : ℕ} {q : ℝ}

def odds (q : ℝ) (x : Board r d) (b : Bool) :=
  ∏ i, AgeWires.likelihood (q^(i.val+1)) (x i) b

theorem likelihood (lo : 0 < q) (hi : q < 1) (x : Board r d) :
    vote q x = true ↔ odds q x false < odds q x true := by
  have pos (b : Bool) : 0 < odds q x b := by
    unfold odds AgeWires.likelihood
    exact prod_pos fun i _ => prod_pos fun _ _ =>
      prob_pos (by positivity) (AgeFlips.less lo hi i.val) _
  have e (b : Bool) : costs q x b * odds q x b =
      ∏ i : Fin (d+1), (root (q^(i.val+1))/2)^r := by
    unfold costs odds
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => AgeWires.constant (by positivity)
      (AgeFlips.less lo hi i.val) _ _
  unfold vote AgeRead.select
  rw [decide_eq_true_eq,← mul_lt_mul_iff_left₀ (pos true), e true, ← e false,
    mul_lt_mul_iff_right₀ (AgeVotes.positive lo hi x false)]

theorem wires (r d pad : ℕ) :
    Fintype.card (World r d × Word pad) = 2^((r+2+pad)+(d+1)*r) := by
  simp only [World,Board,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,← pow_mul,pow_add]
  ring

theorem average {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (a : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (v : J → ℝ) (c : ∀ j, 0 ≤ v j) (vt : ∑ j, v j = 1)
    (f : I → ℝ) (g : J → ℝ) {ε : ℝ} (sep : ∀ i j, ε < f i - g j) :
    ε < (∑ i, p i*f i) - ∑ j, v j*g j := by
  have avg {K : Type} [Fintype K] (w : K → ℝ) (nn : ∀ i, 0 ≤ w i)
      (total : ∑ i, w i = 1) (h : K → ℝ) (z : ℝ) (lt : ∀ i, z < h i) :
      z < ∑ i, w i*h i := by
    have some : ∃ i, 0 < w i := by
      by_contra! fail
      have all (i) : w i = 0 := le_antisymm (fail i) (nn i)
      simp [all] at total
    obtain ⟨j,hj⟩ := some
    have e : ∑ i, w i*z < ∑ i, w i*h i :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (lt i).le (nn i))
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt j) hj⟩
    simpa only [← sum_mul,total,one_mul] using e
  apply lt_sub_iff_add_lt.mpr
  apply avg p a pt f
  intro i
  have e := avg v c vt (fun j => -g j) (ε-f i) (fun j => by linarith [sep i j])
  simp only [mul_neg,sum_neg_distrib] at e
  linarith

theorem mixtures {I J : Type} [Fintype I] [Fintype J]
    {k L : ℕ} {ε : ℝ} (sep : AgeDepth.separates q ε d k L)
    (p : I → ℝ) (a : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (v : J → ℝ) (c : ∀ j, 0 ≤ v j) (vt : ∑ j, v j = 1)
    (x : I → Board (AgeDepth.length k) d) (y : J → Board (AgeDepth.length k) d)
    (u : I → ℕ → Board (AgeDepth.length k) d)
    (w : J → ℕ → Board (AgeDepth.length k) d) :
    ε < (∑ i, p i * yes q (u i) (x i) true L) -
        ∑ j, v j * yes q (w j) (y j) false L :=
  average p a pt v c vt _ _ fun i j => sep (u i) (w j) (x i) (y j)

#print axioms likelihood
#print axioms wires
#print axioms average
#print axioms mixtures
end AgeRule
