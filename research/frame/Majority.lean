import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/- The classical part of the block construction for 91d. A word is the
   set of positions showing minus in the voting basis. -/
noncomputable section
open Real Finset
namespace Majority

abbrev Word (l : ℕ) := Finset (Fin l)
abbrev Note (l : ℕ) := {s : Word l // 2*s.card < l}

variable {l : ℕ}

def vote (odd : Odd l) (s : Word l) : Bool × Note l :=
  if h : 2*s.card < l then (false, ⟨s, h⟩)
  else (true, ⟨sᶜ, by
    obtain ⟨k, e⟩ := odd
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    omega⟩)

def undo (r : Bool × Note l) : Word l :=
  if r.1 then r.2.valᶜ else r.2.val

/-- All outputs are recoverable and every (majority, note) occurs. -/
def pairing (odd : Odd l) : Word l ≃ Bool × Note l where
  toFun := vote odd
  invFun := undo
  left_inv s := by unfold vote; split <;> simp [undo]
  right_inv r := by
    rcases r with ⟨v, s, h⟩
    cases v
    · simp [vote, undo, h]
    · have h' : ¬ 2*sᶜ.card < l := by rw [card_compl, Fintype.card_fin]; omega
      simp [vote, undo, h']

theorem paired (odd : Odd l) (s : Word l) :
    vote odd sᶜ = (!(vote odd s).1, (vote odd s).2) := by
  apply (pairing odd).symm.injective
  change undo (vote odd sᶜ) = undo _
  have hu (t : Word l) : undo (vote odd t) = t := (pairing odd).left_inv t
  rw [hu]
  unfold vote
  split <;> simp [undo]

theorem notes (k : ℕ) : Fintype.card (Note (2*k+1)) = 2^(2*k) := by
  have h := Fintype.card_congr (pairing (l := 2*k+1) ⟨k,rfl⟩)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin, pow_succ] at h
  omega

def weight (p : ℝ) (s : Word l) := p^s.card*(1-p)^(l-s.card)

def failure (p : ℝ) (l : ℕ) :=
  ∑ s ∈ (univ : Word l).powerset with l < 2*s.card, weight p s

theorem mass (p : ℝ) (l : ℕ) :
    ∑ s ∈ (univ : Word l).powerset, weight p s = 1 := by
  have h := prod_add (fun _ : Fin l => p) (fun _ => 1-p) univ
  simp only [prod_const, card_univ, Fintype.card_fin, ← compl_eq_univ_sdiff,
    card_compl, show p+(1-p) = 1 by ring, one_pow] at h
  exact h.symm

theorem tail {p : ℝ} (hp : 0 < p) (hq : p < 1/2) (l : ℕ) :
    failure p l ≤ (2*√(p*(1-p)))^l := by
  have q : 0 < 1-p := by linarith
  set b := √(p*(1-p))
  have e : b^2 = p*(1-p) := sq_sqrt (by positivity)
  have hb : 0 < b := by unfold b; positivity
  have pb : p ≤ b := by nlinarith
  let S := (univ : Word l).powerset
  unfold failure
  calc
    _ ≤ ∑ _s ∈ S with l < 2*_s.card, b^l := by
      apply sum_le_sum
      intro s hs
      have t := (mem_filter.mp hs).2
      have le := card_le_univ s
      rw [Fintype.card_fin] at le
      let j := s.card-(l-s.card)
      calc
        weight p s = (p*(1-p))^(l-s.card)*p^j := by
          rw [weight, mul_pow, mul_right_comm, ← pow_add, show l-s.card+j = s.card by omega]
        _ ≤ (b^2)^(l-s.card)*b^j := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le pb j) (by positivity)
        _ = b^l := by rw [← pow_mul, ← pow_add, show 2*(l-s.card)+j=l by omega]
    _ ≤ ∑ _s ∈ S, b^l := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by simp [S, mul_pow, b]


def base (p : ℝ) := 2*√(p*(1-p))
def rate (p : ℝ) := 2/(-log (base p)) + 3

theorem base_range {p : ℝ} (hp : 0 < p) (hq : p < 1/2) :
    0 < base p ∧ base p < 1 := by
  have q : 0 < 1-p := by linarith
  unfold base
  constructor
  · positivity
  · have h : √(p*(1-p)) < 1/2 :=
      (sqrt_lt (by positivity) (by norm_num)).mpr (by nlinarith)
    linarith

/-- Explicit odd block size. Count floor(n/l) complete blocks.
    Even charging once for every possible bad block fits the error budget. -/
theorem blocks {p ε : ℝ} (hp : 0 < p) (hq : p < 1/2) (he : 0 < ε)
    (n : ℕ) (hn : 1 < (n:ℝ)) (large : 1 ≤ log n) (slack : -log ε ≤ log n)
    (room : 2*rate p ≤ √(n:ℝ)) :
    ∃ l : ℕ, Odd l ∧ l ≤ n ∧ (n/l)*l ≤ n ∧
      (n:ℝ)/(2*rate p*log n) ≤ ((n/l : ℕ):ℝ) ∧
      ((n/l : ℕ):ℝ)*failure p l ≤ ε := by
  obtain ⟨bp, b1⟩ := base_range hp hq
  have np : 0 < (n:ℝ) := by linarith
  have lg := log_pos hn
  have d : 0 < -log (base p) := neg_pos.mpr (log_neg bp b1)
  have rp : 0 < rate p := by unfold rate; positivity
  let r := log n / -log (base p)
  have rp' : 0 < r := div_pos lg d
  let k := ⌈r⌉₊
  let l := 2*k+1
  have lo : 2*r ≤ (l:ℝ) := by
    have h : r ≤ (k:ℝ) := Nat.le_ceil r
    unfold l; push_cast; linarith
  have hi : (l:ℝ) ≤ rate p*log n := by
    have h : (k:ℝ) < r+1 := Nat.ceil_lt_add_one rp'.le
    unfold r at h
    unfold rate l
    push_cast
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith
  have fit : l ≤ n := by
    have sp := sqrt_pos.mpr np
    have u := log_le_sub_one_of_pos sp
    rw [log_sqrt np.le] at u
    have lim : log n ≤ 2*√(n:ℝ) := by linarith
    have e := mul_le_mul_of_nonneg_left lim rp.le
    have f := mul_le_mul_of_nonneg_right room sp.le
    have z : (l:ℝ) ≤ n := by nlinarith [sq_sqrt np.le]
    exact_mod_cast z
  have lp : 0 < l := by unfold l; omega
  have t := Nat.div_pos fit lp
  have tn : n/l ≤ n := Nat.div_le_self _ _
  have cost : (base p)^l ≤ ε/(n:ℝ) := by
    have e := mul_le_mul_of_nonneg_right lo d.le
    rw [mul_assoc, show r * -log (base p) = log n by exact div_mul_cancel₀ _ d.ne'] at e
    apply (log_le_log_iff (pow_pos bp _) (div_pos he np)).mp
    rw [log_pow, log_div he.ne' np.ne']
    linarith
  refine ⟨l, ⟨k, rfl⟩, fit, Nat.div_mul_le_self _ _, ?_, ?_⟩
  · have full : n ≤ 2*(n/l)*l := by
      have h := Nat.div_add_mod n l
      have v := Nat.mod_lt n lp
      have w := Nat.mul_le_mul_right l t
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have full' : (n:ℝ) ≤ 2*((n/l : ℕ):ℝ)*l := by exact_mod_cast full
    nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (n/l))]
  · calc
      _ ≤ ((n/l : ℕ):ℝ)*(base p)^l :=
        mul_le_mul_of_nonneg_left (tail hp hq l) (by positivity)
      _ ≤ (n:ℝ)*(ε/(n:ℝ)) :=
        mul_le_mul (by exact_mod_cast tn) cost (pow_pos bp _).le np.le
      _ = ε := by field_simp

#print axioms base_range
#print axioms blocks
#print axioms pairing
#print axioms paired
#print axioms notes
#print axioms mass
#print axioms tail
end Majority
