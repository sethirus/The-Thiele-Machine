import ReserveGap

/- All starts enabled, two tickets per instruction. Open places
   0 through p+3. The maximum is at p+2. -/
namespace TwoSettings
open ReserveGap

def FitsTwo (p : ℕ) (W : ℤ) (u : ℕ → ℤ) :=
  (∀ i ≤ p+3, 1 ≤ u i ∧ u i ≤ W) ∧
  u (p+2) ≤ 2*u 0 ∧ u 0 + u (p+3) ≤ 2*u 1 ∧
  u p + u (p+1) + u (p+3) ≤ 2*u (p+2) ∧
  u (p+1) + u (p+2) ≤ 2*u (p+3) ∧
  ∀ i < p, u i + u (i+1) ≤ 2*u (i+2)

def base (p : ℕ) := low (p+1) + (2:ℤ)^(p+1)

lemma value (p : ℕ) : 3*base p = 10*2^p - (-1:ℤ)^p := by
  unfold base
  have h := formula (p+1)
  rw [pow_succ,pow_succ] at h
  rw [pow_succ]
  linarith

def counts (p i : ℕ) :=
  if i = p+2 then 2*base p
  else if i = p+3 then base p + 2^(p+1)
  else 2*base p - row (p+1) (i+1)

theorem attainTwo (p : ℕ) : FitsTwo p (2*base p) (counts p) ∧
    ∀ i ≤ p+3, base p ≤ counts p i := by
  let u := counts p
  have B : 0 < base p := by unfold base; have := (small (p+1)).2; positivity
  have inside (i : ℕ) (hi : i ≤ p+1) :
      u i = 2*base p - row (p+1) (i+1) := by
    simp [u,counts,show i ≠ p+2 by omega,show i ≠ p+3 by omega]
  have fst : u 0 = base p := by rw [inside 0 (by omega)]; simp [base,row]; ring
  have snd : u 1 = base p + 2^p := by
    rw [inside 1 (by omega)]
    simp [base,row]
    ring
  have mean (i : ℕ) (hi : i < p) : u i + u (i+1) = 2*u (i+2) := by
    rw [inside i (by omega),inside (i+1) (by omega),inside (i+2) (by omega)]
    linarith [walk (p+1) (i+1) (by omega)]
  have last : u (p+3) = base p + 2^(p+1) := by simp [u,counts]
  have peak : u (p+2) = 2*base p := by simp [u,counts]
  have step : row (p+1) (p+1+1) = row (p+1) (p+1) + (-1)^(p+1) := by simp [row]
  have edge := invariant (walk (p+1))
  have first : row (p+1) 0 = low (p+1) := rfl
  have second : row (p+1) 1 = base p := by simp [base,row]
  have endval : u (p+1) = 2*2^(p+1) := by
    rw [inside (p+1) le_rfl]
    unfold base at *
    linarith [formula (p+1)]
  have near := invariant mean
  have bound (i : ℕ) (hi : i ≤ p+3) : base p ≤ u i ∧ u i ≤ 2*base p := by
    have := (small (p+1)).2
    by_cases l : i ≤ p+1
    · rw [inside i l]
      have := (attain (p+1)).1 (i+1) (by omega)
      unfold base; omega
    have pos : (0:ℤ) < 2^(p+1) := by positivity
    rcases show i = p+2 ∨ i = p+3 by omega with e|e
    · rw [e,peak]; omega
    · rw [e,last]; unfold base; omega
  have room (i) (hi : i ≤ p+3) : 1 ≤ u i ∧ u i ≤ 2*base p := by
    have := bound i hi; omega
  rw [pow_succ] at last endval
  exact ⟨⟨room,by linarith,by linarith,by linarith,by linarith,
    fun i hi => (mean i hi).le⟩,fun i hi => (bound i hi).1⟩

theorem minimumTwo {p : ℕ} {W : ℤ} {u : ℕ → ℤ}
    (ok : FitsTwo p W u) : 2*base p ≤ W := by
  obtain ⟨room,a,b,c,d,step⟩ := ok
  let g (i : ℕ) := u i + 2*u (i+1)
  have mono (i j : ℕ) (ij : i ≤ j) (jp : j ≤ p) : g i ≤ g j := by
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero ij]
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact le_rfl
      specialize ih (by omega) (by omega)
      unfold g at *
      linarith [step j (by omega)]
  have ends := mono 0 p (by omega) le_rfl
  unfold g at ends
  have peak : u (p+2) = 2*u 0 := by linarith
  have last : u (p+1) = 4*(u 1-u 0) := by linarith
  have tight (i) (hi : i < p) : u i + u (i+1) = 2*u (i+2) := by
    have l := mono 0 i (by omega) (by omega)
    have r := mono (i+1) p hi le_rfl
    unfold g at *
    linarith [step i hi]
  have delta : ∀ j ≤ p, u 1-u 0 = (-2:ℤ)^j * (u (j+1)-u j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega),pow_succ,mul_assoc]
      exact congrArg ((-2:ℤ)^j * ·) (by linarith [tight j hj])
  let z := (-1:ℤ)^p * (u (p+1)-u p)
  have diff : u 1-u 0 = 2^p * z := by
    rw [delta p le_rfl, show (-2:ℤ) = 2 * (-1) by norm_num,mul_pow,mul_assoc]
  have sign : (-1:ℤ)^p * z = u (p+1)-u p := by
    unfold z
    rw [← mul_assoc,← mul_pow]; norm_num
  have start : u 0 = base p * z := by
    have scale := congrArg (· * z) (value p)
    linarith [invariant tight]
  have B : 0 < base p := by unfold base; have := (small (p+1)).2; positivity
  have zp : 1 ≤ z := by
    have pos := (room 0 (by omega)).1
    by_contra! smallz
    nlinarith
  have mul := mul_le_mul_of_nonneg_left zp B.le
  linarith [(room (p+2) (by omega)).2]

#print axioms attainTwo
#print axioms minimumTwo
end TwoSettings
