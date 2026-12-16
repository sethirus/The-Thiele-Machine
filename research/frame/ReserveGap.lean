import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Integer arithmetic of the arrival lists in growth/reserve.md.
   Indices 0,…,m+1 are open. The shut coordinate may take W. -/
namespace ReserveGap

def Fits (m : ℕ) (W : ℤ) (u : ℕ → ℤ) :=
  (∀ i ≤ m+1, 1 ≤ u i ∧ u i ≤ W) ∧
  u (m+1) ≤ 2 * u 0 ∧
  u 0 + u m + u (m+1) ≤ 2 * u 1 ∧
  ∀ i < m, u i + u (i+1) ≤ 2 * u (i+2)

def low : ℕ → ℤ
  | 0 => 1
  | m+1 => 2^(m+1) - low m

lemma formula (m : ℕ) : 3 * low m = 2 * 2^m + (-1)^m := by
  induction m with
  | zero => rfl
  | succ n ih => rw [low,pow_succ,pow_succ]; linarith

lemma small (m : ℕ) : (2:ℤ)^m ≤ 2 * low m ∧ 0 < low m := by
  have e : (-1:ℤ)^m = 1 ∨ (-1:ℤ)^m = -1 := by
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have := formula m
  cases m with
  | zero => simp [low]
  | succ m =>
    have h : (0:ℤ) < 2^m := by positivity
    rw [pow_succ (2:ℤ)] at *
    omega

def row (m : ℕ) : ℕ → ℤ
  | 0 => low m
  | i+1 => row m i + (-1)^i * 2^(m-i)

lemma walk (m : ℕ) :
    ∀ i < m, row m i + row m (i+1) = 2 * row m (i+2) := by
  intro i hi
  rw [show row m (i+2) = row m (i+1) + (-1)^(i+1) * 2^(m-(i+1)) from rfl,
      show row m (i+1) = row m i + (-1)^i * 2^(m-i) from rfl,pow_succ]
  rw [show m-i = m-(i+1)+1 by omega,pow_succ (2:ℤ)]
  ring

lemma invariant {m : ℕ} {u : ℕ → ℤ}
    (h : ∀ i < m, u i + u (i+1) = 2 * u (i+2)) :
    u 0 + 2*u 1 = u m + 2*u (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have prev := ih (fun i hi => h i (by omega))
    linarith [h m (by omega)]

theorem attain (m : ℕ) : Fits m (low m + 2^m) (row m) := by
  have first : row m 0 = low m := rfl
  have second : row m 1 = low m + 2^m := by simp [row]
  have last : row m (m+1) = row m m + (-1)^m := by simp [row]
  have g := invariant (walk m)
  have ends : row m (m+1) = 2 * row m 0 := by linarith [formula m]
  refine ⟨?_,ends.le,by linarith,fun i hi => (walk m i hi).le⟩
  have lo := (small m).2
  have p : (0:ℤ) < 2^m := by positivity
  intro i hi
  induction i using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more i ih jh =>
    have := walk m i (by omega)
    specialize ih (by omega)
    specialize jh (by omega)
    omega

theorem minimum {m : ℕ} {W : ℤ} {u : ℕ → ℤ} (ok : Fits m W u) :
    low m + 2^m ≤ W := by
  obtain ⟨room,a,b,step⟩ := ok
  let g (i : ℕ) := u i + 2 * u (i+1)
  have mono (i j : ℕ) (ij : i ≤ j) (jm : j ≤ m) : g i ≤ g j := by
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero ij]
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact le_rfl
      have := step j (by omega)
      specialize ih (by omega) (by omega)
      unfold g at *
      linarith
  have eq := mono 0 m (by omega) le_rfl
  have ends : u (m+1) = 2 * u 0 := by unfold g at eq; linarith
  have tight (i) (hi : i < m) : u i + u (i+1) = 2 * u (i+2) := by
    have left := mono 0 i (by omega) (by omega)
    have right := mono (i+1) m hi le_rfl
    specialize step i hi
    unfold g at *
    linarith
  have delta : ∀ j ≤ m, u 1-u 0 = (-2:ℤ)^j * (u (j+1)-u j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega),pow_succ,mul_assoc]
      exact congrArg ((-2:ℤ)^j * ·) (by linarith [tight j hj])
  let z := (-1:ℤ)^m * (u (m+1)-u m)
  have diff : u 1 - u 0 = 2^m * z := by
    rw [delta m le_rfl, show (-2:ℤ) = 2 * (-1) by norm_num,mul_pow,mul_assoc]
  have sign : (-1:ℤ)^m * z = u (m+1)-u m := by
    unfold z
    rw [← mul_assoc,← mul_pow];norm_num
  have start : u 0 = low m * z := by
    have scale := congrArg (· * z) (formula m)
    linarith [invariant tight]
  have zp : 1 ≤ z := by
    have p := (room 0 (by omega)).1
    by_contra! smallz
    nlinarith [(small m).2]
  have p : (0:ℤ) < 2^m := by positivity
  have mult := mul_le_mul_of_nonneg_left zp (show 0 ≤ low m + 2^m by linarith [(small m).2])
  linarith [(room 1 (by omega)).2]

#print axioms formula
#print axioms small
#print axioms attain
#print axioms minimum
end ReserveGap
