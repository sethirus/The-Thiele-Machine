import OldWidth
import AgeDepth
import OneRow

/- At the same suffix length and fresh budget, compare two actual
   readout criteria. The two-row machine uses more internal room. -/
noncomputable section
open Real OldRate AgeRate
namespace AgeCompare
variable {q ε : ℝ}

def weight (p : ℝ) (c : ℕ → Option Bool) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => match c n with
    | some b => if b then 1 else 0
    | none => p + (1-2*p)*weight p c a n

def old (q : ℝ) (m n : ℕ) (c : ℕ → Option Bool) (a u v : ℝ) :=
  OneRow.read (weight (tail q m) c a n) u v

theorem event (lo : 0 < q) (hi : q < 1) (m n : ℕ) (c : ℕ → Option Bool)
    {a b u v : ℝ} (diff : |a-b| ≤ 1) (test : |u-v| ≤ 1) :
    |old q m n c a u v - old q m n c b u v| ≤ (1-2*tail q m)^n := by
  let p := tail q m
  have h : 0 < 1-2*p := sub_pos.mpr (half lo hi m)
  have k : |weight p c a n - weight p c b n| ≤ (1-2*p)^n := by
    induction n with
    | zero => simpa [weight] using diff
    | succ n ih =>
      rw [weight,weight,pow_succ']
      cases c n with
      | some x => simpa using (mul_nonneg h.le (pow_nonneg h.le n))
      | none =>
        simp only [add_sub_add_left_eq_sub, ← mul_sub,abs_mul,abs_of_pos h]
        exact mul_le_mul_of_nonneg_left ih h.le
  have e (x y : ℝ) : OneRow.read x u v - OneRow.read y u v = (x-y)*(v-u) := by
    unfold OneRow.read
    ring
  rw [old,old,e,abs_mul,abs_sub_comm v u]
  exact (mul_le_of_le_one_right (abs_nonneg _) test).trans k

theorem budget (lo : 0 < q) (hi : q < 1) (pos : 0 < ε) (cap : ε < 1) :
    ∃ K : ℕ, ∀ k ≥ K, Odd (AgeDepth.length k) ∧ AgeDepth.length k+2 ≤ k ∧
    ∃ n : ℕ, AgeDepth.separates q ε 1 k (n+2) ∧
      ∀ m : ℕ, 2*m+1+2 ≤ k → (1-2*tail q m)^n ≤ ε := by
  have f : alpha q < AgeVotes.rate q 1 := by
    simpa [AgeVotes.rate,Fin.sum_univ_two] using faster lo hi
  obtain ⟨z,hz,hz'⟩ := exists_between f
  have zp := (positive lo hi).trans hz
  obtain ⟨A,ha⟩ := AgeDepth.achievable lo hi cap 1 zp.le hz'
  obtain ⟨B,hb⟩ := OldWidth.ceiling lo hi pos hz
  obtain ⟨C,hc⟩ := exists_nat_gt (log 2 / z)
  refine ⟨A+B+C+1,fun k hk => ?_⟩
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨odd,room,_,L,lp,grow,win⟩ := ha k (by omega)
  have big : log 2 < k*z := (div_lt_iff₀ zp).mp
    (hc.trans_le (Nat.cast_le.mpr (by omega)))
  have large := (lt_div_iff₀ kp).mp grow
  have l : 2 ≤ L := by
    by_contra! p
    rw [show L = 1 by omega,Nat.cast_one,one_add_one_eq_two] at large
    nlinarith
  refine ⟨odd,room,L-2,by rwa [Nat.sub_add_cancel l],?_⟩
  intro m hm
  by_contra! bad
  have e := hb k (by omega) m (L-2) hm bad
  rw [Nat.cast_sub l,Nat.cast_ofNat] at e
  rw [show (L:ℝ)-2+3=L+1 by ring] at e
  nlinarith

theorem strict (lo : 0 < q) (hi : q < 1) (pos : 0 < ε) (cap : ε < 1) :
    ∃ K : ℕ, ∀ k ≥ K, Odd (AgeDepth.length k) ∧ AgeDepth.length k+2 ≤ k ∧
    ∃ n : ℕ, AgeDepth.separates q ε 1 k (n+2) ∧
      ∀ m : ℕ, 2*m+1+2 ≤ k → ∀ (c : ℕ → Option Bool) (a b u v : ℝ),
        |a-b| ≤ 1 → |u-v| ≤ 1 →
        |old q m n c a u v - old q m n c b u v| ≤ ε := by
  obtain ⟨K,h⟩ := budget lo hi pos cap
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨odd,room,n,sep,e⟩ := h k hk
  exact ⟨odd,room,n,sep,fun m h c _ _ _ _ diff test =>
    (event lo hi m n c diff test).trans (e m h)⟩

#print axioms event
#print axioms budget
#print axioms strict
end AgeCompare
