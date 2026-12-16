import DeskRational

/- Replace a polynomial inequality just right of a by finitely many
   nonnegative scalar inequalities. All use one large shift L.
   The zero column lets the recurrence start without a negative index. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace DeskClip

variable (a L : ℝ)
def clip (p : ℝ[X]) : ℕ → ℝ
  | 0 => 0
  | n+1 => L * clip p n + (p.comp (X + C a)).coeff n

theorem first (p : ℝ[X]) : clip a L p 1 = p.eval a := by
  simp [clip,coeff_zero_eq_eval_zero,eval_comp]

theorem zero (n) : clip a L 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [clip,ih]

theorem plus (p q : ℝ[X]) (n) : clip a L (p+q) n = clip a L p n + clip a L q n := by
  induction n with
  | zero => simp [clip]
  | succ n ih => simp only [clip,ih,add_comp,coeff_add]; ring

theorem minus (p q : ℝ[X]) (n) : clip a L (p-q) n = clip a L p n - clip a L q n := by
  induction n with
  | zero => simp [clip]
  | succ n ih => simp only [clip,ih,sub_comp,coeff_sub]; ring

theorem times (p : ℝ[X]) (c : ℝ) (n) :
    clip a L (p * C c) n = clip a L p n * c := by
  induction n with
  | zero => simp [clip]
  | succ n ih => simp only [clip,ih,mul_comp,C_comp,coeff_mul_C]; ring

theorem drop (p : ℝ[X]) (n) : clip a L ((X-C a)*p) (n+1) = clip a L p n := by
  induction n with
  | zero => simp [clip]
  | succ n ih =>
    rw [clip,ih,mul_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,coeff_X_mul,clip]

theorem shift (p : ℝ[X]) (n) :
    clip a L (X*p) (n+1) = a * clip a L p (n+1) + clip a L p n := by
  have h := drop a L p n
  rw [sub_mul,minus,mul_comm (C a),times] at h
  linarith

theorem large (p : ℝ[X]) (hp : 0 < p.eval a) (n : ℕ) :
    ∀ᶠ t in atTop, p.eval a ≤ clip a t p (n+1) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    let c := (p.comp (X + C a)).coeff (n+1)
    filter_upwards [ih,eventually_ge_atTop ((p.eval a-c)/p.eval a),
      eventually_ge_atTop 0] with t ht ht' pt
    rw [clip]
    exact (sub_le_iff_le_add.mp ((div_le_iff₀ hp).mp ht')).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left ht pt) _)

theorem preserve (n : ℕ) (p : ℝ[X]) (hp : ∀ᶠ b in 𝓝[>] a, 0 ≤ p.eval b) :
    ∀ᶠ t in atTop, 0 ≤ clip a t p n := by
  induction n generalizing p with
  | zero => simp [clip]
  | succ n ih =>
    have ge : 0 ≤ p.eval a := ge_of_tendsto
      (p.continuousAt.mono_left nhdsWithin_le_nhds) hp
    rcases ge.eq_or_lt with h|h
    · obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from h.symm)
      have hq : ∀ᶠ b in 𝓝[>] a, 0 ≤ q.eval b := by
        filter_upwards [hp,self_mem_nhdsWithin] with b hb lt
        rw [eval_mul,eval_sub,eval_X,eval_C] at hb
        exact nonneg_of_mul_nonneg_right hb (sub_pos.mpr lt)
      exact (ih q hq).mono fun t ht => by rw [drop]; exact ht
    · exact (large a p h n).mono fun t ht => h.le.trans ht

theorem offset (p : ℝ[X]) (r n : ℕ) :
    clip a L ((X-C a)^r * p) n = clip a L p (n-r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => simp [clip]
    | succ n => rw [pow_succ',mul_assoc,drop,ih,Nat.succ_sub_succ_eq_sub]

theorem order (p : ℝ[X]) (hp : ∀ᶠ b in 𝓝[>] a, 0 < p.eval b) :
    ∃ m ≤ p.natDegree, (∀ t n, n ≤ m → clip a t p n = 0) ∧
      ∀ t, 0 < clip a t p (m+1) := by
  have ne : p ≠ 0 := by
    obtain ⟨b,hb⟩ := hp.exists
    intro h
    simp [h] at hb
  let m := p.rootMultiplicity a
  obtain ⟨q,eq,hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne a
  change p = (X - C a)^m * q at eq
  have lt : ∀ᶠ b in 𝓝[>] a, 0 < q.eval b := by
    filter_upwards [hp,self_mem_nhdsWithin] with b hb ab
    rw [eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hb
    exact pos_of_mul_pos_right hb (pow_pos (sub_pos.mpr ab) _).le
  have g : 0 < q.eval a := lt_of_le_of_ne
    (ge_of_tendsto (q.continuousAt.mono_left nhdsWithin_le_nhds) (lt.mono fun _ h => h.le))
    (fun e => hq (dvd_iff_isRoot.mpr e.symm))
  refine ⟨m,?_,fun t n h => ?_,fun t => ?_⟩
  · have h := natDegree_le_of_dvd (show (X-C a)^m ∣ p from ⟨q,eq⟩) ne
    simpa [natDegree_pow] using h
  · rw [eq,offset,Nat.sub_eq_zero_of_le h,clip]
  · simpa [eq,offset,first] using g

end DeskClip
#print axioms DeskClip.first
#print axioms DeskClip.zero
#print axioms DeskClip.plus
#print axioms DeskClip.minus
#print axioms DeskClip.times
#print axioms DeskClip.drop
#print axioms DeskClip.shift
#print axioms DeskClip.large
#print axioms DeskClip.preserve
#print axioms DeskClip.offset
#print axioms DeskClip.order
