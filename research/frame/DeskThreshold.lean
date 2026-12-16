import DeskRate

/- Test a strict exponential threshold using one finite system of linear
   inequalities. The test uses the integer counts, including rounding. -/
noncomputable section
open OutsideRoom DeskRate Finset Real Filter
open scoped Topology
namespace DeskThreshold
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ) (h : ℕ) (b : ℝ)

def Test :=
  ∃ v : S → ℝ, (∀ y, (need D f k h y : ℝ) ≤ v y) ∧
    ∀ a y, (∑ x ∈ univ.filter (fun x => f a x = y), v x) ≤
      (b * v y - need D f k h y) * k a

def pile : ℕ → S → ℝ
  | 0, _ => 0
  | t+1, y => b * pile t y + need D f k (t+h) y

theorem balance (pos : ∀ a, 0 < k a) (bp : 1 < b) (a : I) (y : S) (t : ℕ) :
    (∑ x ∈ univ.filter (fun x => f a x = y), pile D f k h b t x) ≤
      (b * pile D f k h b t y + need D f k (t+h) y - b^t * need D f k h y) * k a := by
  induction t with
  | zero => simp [pile]
  | succ t ih =>
    simp only [pile,sum_add_distrib,← mul_sum,Nat.succ_add,← Nat.cast_sum,pow_succ]
    have inc : (↑(∑ x ∈ univ.filter (fun x => f a x = y), need D f k (t+h) x) : ℝ) ≤
        (need D f k (t+h+1) y : ℝ) * k a := by exact_mod_cast incoming D f k pos (t+h) a y
    linarith [mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ b)]

theorem cover (bp : 1 < b) (y : S) (t : ℕ) :
    (need D f k h y : ℝ) ≤ pile D f k h b (t+1) y := by
  induction t with
  | zero => simp [pile]
  | succ t ih =>
    rw [pile]
    exact ih.trans ((le_mul_of_one_le_left (le_trans (by positivity) ih) bp.le).trans
      (le_add_of_nonneg_right (by positivity)))

theorem below (start : D.Nonempty) (bp : 1 < b) {c : ℝ}
    (e : Rate D f k c) (lt : c < log b) :
    ∃ t : ℕ, 0 < t ∧ 2 * (width D f k (t+h) : ℝ) < b^t := by
  have u := (tendsto_const_nhds (x := log 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have l := u.add ((shifted D f k h).mpr e)
  rw [zero_add] at l
  obtain ⟨t,ht,hlt⟩ := ((eventually_gt_atTop 0).and (l.eventually (gt_mem_nhds lt))).exists
  refine ⟨t,ht,?_⟩
  have wt : (0:ℝ) < width D f k (t+h) := by exact_mod_cast positive D f k start _
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have pb : 0 < b := by linarith
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) wt.ne',log_pow,mul_comm]
  exact (div_lt_iff₀ tp).mp (by rw [add_div]; exact hlt)

theorem construct (pos : ∀ a, 0 < k a) (start : D.Nonempty) (all : Covers D f k h)
    (bp : 1 < b) {c : ℝ} (e : Rate D f k c) (lt : c < log b) : Test D f k h b := by
  obtain ⟨t,tp,w⟩ := below D f k h b start bp e lt
  refine ⟨pile D f k h b t, fun y => ?_,fun a y => (balance D f k h b pos bp a y t).trans ?_⟩
  · cases t with
    | zero => omega
    | succ t => exact cover D f k h b bp y t
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have u : (need D f k (t+h) y : ℝ) ≤ width D f k (t+h) := by exact_mod_cast leWidth D f k _ _
  have v : (need D f k h y : ℝ) ≤ need D f k (t+h) y := by
    exact_mod_cast grow D f k y (Nat.le_add_left h t)
  by_cases live : 0 < need D f k (t+h) y
  · have m : (1:ℝ) ≤ need D f k h y := by exact_mod_cast all _ _ live
    have pb : 0 < b := by linarith
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ b^t) m]
  · have z : need D f k (t+h) y = 0 := by omega
    rw [z,Nat.cast_zero] at v ⊢
    rw [le_antisymm v (Nat.cast_nonneg _)]
    simp

theorem budget (pos : ∀ a, 0 < k a) (all : Covers D f k h) (bp : 1 < b)
    (feas : Test D f k h b) :
    ∃ a C : ℝ, 1 < a ∧ a < b ∧ 0 < C ∧
      ∀ t : ℕ, (width D f k t : ℝ) ≤ C * a^t := by
  obtain ⟨v,init,pay⟩ := feas
  have vp (s) := (Nat.cast_nonneg _).trans (init s)
  let C := 1 + ∑ s, 2 * v s
  have cp : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg (fun s _ => mul_nonneg (by norm_num) (vp s)))
  have cap (s) : 2 * v s ≤ C :=
    (single_le_sum (f := fun y => 2*v y)
      (fun y _ => mul_nonneg (by norm_num) (vp y)) (mem_univ s)).trans
       (le_add_of_nonneg_left zero_le_one)
  obtain ⟨a,low,high⟩ := exists_between (max_lt bp (sub_lt_self b (by positivity : 0 < 1/C)))
  obtain ⟨ap,small⟩ := max_lt_iff.mp low
  refine ⟨a,C,ap,high,cp,fun t => ?_⟩
  have bound (s) : (need D f k t s : ℝ) ≤ 2*v s * a^t := by
    induction t generalizing s with
    | zero =>
      rw [pow_zero,mul_one]
      have base : (need D f k 0 s : ℝ) ≤ v s :=
        (Nat.cast_le.mpr (grow D f k s (Nat.zero_le h))).trans (init s)
      linarith [vp s]
    | succ t ih =>
      have apow := one_le_pow₀ ap.le (n := t)
      have pn : 0 ≤ a^t := by linarith
      have an : 0 < a := by linarith
      have slack : (b-a) * (2*v s) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (cap s) (sub_nonneg.mpr high.le)).trans
          ((le_div_iff₀ cp).mp (by linarith))
      by_cases live : 0 < need D f k (t+1) s
      swap
      · rw [show need D f k (t+1) s = 0 by omega,Nat.cast_zero]
        exact mul_nonneg (by linarith [vp s]) (by positivity)
      have m : (1:ℝ) ≤ need D f k h s := by exact_mod_cast all _ _ live
      rw [need,Nat.cast_max,max_le_iff]
      refine ⟨(ih s).trans ?_,?_⟩
      · rw [pow_succ,← mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg (by linarith [vp s]) pn) ap.le
      by_cases btn : (univ : Finset I).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp btn,sup_empty,Nat.bot_eq_zero,Nat.cast_zero]
        exact mul_nonneg (by linarith [vp s]) (by positivity)
      obtain ⟨i,_,eq⟩ := exists_mem_eq_sup _ btn (fun i =>
        ((∑ x ∈ univ.filter (fun x => f i x = s), need D f k t x) + k i - 1) / k i)
      rw [eq]
      let pre := univ.filter fun x => f i x = s
      let N := ∑ x ∈ pre, need D f k t x
      have kp : (0:ℝ) < k i := by exact_mod_cast pos i
      have ceil : (↑((N+k i-1)/k i) : ℝ) * k i ≤ N + (k i : ℝ) := by
        exact_mod_cast (Nat.div_mul_le_self (N+k i-1) (k i)).trans (Nat.sub_le _ _)
      have inc : (N:ℝ) ≤ (2 * a^t) * ((b * v s - need D f k h s) * k i) := by
        unfold N
        rw [Nat.cast_sum]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (pay i s) (by positivity : 0 ≤ 2*a^t))
        rw [mul_sum]
        exact sum_le_sum fun x _ => (ih x).trans_eq (by ring)
      apply le_of_mul_le_mul_right _ kp
      refine ceil.trans ?_
      rw [pow_succ]
      have gap : 2 * (b * v s - need D f k h s) + 1 ≤ 2 * v s * a := by linarith
      have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gap pn) kp.le
      linarith [mul_le_mul_of_nonneg_right apow kp.le]
  by_cases ne : (univ : Finset S).Nonempty
  · obtain ⟨s,_,eq⟩ := exists_mem_eq_sup _ ne (need D f k t)
    unfold width
    rw [eq]
    exact (bound s).trans (mul_le_mul_of_nonneg_right (cap s) (pow_nonneg (by linarith) _))
  · unfold width
    rw [not_nonempty_iff_eq_empty.mp ne,sup_empty,Nat.bot_eq_zero,Nat.cast_zero]
    exact mul_nonneg cp.le (pow_nonneg (by linarith) _)

theorem threshold (pos : ∀ a, 0 < k a) (start : D.Nonempty) (all : Covers D f k h)
    (bp : 1 < b) {c : ℝ} (e : Rate D f k c) :
    Test D f k h b ↔ c < log b := by
  refine ⟨fun H => ?_,construct D f k h b pos start all bp e⟩
  obtain ⟨a,C,ap,ab,cp,w⟩ := budget D f k h b pos all bp H
  have pa : 0 < a := by linarith
  have u : c ≤ 0 + log a := by
    refine le_of_tendsto_of_tendsto e
      (((tendsto_const_nhds (x := log C)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).add tendsto_const_nhds) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have tp : (0:ℝ) < t := by exact_mod_cast ht
    have wt : (0:ℝ) < width D f k t := by exact_mod_cast positive D f k start _
    have l := log_le_log wt (w t)
    rw [log_mul cp.ne' (by positivity), log_pow] at l
    exact (div_le_div_of_nonneg_right l tp.le).trans_eq (by field_simp)
  rw [zero_add] at u
  exact u.trans_lt (log_lt_log pa ab)

theorem stable (pos : ∀ a, 0 < k a)
    (same : ∀ s, 0 < need D f k (h+1) s → 0 < need D f k h s) :
    Covers D f k h := by
  have zero (t : ℕ) (s : S) (e : need D f k h s = 0) : need D f k t s ≤ 0 := by
    induction t generalizing s with
    | zero => exact (grow D f k s (Nat.zero_le h)).trans e.le
    | succ t ih =>
      rw [need]
      refine max_le (ih s e) (Finset.sup_le_iff.mpr fun i _ => (divide (pos i)).mpr ?_)
      have z : need D f k (h+1) s = 0 :=
        Nat.eq_zero_of_not_pos (fun g => (Nat.ne_of_gt (same s g)) e)
      have u := incoming D f k pos h i s
      rw [z,zero_mul] at u
      rw [zero_mul]
      exact sum_nonpos (fun y hy => ih y (Nat.eq_zero_of_le_zero
        ((single_le_sum (f := need D f k h) (fun _ _ => Nat.zero_le _) hy).trans u)))
  intro t s active
  exact Nat.pos_of_ne_zero fun z => (not_le_of_gt active) (zero t s z)

theorem accessible (pos : ∀ a, 0 < k a) : Covers D f k (Fintype.card S) := by
  let U (i : ℕ) := univ.filter (fun x => 0 < need D f k i x)
  by_contra bad
  have size (i : ℕ) (hi : i ≤ Fintype.card S+1) : i ≤ (U i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have sub : U i ⊆ U (i+1) := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_le
          (grow D f k x (Nat.le_succ i))⟩
      have strict : U i ⊂ U (i+1) := by
        refine ⟨sub,fun back => bad ?_⟩
        have m := stable D f k i pos (fun s a =>
          (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ s,a⟩))).2)
        exact fun t s a => (m t s a).trans (grow D f k s (by omega))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (card_lt_card strict))
  exact (Nat.not_succ_le_self _) ((size _ le_rfl).trans (card_le_univ _))

theorem finite (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    (bp : 1 < b) {c : ℝ} (e : Rate D f k c) :
    Test D f k (Fintype.card S) b ↔ c < log b :=
  threshold D f k _ b pos start (accessible D f k pos) bp e
end DeskThreshold
#print axioms DeskThreshold.balance
#print axioms DeskThreshold.cover
#print axioms DeskThreshold.below
#print axioms DeskThreshold.construct
#print axioms DeskThreshold.budget
#print axioms DeskThreshold.threshold
#print axioms DeskThreshold.stable
#print axioms DeskThreshold.accessible
#print axioms DeskThreshold.finite
