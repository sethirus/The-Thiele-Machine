import DeskForever
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/- We use natural logarithms. Divide both sides by log 2 for bits.
   A finite delay covers all reachable coordinates, even for partial starts. -/
noncomputable section
open OutsideRoom DeskForever Finset Real Filter
open scoped Topology
namespace DeskRate
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def width (t : ℕ) := univ.sup (need D f k t)
def cost (t : ℕ) := log (width D f k t)
def Rate (c : ℝ) := Tendsto (fun t : ℕ => cost D f k t / t) atTop (𝓝 c)
def More (K : ℕ) (a : I) := K * k a

lemma leWidth (t : ℕ) (s : S) : need D f k t s ≤ width D f k t :=
  le_sup (f := need D f k t) (mem_univ _)

lemma positive (start : D.Nonempty) (t : ℕ) : 0 < width D f k t := by
  obtain ⟨x,hx⟩ := start
  simpa [need,hx] using (grow D f k x (Nat.zero_le t)).trans (leWidth D f k t x)

lemma incoming (pos : ∀ a, 0 < k a) (t : ℕ) (a : I) (y : S) :
    (∑ x ∈ univ.filter (fun x => f a x = y), need D f k t x) ≤
      need D f k (t+1) y * k a := by
  apply (divide (pos a)).mp
  conv_rhs => rw [need]
  exact le_max_of_le_right (le_sup (f := fun i =>
    ((∑ x ∈ univ.filter (fun x => f i x = y), need D f k t x) + k i - 1) / k i) (mem_univ a))

def Covers (h : ℕ) := ∀ t s, 0 < need D f k t s → 1 ≤ need D f k h s

lemma delay : ∃ h, Covers D f k h := by
  classical
  have e (s : S) : ∃ n, ∀ t, 0 < need D f k t s → 1 ≤ need D f k n s := by
    by_cases h : ∃ t, 0 < need D f k t s
    · obtain ⟨t,ht⟩ := h; exact ⟨t,fun _ _ => ht⟩
    · exact ⟨0,fun t ht => False.elim (h ⟨t,ht⟩)⟩
  choose n hn using e
  exact ⟨univ.sup n,fun t s hs =>
    (hn s t hs).trans (grow D f k s (le_sup (f := n) (mem_univ s)))⟩

lemma sub (pos : ∀ a, 0 < k a) (start : D.Nonempty) {h} (all : Covers D f k h) :
    Subadditive (fun t => cost D f k (t+h)) := by
  intro m n
  let b := width D f k (m+h)
  have scaled (t : ℕ) (s : S) :
      need D f k (m+h+t) s ≤ b * need D f k (t+h) s := by
    induction t generalizing s with
    | zero =>
      rw [zero_add,add_zero]
      by_cases z : 0 < need D f k (m+h) s
      · exact (leWidth D f k _ _).trans (Nat.le_mul_of_pos_right _ (all _ _ z))
      · omega
    | succ t ih =>
      rw [← add_assoc,need, Nat.succ_add]
      refine max_le ((ih s).trans (Nat.mul_le_mul_left _ (grow D f k _ (Nat.le_succ _))))
        (Finset.sup_le_iff.mpr fun a _ => (divide (pos a)).mpr ?_)
      refine (sum_le_sum fun x _ => ih x).trans ?_
      rw [← mul_sum, mul_assoc]
      exact Nat.mul_le_mul_left _ (incoming D f k pos _ a s)
  have le : width D f k (m+n+h) ≤ width D f k (m+h) * width D f k (n+h) := by
    rw [show m+n+h = m+h+n by omega]
    exact Finset.sup_le_iff.mpr fun x _ =>
      (scaled n x).trans (Nat.mul_le_mul_left _ (leWidth D f k _ _))
  simp only [cost]
  have p (i) : (0:ℝ) < width D f k i := by exact_mod_cast positive D f k start i
  rw [← log_mul (p _).ne' (p _).ne']
  exact log_le_log (p _) (by exact_mod_cast le)

lemma shifted (h : ℕ) {c : ℝ} :
    Tendsto (fun t : ℕ => cost D f k (t+h) / t) atTop (𝓝 c) ↔ Rate D f k c := by
  have hh : Tendsto (fun t : ℕ => (t:ℝ) / (↑(t+h : ℕ) : ℝ)) atTop (𝓝 1) := by
    have u := (tendsto_const_nhds (x := (h:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have a := (tendsto_const_nhds (x := (1:ℝ))).div (tendsto_const_nhds.add u)
      (show (1:ℝ)+0 ≠ 0 by norm_num)
    simp only [add_zero, div_one] at a
    refine a.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
    simp only [Pi.div_apply,Nat.cast_add]
    have p : (0:ℝ) < t := by exact_mod_cast ht
    field_simp
  unfold Rate
  conv_rhs => rw [← tendsto_add_atTop_iff_nat h]
  constructor
  · intro a
    have v := a.mul hh
    rw [mul_one] at v
    refine v.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
    have p : (0:ℝ) < t := by exact_mod_cast ht
    simp only [Nat.cast_add]; field_simp
  intro a
  have v := a.div hh (by norm_num)
  rw [div_one] at v
  refine v.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have p : (0:ℝ) < t := by exact_mod_cast ht
  simp only [Pi.div_apply,Nat.cast_add]; field_simp

theorem exists_rate (pos : ∀ a, 0 < k a) (start : D.Nonempty) : ∃ c, Rate D f k c := by
  obtain ⟨h,all⟩ := delay D f k
  refine ⟨_, (shifted D f k h).mp ((sub D f k pos start all).tendsto_lim ?_)⟩
  exact ⟨0,by rintro _ ⟨t,rfl⟩; exact div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)⟩

variable (K : ℕ)

lemma sandwich (pos : ∀ a, 0 < k a) (pk : 0 < K) (t : ℕ) (s : S) :
    need D f (More k K) t s ≤ need D f k t s ∧
    need D f k t s ≤ K^t * need D f (More k K) t s := by
  have hp (a) : 0 < More k K a := Nat.mul_pos pk (pos a)
  induction t generalizing s with
  | zero => simp [need]
  | succ t ih =>
    constructor
    · conv_lhs => rw [need]
      refine max_le ((ih s).1.trans (grow D f k s (Nat.le_succ _)))
        (Finset.sup_le_iff.mpr fun a _ => (divide (hp a)).mpr ?_)
      exact (sum_le_sum fun i _ => (ih i).1).trans ((incoming D f k pos _ a s).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pk)))
    · conv_lhs => rw [need]
      refine max_le ((ih s).2.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ pk)
        (grow D f (More k K) s (Nat.le_succ _))))
        (Finset.sup_le_iff.mpr fun a _ => (divide (pos a)).mpr ?_)
      refine (sum_le_sum fun i _ => (ih i).2).trans ?_
      rw [← mul_sum,pow_succ]
      refine (Nat.mul_le_mul_left _ (incoming D f (More k K) hp _ a s)).trans ?_
      unfold More; exact le_of_eq (by ring)

lemma upper (pos : ∀ a, 0 < k a) (pk : 0 < K) {h} (all : Covers D f k h) (t : ℕ) :
    (width D f (More k K) t : ℝ) ≤
    ∑ i ∈ range (t+1), (width D f k (i+h) : ℝ) / K^i := by
  have pk' : (0:ℝ) < K := by exact_mod_cast pk
  let u (s : S) (i : ℕ) : ℝ := (need D f k (i+h) s : ℝ) / K^i
  have aux (t : ℕ) (s : S) :
      (need D f (More k K) t s : ℝ) ≤ ∑ i ∈ range (t+1), u s i := by
    induction t generalizing s with
    | zero =>
      simp only [u,sum_range_succ,sum_range_zero,zero_add,pow_zero,div_one,Nat.cast_le]
      exact (sandwich D f k K pos pk 0 s).1.trans (grow D f k s (Nat.zero_le h))
    | succ t ih =>
      by_cases active : 0 < need D f k (t+1) s
      swap
      · have z := (sandwich D f k K pos pk (t+1) s).1
        rw [show need D f (More k K) (t+1) s = 0 by omega,Nat.cast_zero]
        exact sum_nonneg fun i _ => by unfold u; positivity
      conv_lhs => rw [need]
      rw [Nat.cast_max,max_le_iff]
      refine ⟨(ih s).trans ?_,?_⟩
      · rw [sum_range_succ (u s) (t+1)]
        exact le_add_of_nonneg_right (by unfold u; positivity)
      by_cases btn : (univ : Finset I).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp btn,sup_empty,Nat.bot_eq_zero,Nat.cast_zero]
        exact sum_nonneg fun i _ => by unfold u; positivity
      obtain ⟨a,_,eq⟩ := exists_mem_eq_sup _ btn (fun a =>
        ((∑ x ∈ univ.filter (fun x => f a x = s), need D f (More k K) t x)
          + More k K a - 1) / More k K a)
      rw [eq,sum_range_succ']
      let pre := univ.filter fun x => f a x = s
      let N := ∑ x ∈ pre, need D f (More k K) t x
      let L := More k K a
      have lp : 0 < L := Nat.mul_pos pk (pos a)
      have lp' : (0:ℝ) < L := by exact_mod_cast lp
      have ceil : (↑((N+L-1)/L) : ℝ) ≤ (N:ℝ)/L + 1 := by
        have e : (↑((N+L-1)/L) : ℝ) * L ≤ N + (L : ℝ) := by
          exact_mod_cast (Nat.div_mul_le_self (N+L-1) L).trans (Nat.sub_le _ _)
        rw [← sub_le_iff_le_add,le_div_iff₀ lp']; linarith
      refine ceil.trans (add_le_add ?_ ?_)
      · rw [div_le_iff₀ lp']
        unfold N
        rw [Nat.cast_sum]
        refine (sum_le_sum (fun x _ => ih x)).trans ?_
        rw [sum_comm,sum_mul]
        apply sum_le_sum
        intro i _
        have inc : (∑ x ∈ pre, (need D f k (i+h) x : ℝ)) ≤
            (need D f k (i+h+1) s : ℝ) * k a := by
          rw [← Nat.cast_sum]; exact_mod_cast incoming D f k pos (i+h) a s
        unfold u L More
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [← div_eq_mul_inv,Nat.succ_add,pow_succ,Nat.cast_mul]
        refine (div_le_div_of_nonneg_right inc (by positivity : (0:ℝ) ≤ (K:ℝ)^i)).trans ?_
        exact le_of_eq (by field_simp)
      · simpa [u] using (show (1:ℝ) ≤ need D f k h s by exact_mod_cast all _ _ active)
  by_cases ne : (univ : Finset S).Nonempty
  · obtain ⟨s,_,eq⟩ := exists_mem_eq_sup _ ne (need D f (More k K) t)
    unfold width; rw [eq]
    exact (aux t s).trans (sum_le_sum fun i _ => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (leWidth D f k _ _)) (by positivity))
  · unfold width; rw [not_nonempty_iff_eq_empty.mp ne, sup_empty,Nat.bot_eq_zero,Nat.cast_zero]
    exact sum_nonneg fun i _ => by positivity


lemma geometric (r : ℝ) (hr : 0 < r) (lt : r < 1) (t : ℕ) :
    ∑ i ∈ range (t+1), r^i ≤ 1/(1-r) := by
  have h : (∑ i ∈ range (t+1), r^i)*(1-r) = 1-r^(t+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ _ (t+1),add_mul,ih,pow_succ _ (t+1)]
      ring
  rw [le_div_iff₀ (by linarith : 0 < 1-r), h]
  exact sub_le_self _ (by positivity)

lemma nn {c : ℝ} (e : Rate D f k c) : 0 ≤ c :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds e
    (fun _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))

lemma envelope (pos : ∀ a, 0 < k a) (pk : 0 < K) (start : D.Nonempty)
    {c b : ℝ} (e : Rate D f k c) (bp : 0 ≤ b) (lt : c - log K < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, (width D f (More k K) t : ℝ) ≤ C * exp (t*b) := by
  have kp : (0:ℝ) < K := by exact_mod_cast pk
  obtain ⟨a,ca,ab⟩ := exists_between (show c < b + log K by linarith)
  have ap := (nn D f k e).trans ca.le
  obtain ⟨h,all⟩ := delay D f k
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((shifted D f k h).mpr e).eventually (gt_mem_nhds ca))
  let M : ℝ := width D f k (N+h)
  have mp : 1 ≤ M := by unfold M; exact_mod_cast (show 1 ≤ width D f k (N+h) from positive D f k start _)
  have ub (i : ℕ) : (width D f k (i+h) : ℝ) ≤ M * exp (i*a) := by
    by_cases hi : N < i
    · have pi : (0:ℝ) < i := by exact_mod_cast (Nat.zero_lt_of_lt hi)
      have bnd := (div_lt_iff₀ pi).mp (hN i hi.le)
      rw [mul_comm] at bnd
      have pw : (0:ℝ) < width D f k (i+h) := by exact_mod_cast positive D f k start _
      exact ((log_lt_iff_lt_exp pw).mp bnd).le.trans (le_mul_of_one_le_left (exp_pos _).le mp)
    have g : width D f k (i+h) ≤ width D f k (N+h) :=
      Finset.sup_le_iff.mpr fun x _ => (grow D f k x (by omega : i+h ≤ N+h)).trans
        (leWidth D f k _ _)
    exact (Nat.cast_le.mpr g).trans (le_mul_of_one_le_right (by linarith : 0 ≤ M)
      (one_le_exp (by positivity)))
  let r := exp (a - log K - b)
  have rp : 0 < r := exp_pos _
  have lr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have dr : 0 < 1-r := sub_pos.mpr lr
  have mp' : 0 < M := by linarith
  refine ⟨M * (1/(1-r)),by positivity,fun t => (upper D f k K pos pk all t).trans ?_⟩
  calc
    _ ≤ ∑ i ∈ range (t+1), (M * exp (t*b)) * r^i := by
      apply sum_le_sum; intro i hi
      refine (div_le_div_of_nonneg_right (ub i) (by positivity : (0:ℝ) ≤ (K:ℝ)^i)).trans ?_
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (K:ℝ)^i)]
      unfold r
      rw [← exp_nat_mul, mul_assoc M (exp _) (exp _), ← exp_add]
      have id : (K:ℝ)^i = exp (i*log K) := by rw [exp_nat_mul, exp_log kp]
      rw [id, mul_assoc M, ← exp_add]
      have it : (i:ℝ) ≤ t := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) mp'.le
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (geometric r rp lr t)
        (by positivity : 0 ≤ M * exp (t*b))).trans ?_
      exact le_of_eq (by ring)

theorem scaling (pos : ∀ a, 0 < k a) (pk : 0 < K) (start : D.Nonempty) {c : ℝ}
    (e : Rate D f k c) : Rate D f (More k K) (max 0 (c-log K)) ∧
      (c < log K → ∃ W F, ∀ t, Works D f (More k K) W t F) := by
  have pp (a) : 0 < More k K a := Nat.mul_pos pk (pos _)
  have kp : (0:ℝ) < K := by exact_mod_cast pk
  obtain ⟨d,ed⟩ := exists_rate D f _ pp start
  have pw (t) : (0:ℝ) < width D f (More k K) t := by exact_mod_cast positive D f _ start _
  have lo : c ≤ log K + d := by
    refine le_of_tendsto_of_tendsto e (tendsto_const_nhds.add ed) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have l : width D f k t ≤ K^t * width D f (More k K) t :=
      Finset.sup_le_iff.mpr fun s _ => (sandwich D f k K pos pk t s).2.trans
        (Nat.mul_le_mul_left _ (leWidth D f _ _ _))
    have q : (0:ℝ) < width D f k t := by exact_mod_cast positive D f k start _
    have h := log_le_log q (show (width D f k t : ℝ) ≤ (K:ℝ)^t * width D f (More k K) t
      by exact_mod_cast l)
    rw [log_mul (by positivity) (pw _).ne',log_pow] at h
    have tp : (0:ℝ) < t := by exact_mod_cast ht
    refine (div_le_div_of_nonneg_right h tp.le).trans ?_
    unfold cost; field_simp; exact le_of_eq (by ring)
  have high : d ≤ max 0 (c-log K) := by
    by_contra! bad
    obtain ⟨b,lb,bd⟩ := exists_between bad
    obtain ⟨C,cp,top⟩ := envelope D f k K pos pk start e (le_max_left _ _ |>.trans lb.le)
      (lt_of_le_of_lt (le_max_right _ _) lb)
    have ub : d ≤ 0+b := by
      refine le_of_tendsto_of_tendsto ed
        (((tendsto_const_nhds (x := log C)).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).add tendsto_const_nhds) ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have tp : (0:ℝ) < t := by exact_mod_cast ht
      have h := log_le_log (pw t) (top t)
      rw [log_mul cp.ne' (exp_pos _).ne', log_exp] at h
      refine (div_le_div_of_nonneg_right h tp.le).trans ?_
      field_simp; exact le_of_eq (by ring)
    linarith
  refine ⟨(le_antisymm high (max_le (nn D f _ ed) (by linarith))) ▸ ed,?_⟩
  intro lt
  obtain ⟨C,_,bd⟩ := envelope D f k K pos pk start e le_rfl (sub_neg.mpr lt)
  obtain ⟨W,w⟩ := exists_nat_ge C
  have h (t : ℕ) : width D f (More k K) t ≤ W := by
    exact Nat.cast_le.mp (le_trans (by simpa using bd t) w)
  apply (criterion D f _ pp start).mpr
  obtain ⟨t,eq⟩ := stable D f (More k K) (W := W) fun i x =>
    (leWidth D f _ _ x).trans (h i)
  refine ⟨need D f (More k K) t,fun x hx => ?_,fun a y => ?_⟩
  · simpa [need,hx] using grow D f (More k K) x (Nat.zero_le t)
  · exact (incoming D f _ pp t a y).trans (Nat.mul_le_mul_right _ (eq y).le)

#print axioms exists_rate
#print axioms upper
#print axioms scaling
end DeskRate
end
