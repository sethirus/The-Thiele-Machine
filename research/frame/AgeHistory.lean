import AgeEcho

noncomputable section
open Finset Filter AgeEcho AgeChannel
open scoped Topology
namespace AgeHistory
variable {S F : Type} [Fintype S]
variable (A : F → (S → ℝ) → S → ℝ)

def back : ℕ → (ℕ → F) → (S → ℝ) → S → ℝ
  | 0, _, p => p
  | n+1, h, p => A (h 0) (back n (fun i => h (i+1)) p)

theorem valid (law : ∀ z p, Law p → Law (A z p))
    (n : ℕ) (h : ℕ → F) {p : S → ℝ} (hp : Law p) :
    Law (back A n h p) := by
  induction n generalizing h with
  | zero => exact hp
  | succ n ih => exact law _ _ (ih _)

theorem recent (law : ∀ z p, Law p → Law (A z p))
    {r : ℝ} (hr : 0 ≤ r)
    (con : ∀ z p v, Law p → Law v → gap (A z p) (A z v) ≤ r * gap p v)
    (n m : ℕ) (later : n ≤ m) (h : ℕ → F) {p v : S → ℝ} (hp : Law p) (hv : Law v) :
    gap (back A m h p) (back A n h v) ≤ r^n * 2 := by
  induction n generalizing m h with
  | zero =>
    have t := valid A law m h hp
    simp only [back,pow_zero,one_mul,gap]
    calc
      _ ≤ ∑ i, (back A m h p i + v i) := by
        apply sum_le_sum
        intro i _
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (t.1 i),abs_of_nonneg (hv.1 i)])
      _ = _ := by rw [sum_add_distrib,t.2,hv.2]; norm_num
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [back,back,pow_succ',mul_assoc]
      exact (con _ _ _ (valid A law _ _ hp) (valid A law _ _ hv)).trans
        (mul_le_mul_of_nonneg_left (ih _ (by omega) _) hr)

theorem echo (law : ∀ z p, Law p → Law (A z p))
    {r : ℝ} (hr : 0 ≤ r) (lt : r < 1)
    (con : ∀ z p v, Law p → Law v → gap (A z p) (A z v) ≤ r * gap p v)
    (h : ℕ → F) {p : S → ℝ} (hp : Law p) :
    ∃ w, Law w ∧ ∀ v : ℕ → S → ℝ, (∀ n, Law (v n)) →
      ∀ i, Tendsto (fun n => back A n h (v n) i) atTop (𝓝 (w i)) := by
  have tend : Tendsto (fun n : ℕ => r^n*2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr lt).mul_const 2
  have single (i : S) (n m : ℕ) (le : n ≤ m) {v : S → ℝ} (hv : Law v) :
      dist (back A m h v i) (back A n h p i) ≤ r^n*2 := by
    rw [Real.dist_eq]
    exact (single_le_sum (f := fun j => |back A m h v j - back A n h p j|)
      (fun _ _ => abs_nonneg _) (mem_univ i)).trans (recent A law hr con n m le h hv hp)
  have c (i : S) : CauchySeq (fun n => back A n h p i) := by
    refine Metric.cauchySeq_iff'.mpr (fun ε e => ?_)
    obtain ⟨N,hn⟩ := (tend.eventually (gt_mem_nhds e)).exists
    exact ⟨N,fun n hn' => (single i _ _ hn' hp).trans_lt hn⟩
  choose w hw using fun i => cauchySeq_tendsto_of_complete (c i)
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · exact fun i => ge_of_tendsto (hw i) (.of_forall fun n => (valid A law n h hp).1 i)
  · have e := tendsto_finset_sum univ (fun i _ => hw i)
    have f : (fun n => ∑ i, back A n h p i) = fun _ => (1:ℝ) := by
      funext n
      exact (valid A law n h hp).2
    rw [f] at e
    exact tendsto_nhds_unique e tendsto_const_nhds
  · intro v hv i
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have p2 := half_pos e
    filter_upwards [tend.eventually (gt_mem_nhds p2),Metric.tendsto_nhds.mp (hw i) _ p2]
      with n hn tn
    exact (dist_triangle _ (back A n h p i) _).trans_lt
      ((add_lt_add ((single i n n le_rfl (hv n)).trans_lt hn) tn).trans_eq (add_halves ε))

/- The zero index of the history always means the most recent
   delivery. The distribution at the distant end can vary with n. -/
theorem reservoir {I R : Type} [Fintype F] [DecidableEq F] [Fintype R]
    [Fintype I] [DecidableEq I] {q : ℝ} (lo : 0 < q) (hi : q < 1)
    (bits : F × R ≃ (I → Bool)) (g : Equiv.Perm (F × R))
    (h : ℕ → F) {p : F × R → ℝ} (hp : Law p) :
    ∃ w, Law w ∧ ∀ v : ℕ → F × R → ℝ, (∀ n, Law (v n)) →
      ∀ i, Tendsto (fun n => back (step q bits g) n h (v n) i) atTop (𝓝 (w i)) :=
  echo _ (fun z _ a => mass lo hi bits g z a) (span lo hi I).1 (span lo hi I).2
    (fun z _ _ a b => contract lo hi bits g z a b) h hp

#print axioms valid
#print axioms recent
#print axioms echo
#print axioms reservoir
end AgeHistory
