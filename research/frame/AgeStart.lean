import AgeState
import AgeDecay
import AgeHistory

/- Start at any density matrix, even a different one at each horizon.
   Its ordinary probability law gives exactly the same diagonal at
   every tick. Every other entry decays uniformly in the initial state. -/
noncomputable section
open Matrix Finset Filter AgeChannel AgeState AgeNoise AgeDecay AgeHistory
open scoped Topology
namespace AgeStart
variable {I F R : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype I]
variable {q : ℝ}
variable (bits : F × R ≃ (I → Bool)) (g : Equiv.Perm (F × R))

theorem subtract (q : ℝ) (z : F) (M N : Box F R) :
    tick q bits g z (M - N) = tick q bits g z M - tick q bits g z N := by
  have r : install z (M-N) = install z M - install z N := by
    ext x y
    simp only [install,of_apply,sub_apply,sum_sub_distrib]
    split <;> simp
  unfold tick
  rw [r,Matrix.mul_sub,Matrix.sub_mul]
  ext x y
  simp only [layer,of_apply,sub_apply,sub_mul,sum_sub_distrib]

def history (q : ℝ) : ℕ → (ℕ → F) → Box F R → Box F R
  | 0, _, M => M
  | n+1, h, M => tick q bits g (h 0) (history q n (fun i => h (i+1)) M)

def resid (q : ℝ) (n : ℕ) (h : ℕ → F) (M : Box F R) :=
  history bits g q n h M - classical (back (step q bits g) n h (diagLaw M))

variable [DecidableEq I]
theorem follow (lo : 0 < q) (hi : q < 1) (n : ℕ) (h : ℕ → F)
    {M : Box F R} (ok : density M) :
    hollow (resid bits g q n h M) ∧ mass (resid bits g q n h M) ≤
      q^n * ((Fintype.card (F × R) : ℝ) * Fintype.card (F × R)) := by
  induction n generalizing h with
  | zero =>
    obtain ⟨_,d,b⟩ := entries ok
    simp only [resid,history,back,pow_zero,one_mul]
    constructor
    · intro a
      rw [sub_apply,classical,Matrix.diagonal_apply_eq,sub_eq_zero]
      exact d a
    · have u (i j : F × R) : ‖(M-classical (diagLaw M)) i j‖ ≤ 1 := by
        by_cases e : i=j
        · subst j
          rw [sub_apply,classical,Matrix.diagonal_apply_eq,← d,sub_self,norm_zero]
          norm_num
        · simpa [classical,diagonal_apply,e] using b i j
      calc
        _ ≤ ∑ _ : F × R, ∑ _ : F × R, (1:ℝ) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => u i j
        _ = _ := by simp
  | succ n ih =>
    have r : resid bits g q (n+1) h M =
        tick q bits g (h 0) (resid bits g q n (fun i => h (i+1)) M) := by
      simp only [resid,subtract,match_step,history,back]
    rw [r,pow_succ',mul_assoc]
    obtain ⟨s,t⟩ := ih (fun i => h (i+1))
    obtain ⟨u,v⟩ := tick_bound lo hi bits g (h 0) s
    exact ⟨u,v.trans (mul_le_mul_of_nonneg_left t lo.le)⟩

theorem distance (lo : 0 < q) (hi : q < 1) (n : ℕ) (h : ℕ → F)
    {M : Box F R} (ok : density M) (a b : F × R) :
    dist (history bits g q n h M a b)
      (classical (back (step q bits g) n h (diagLaw M)) a b) ≤
      q^n * ((Fintype.card (F × R) : ℝ) * Fintype.card (F × R)) := by
  rw [dist_eq_norm]
  exact (AgeDecay.one (resid bits g q n h M) a b).trans (follow bits g lo hi n h ok).2

theorem reservoir (lo : 0 < q) (hi : q < 1) (h : ℕ → F) :
    ∃ w, AgeEcho.Law w ∧ ∀ M : ℕ → Box F R, (∀ n, density (M n)) →
      ∀ a b, Tendsto (fun n => history bits g q n h (M n) a b) atTop (𝓝 (classical w a b)) := by
  let seed := bits.symm (fun _ => false)
  have law : AgeEcho.Law (fun x => if x = seed then 1 else 0) := by
    exact ⟨fun i => by by_cases e : i = seed <;> simp [e], by simp⟩
  obtain ⟨w,p,e⟩ := AgeHistory.reservoir lo hi bits g h law
  refine ⟨w,p,fun M ok a b => ?_⟩
  have t := e (fun n => diagLaw (M n)) (fun n => (entries (ok n)).1) a
  let B (n : ℕ) := classical (back (step q bits g) n h (diagLaw (M n))) a b
  have gB : Tendsto B atTop (𝓝 (classical w a b)) := by
    by_cases l : a=b
    · subst b
      simpa only [B,classical,diagonal_apply_eq] using (Complex.continuous_ofReal.tendsto _).comp t
    · simp [B,classical,l]
  let d := (Fintype.card (F × R) : ℝ) * Fintype.card (F × R)
  have s : Tendsto (fun n : ℕ => q^n*d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one lo.le hi).mul_const d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have p2 := half_pos he
  filter_upwards [s.eventually (gt_mem_nhds p2),Metric.tendsto_nhds.mp gB _ p2]
    with n hn tn
  exact (dist_triangle _ (B n) _).trans_lt ((add_lt_add
    ((distance bits g lo hi n h (ok n) a b).trans_lt hn) tn).trans_eq (add_halves ε))

#print axioms subtract
#print axioms follow
#print axioms distance
#print axioms reservoir
end AgeStart
