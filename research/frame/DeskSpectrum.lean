import DeskPolicy
import Mathlib.Analysis.Complex.Basic

/- A policy chooses one incoming row per destination, or retains
   its own coordinate. Restrict eigenvectors to the reachable support. -/
noncomputable section
open OutsideRoom DeskRate DeskThreshold DeskPolicy Finset Real
namespace DeskSpectrum
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def action (y : S) (i : Option I) (z : S → ℂ) : ℂ :=
  match i with
  | none => z y
  | some a => (∑ s ∈ univ.filter (fun s => f a s = y), z s) / k a

def Root (μ : ℂ) := ∃ (p : S → Option I) (z : S → ℂ), (∃ y, z y ≠ 0) ∧
  (∀ y, seed D f k y = 0 → z y = 0) ∧ (∀ y, action f k y (p y) z = μ * z y)

theorem attained (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) : Root D f k (exp c) := by
  rcases (DeskRate.nn D f k e).eq_or_lt with zero|pc
  · obtain ⟨s,hs⟩ := start
    have m := grow D f k s (Nat.zero_le (Fintype.card S))
    have l : 0 < seed D f k s := by
      unfold seed
      exact_mod_cast (show 0 < need D f k (Fintype.card S) s by simpa [need,hs] using m)
    exact ⟨fun _ => none, fun y => seed D f k y, ⟨s,by simp [l.ne']⟩,
      fun y dead => by simp [dead],fun y => by simp [action,← zero]⟩
  obtain ⟨w,nn,total,supp,eq⟩ := eigen D f k pos start e pc
  have somePos : ∃ s, w s ≠ 0 := by
    by_contra! h
    simp [h] at total
  have hit (y : S) : ∃ i, action f k y i (fun s => w s) = (exp c : ℂ) * w y := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => row f k y i w)
    have a := h.symm.trans (eq y)
    refine ⟨i,?_⟩
    cases i with
    | none =>
      have z : w y = 0 := (mul_eq_zero.mp a.symm).resolve_left (exp_pos _).ne'
      simp [action,z]
    | some i =>
      simp only [DeskPolicy.row] at a
      simp only [action]
      exact_mod_cast a
  choose p proof using hit
  obtain ⟨s,h⟩ := somePos
  exact ⟨p,fun y => w y,⟨s,by simp [h]⟩,fun y hy => by simp [supp y hy],proof⟩

theorem upper (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) {μ : ℂ} (h : Root D f k μ) : ‖μ‖ ≤ exp c := by
  obtain ⟨p,z,⟨t,zt⟩,supp,eq⟩ := h
  by_contra! gt
  have m := (one_le_exp (DeskRate.nn D f k e)).trans_lt gt
  obtain ⟨v,lo,pay⟩ := (DeskThreshold.finite D f k ‖μ‖ pos start m e).mpr
    ((lt_log_iff_exp_lt (by linarith)).mpr gt)
  have active (x) (hx : z x ≠ 0) : 0 < seed D f k x :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (fun h => hx (supp x h.symm))
  have pt := (active t zt).trans_le (lo t)
  let r (x : S) := ‖z x‖ / v x
  obtain ⟨y,_,big⟩ := exists_max_image univ r ⟨t,mem_univ _⟩
  have rp : 0 < r y := (div_pos (norm_pos_iff.mpr zt) pt).trans_le (big t (mem_univ _))
  have yn : z y ≠ 0 := by intro h; simp [r,h] at rp
  have small (x : S) : ‖z x‖ ≤ r y * v x := by
    by_cases h : z x = 0
    · rw [h,norm_zero]
      exact mul_nonneg rp.le ((Nat.cast_nonneg _).trans (lo x))
    exact (div_le_iff₀ ((active x h).trans_le (lo x))).mp (big x (mem_univ _))
  have same : r y * v y = ‖z y‖ := div_mul_cancel₀ _ ((active y yn).trans_le (lo y)).ne'
  have key := congrArg norm (eq y)
  rw [norm_mul] at key
  cases a : p y with
  | none =>
    rw [a,action] at key
    exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr yn) m).ne key
  | some i =>
    have kp : (0:ℝ) < k i := by exact_mod_cast pos i
    rw [a,action,norm_div,Complex.norm_natCast] at key
    have bound := (norm_sum_le (univ.filter (fun x => f i x = y)) z).trans
      (sum_le_sum fun x _ => small x)
    rw [← mul_sum] at bound
    have h := bound.trans (mul_le_mul_of_nonneg_left (pay i y) rp.le)
    have posGap := mul_pos (mul_pos rp (active y yn)) kp
    unfold seed at posGap
    rw [(div_eq_iff kp.ne').mp key] at h
    rw [← same] at h
    linarith

theorem maximum (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) :
    IsGreatest {r : ℝ | ∃ μ : ℂ, Root D f k μ ∧ r = ‖μ‖} (exp c) :=
  ⟨⟨exp c,attained D f k pos start e,by simp⟩,
    by rintro _ ⟨μ,r,rfl⟩; exact upper D f k pos start e r⟩
end DeskSpectrum
#print axioms DeskSpectrum.attained
#print axioms DeskSpectrum.upper
#print axioms DeskSpectrum.maximum
