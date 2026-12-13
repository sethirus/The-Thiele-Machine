import ThieleBook.DomeFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Norton's dome, end to end

This file proves row 84b in Lean alone. It defines the equation of motion of
Norton's dome, proves energy conservation, global existence and uniqueness of
the motion from every start of nonzero energy, the description and zero area
of the zero-energy set, the two balls that merge at the summit, and, with
`DomeArea.dome_flow_area`, that the resulting flow preserves planar area off
the zero-energy set.
-/

open Set MeasureTheory Filter Topology
noncomputable section
namespace DomeArea

/-- The force on Norton's dome, `sgn(x) √|x|`, the slope of `potential`. -/
def force (x : ℝ) : ℝ := if x < 0 then -Real.sqrt (-x) else Real.sqrt x

/-- A motion of the dome: position `(γ t).1`, velocity `(γ t).2`, and
    acceleration given by the force, at every real time. -/
def IsMotion (γ : ℝ → Plane) : Prop :=
  ∀ t, HasDerivAt (fun s => (γ s).1) (γ t).2 t ∧
    HasDerivAt (fun s => (γ s).2) (force (γ t).1) t

/-! ## The potential and conservation of energy -/

private theorem cube_half {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y => (2/3:ℝ) * y * Real.sqrt y) (Real.sqrt u) u := by
  have hs := Real.sqrt_pos.2 hu
  have sq := Real.sq_sqrt hu.le
  have h := ((hasDerivAt_id u).const_mul (2/3:ℝ)).mul (Real.hasDerivAt_sqrt hu.ne')
  convert h using 1
  field_simp
  simp only [id]
  nlinarith

theorem potential_deriv (x : ℝ) : HasDerivAt potential (force x) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have h := (cube_half (u := -x) (by linarith)).comp x (hasDerivAt_neg x)
    have e : (fun y => (2/3:ℝ) * y * Real.sqrt y) ∘ (fun y => -y) =ᶠ[𝓝 x] potential := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [potential, abs_of_neg hy]
    convert h.congr_of_eventuallyEq e.symm using 1
    simp [force, hx]
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hb : Metric.ball (0:ℝ) ((3*c/2)^2) ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hb] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have h0 : potential 0 = 0 := by simp [potential]
    have f0 : force 0 = 0 := by simp [force]
    rw [h0, f0, smul_zero, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (potential_nonneg y)]
    have hs : Real.sqrt |y| ≤ 3*c/2 := by
      calc Real.sqrt |y| ≤ Real.sqrt ((3*c/2)^2) := Real.sqrt_le_sqrt hy.le
        _ = 3*c/2 := Real.sqrt_sq (by positivity)
    unfold potential
    nlinarith [abs_nonneg y, Real.sqrt_nonneg |y|]
  · have h := cube_half hx
    have e : (fun y => (2/3:ℝ) * y * Real.sqrt y) =ᶠ[𝓝 x] potential := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [potential, abs_of_pos hy]
    convert h.congr_of_eventuallyEq e.symm using 1
    simp [force, not_lt.2 hx.le]

/-- Energy is constant along every motion. -/
theorem conserved {γ : ℝ → Plane} (hγ : IsMotion γ) (t : ℝ) : energy (γ t) = energy (γ 0) := by
  have d (s : ℝ) : HasDerivAt (fun s => energy (γ s)) 0 s := by
    have h1 := ((hγ s).2.pow 2).div_const 2
    have h2 := (potential_deriv (γ s).1).comp s (hγ s).1
    convert h1.sub h2 using 1
    simp
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- A start that reaches or leaves the summit at rest has zero energy. -/
theorem summit_zero_energy {γ : ℝ → Plane} (hγ : IsMotion γ) {t₀ : ℝ} (h : γ t₀ = (0,0))
    (t : ℝ) : energy (γ t) = 0 := by
  rw [conserved hγ t, ← conserved hγ t₀, h]
  simp [energy, potential]

/-! ## The zero-energy set: four curves of zero area -/

/-- The four exceptional curves `p = ±√(2V(q))`, on either side of the summit. -/
def summitCurve (i j : Bool) : Set Plane :=
  {z | 0 ≤ orientation i * z.1 ∧ z.2 = orientation j * vpos z.1 0}

private theorem zero_energy_iff (z : Plane) : energy z = 0 ↔ |z.2| = vpos z.1 0 := by
  constructor
  · intro h
    have := plus_root z.1 z.2
    rw [show ((z.1, z.2) : Plane) = z from rfl, h] at this
    exact this.symm
  · intro h
    have sq := Real.sq_sqrt (show 0 ≤ 2*(0 + potential z.1) by linarith [potential_nonneg z.1])
    have a : z.2^2 = |z.2|^2 := (sq_abs _).symm
    unfold energy
    rw [a, h]
    unfold vpos
    rw [sq]
    ring

theorem exceptional_curves : {z : Plane | energy z = 0} = ⋃ i, ⋃ j, summitCurve i j := by
  ext ⟨q, p⟩
  simp only [mem_setOf_eq, mem_iUnion, summitCurve, zero_energy_iff]
  constructor
  · intro h
    refine ⟨decide (0 ≤ q), decide (0 ≤ p), ?_, ?_⟩
    · by_cases hq : 0 ≤ q
      · simp [orientation, hq]
      · simp [orientation, hq]; linarith
    · by_cases hp : 0 ≤ p
      · simp [orientation, hp, ← h, abs_of_nonneg hp]
      · simp [orientation, hp, ← h, abs_of_neg (lt_of_not_ge hp)]
  · rintro ⟨i, j, _, hp⟩
    rw [hp, abs_mul, abs_orientation, one_mul]
    exact abs_of_nonneg (Real.sqrt_nonneg _)

theorem exceptional_null : volume {z : Plane | energy z = 0} = 0 := by
  have hc : Continuous energy := by unfold energy potential; fun_prop
  have hs : MeasurableSet {z : Plane | energy z = 0} :=
    (isClosed_eq hc continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hs]
  refine Eventually.of_forall fun q => ?_
  have sub : Prod.mk q ⁻¹' {z : Plane | energy z = 0} ⊆ {vpos q 0, -vpos q 0} := by
    intro p hp
    have h := (zero_energy_iff (q,p)).1 hp
    dsimp only at h
    rcases le_or_gt 0 p with hp0|hp0
    · left; rw [← h, abs_of_nonneg hp0]
    · right; rw [← h, abs_of_neg hp0, neg_neg]; exact Set.mem_singleton p
  exact measure_mono_null sub ((Set.toFinite _).measure_zero _)

/-! ## Signs, clocks and the inverse clock -/

private theorem keeps_sign {f g : ℝ → ℝ} (hf : Continuous f) (hg : ∀ t, 0 < g t)
    (habs : ∀ t, |f t| = g t) (b : Bool) (h0 : f 0 = orientation b * g 0) (t : ℝ) :
    f t = orientation b * g t := by
  by_contra hne
  have ht : f t = -(orientation b * g t) := by
    rcases (abs_eq (hg t).le).1 (habs t) with h|h <;> cases b <;>
      simp [orientation] at h hne ⊢ <;> first | exact absurd h hne | linarith
  have mem : (0:ℝ) ∈ uIcc (f 0) (f t) := by
    rw [h0, ht, mem_uIcc]
    have := hg 0; have := hg t
    cases b <;> simp [orientation] <;> first | (left; constructor <;> linarith) |
      (right; constructor <;> linarith)
  obtain ⟨c, _, hc⟩ := intermediate_value_uIcc hf.continuousOn mem
  have := habs c
  rw [hc, abs_zero] at this
  exact (hg c).ne this

private theorem motion_continuous {γ : ℝ → Plane} (hγ : IsMotion γ) :
    Continuous (fun s => (γ s).1) ∧ Continuous (fun s => (γ s).2) :=
  ⟨continuous_iff_continuousAt.2 fun s => (hγ s).1.continuousAt,
   continuous_iff_continuousAt.2 fun s => (hγ s).2.continuousAt⟩

private theorem plus_cont {e : ℝ} (he : 0 < e) : Continuous (fun u => (vpos u e)⁻¹) :=
  Continuous.inv₀ (by unfold vpos potential; fun_prop) (fun u => (pos_speed u he).ne')

private theorem minus_cont {e : ℝ} (he : e < 0) : Continuous (fun u => (vneg u e)⁻¹) :=
  Continuous.inv₀ (by unfold vneg arg; fun_prop (disch := norm_num))
    (fun u => (Real.rpow_pos_of_pos (neg_arg u he) _).ne')

private theorem clock_mono {w : ℝ → ℝ → ℝ} {e : ℝ} (hc : Continuous (fun u => w u e))
    (hp : ∀ u, 0 < w u e) : StrictMono (clock w e) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(clock_derivative hc u).deriv]
  exact hp u

private theorem plus_mono {e : ℝ} (he : 0 < e) :
    StrictMono (clock (fun u h => (vpos u h)⁻¹) e) :=
  clock_mono (plus_cont he) (fun u => inv_pos.2 (pos_speed u he))

private theorem minus_mono {e : ℝ} (he : e < 0) :
    StrictMono (clock (fun u h => (vneg u h)⁻¹) e) :=
  clock_mono (minus_cont he) (fun u => inv_pos.2 (Real.rpow_pos_of_pos (neg_arg u he) _))

/-- With speed at most linear in position, the clock `∫ 1/v` grows without bound. -/
private theorem clock_tends (w : ℝ → ℝ) (hw : Continuous w) (K : ℝ) (hK : 0 < K)
    (low : ∀ x, 1 / (K * (1 + |x|)) ≤ w x) :
    Tendsto (fun u => ∫ x in (0:ℝ)..u, w x) atTop atTop := by
  have lim : Tendsto (fun u : ℝ => Real.log (1 + u) / K) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).atTop_div_const hK
  refine tendsto_atTop_mono' atTop ?_ lim
  filter_upwards [eventually_ge_atTop 0] with u hu
  have hd : ∀ x ∈ uIcc (0:ℝ) u, HasDerivAt (fun x => Real.log (1 + x) / K)
      (1 / (K * (1 + |x|))) x := by
    intro x hx
    rw [uIcc_of_le hu] at hx
    have h1 : (0:ℝ) < 1 + x := by linarith [hx.1]
    have h := (((hasDerivAt_id x).const_add 1).log h1.ne').div_const K
    convert h using 1
    simp only [id]
    rw [abs_of_nonneg hx.1]
    field_simp
  have cont : Continuous (fun x : ℝ => 1 / (K * (1 + |x|))) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro x; positivity
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont.intervalIntegrable 0 u)
  simp only [add_zero, Real.log_one, zero_div, sub_zero] at eq
  rw [← eq]
  exact intervalIntegral.integral_mono_on hu (cont.intervalIntegrable 0 u)
    (hw.intervalIntegrable 0 u) (fun x _ => low x)

private theorem clock_onto (w : ℝ → ℝ) (hw : Continuous w) (K : ℝ) (hK : 0 < K)
    (low : ∀ x, 1 / (K * (1 + |x|)) ≤ w x) :
    Function.Surjective (fun u => ∫ x in (0:ℝ)..u, w x) := by
  have hc : Continuous (fun u => ∫ x in (0:ℝ)..u, w x) :=
    continuous_iff_continuousAt.2 fun u =>
      (clock_derivative (w := fun x _ => w x) (E := 0) hw u).continuousAt
  have top := clock_tends w hw K hK low
  have neg := clock_tends (fun x => w (-x)) (hw.comp continuous_neg) K hK
    (fun x => by simpa [abs_neg] using low (-x))
  have flip (u : ℝ) : ∫ x in (0:ℝ)..(-u), w x = -∫ x in (0:ℝ)..u, w (-x) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have bot : Tendsto (fun u => ∫ x in (0:ℝ)..u, w x) atBot atBot := by
    have h : Tendsto (fun u => ∫ x in (0:ℝ)..(-u), w x) atTop atBot := by
      simp only [flip]
      exact tendsto_neg_atTop_atBot.comp neg
    exact (h.comp tendsto_neg_atBot_atTop).congr (fun u => by simp)
  exact hc.surjective top bot

/-- Global solution of `x' = s v(x)` through any point, by inverting the clock. -/
private theorem clock_motion (v : ℝ → ℝ) (hv : Continuous v) (pos : ∀ x, 0 < v x)
    (K : ℝ) (hK : 0 < K) (growth : ∀ x, v x ≤ K * (1 + |x|)) (s x0 : ℝ) :
    ∃ x : ℝ → ℝ, x 0 = x0 ∧ ∀ t, HasDerivAt x (s * v (x t)) t := by
  let w := fun y => (v y)⁻¹
  have hw : Continuous w := hv.inv₀ (fun y => (pos y).ne')
  let C := fun u => ∫ y in (0:ℝ)..u, w y
  have hC (u : ℝ) : HasDerivAt C (w u) u := clock_derivative (w := fun y _ => w y) (E := 0) hw u
  have mono : StrictMono C := by
    apply strictMono_of_deriv_pos
    intro u
    rw [(hC u).deriv]
    exact inv_pos.2 (pos u)
  have low (x : ℝ) : 1 / (K * (1 + |x|)) ≤ w x := by
    show 1 / (K * (1 + |x|)) ≤ (v x)⁻¹
    rw [← one_div]
    exact one_div_le_one_div_of_le (pos x) (growth x)
  have surj : Function.Surjective C := clock_onto w hw K hK low
  let e := StrictMono.orderIsoOfSurjective C mono surj
  refine ⟨fun t => e.symm (C x0 + s * t), by simp [e], fun t => ?_⟩
  have inv (y : ℝ) : HasDerivAt e.symm (v (e.symm y)) y := by
    have h := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hC (e.symm y))
      (inv_pos.2 (pos _)).ne' (Eventually.of_forall fun y => e.apply_symm_apply y)
    simpa [w] using h
  have lin : HasDerivAt (fun t : ℝ => C x0 + s * t) s t := by
    simpa using ((hasDerivAt_id t).const_mul s).const_add (C x0)
  have h := (inv (C x0 + s * t)).comp t lin
  convert h using 1
  ring

/-! ## Motions of positive and negative energy -/

private theorem vpos_deriv (x : ℝ) {e : ℝ} (he : 0 < e) :
    HasDerivAt (fun y => vpos y e) (force x / vpos x e) x := by
  have pos : 0 < 2 * (e + potential x) := by linarith [potential_nonneg x]
  have h := (((potential_deriv x).const_add e).const_mul 2).sqrt pos.ne'
  convert h using 1
  unfold vpos
  field_simp

private theorem plus_growth {e : ℝ} (he : 0 < e) (y : ℝ) : vpos y e ≤ (e + 2) * (1 + |y|) := by
  have a0 := abs_nonneg y
  have s0 := Real.sqrt_nonneg |y|
  have s2 := Real.sq_sqrt a0
  have sl : Real.sqrt |y| ≤ 1 + |y| := by nlinarith
  have vl : potential y ≤ (2/3) * |y| * (1 + |y|) := by
    unfold potential; nlinarith
  have h1 : 4*e+4 ≤ (e+2)^2 := by nlinarith [sq_nonneg e]
  have h2 : 1 + |y| + |y|^2 ≤ (1+|y|)^2 := by nlinarith
  have h3 : (4*e+4)*(1+|y|+|y|^2) ≤ (e+2)^2*(1+|y|)^2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have bound : 2 * (e + potential y) ≤ ((e + 2) * (1 + |y|))^2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg he.le (add_nonneg a0 (sq_nonneg |y|))]
  calc vpos y e ≤ Real.sqrt (((e + 2) * (1 + |y|))^2) := Real.sqrt_le_sqrt bound
    _ = (e + 2) * (1 + |y|) := Real.sqrt_sq (by positivity)

theorem plus_motion (b : Bool) (q e : ℝ) (he : 0 < e) :
    ∃ γ : ℝ → Plane, IsMotion γ ∧ γ 0 = plusChart (orientation b) (q, e) := by
  have hv : Continuous (fun y => vpos y e) := by unfold vpos potential; fun_prop
  obtain ⟨x, x0, hx⟩ := clock_motion (fun y => vpos y e) hv (fun y => pos_speed y he)
    (e + 2) (by linarith) (plus_growth he) (orientation b) q
  refine ⟨fun t => plusChart (orientation b) (x t, e), fun t => ⟨hx t, ?_⟩, by simp only [x0]⟩
  have h := ((vpos_deriv (x t) he).comp t (hx t)).const_mul (orientation b)
  change HasDerivAt (fun s => orientation b * vpos (x s) e) (force (x t)) t
  convert h using 1
  have := pos_speed (x t) he
  field_simp
  rw [square_orientation, mul_one]

private theorem force_signed (b : Bool) {y : ℝ} (hy : 0 < y) :
    force (orientation b * y ^ (2/3:ℝ)) = orientation b * y ^ (1/3:ℝ) := by
  have z0 := Real.rpow_pos_of_pos hy (1/3:ℝ)
  have sq : y ^ (2/3:ℝ) = (y ^ (1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  rw [sq]
  cases b
  · have : -(y ^ (1/3:ℝ))^2 < 0 := by nlinarith
    simp only [orientation, Bool.false_eq_true, if_false, neg_one_mul, force, this, if_true,
      neg_neg, Real.sqrt_sq z0.le]
  · have : ¬ (y ^ (1/3:ℝ))^2 < 0 := by nlinarith
    simp only [orientation, if_true, one_mul, force, this, if_false, Real.sqrt_sq z0.le]

private theorem minus_growth {e : ℝ} (he : e < 0) (y : ℝ) : vneg y e ≤ (2 - e) * (1 + |y|) := by
  have a0 := abs_nonneg y
  have k0 : 0 ≤ (2 - e) * (1 + |y|) := by nlinarith
  have h1 : 1 + |y|^2 ≤ (1 + |y|)^3 := by nlinarith [pow_two_nonneg |y|]
  have h2 : 8 - 12 * e ≤ (2 - e)^3 := by nlinarith [pow_two_nonneg e]
  have prod : (8 - 12 * e) * (1 + |y|^2) ≤ (2 - e)^3 * (1 + |y|)^3 :=
    mul_le_mul h2 h1 (by positivity) (by nlinarith)
  have bound : arg y e ≤ ((2 - e) * (1 + |y|))^3 := by
    unfold arg
    rw [mul_pow]
    have : y^2 = |y|^2 := (sq_abs y).symm
    nlinarith
  calc vneg y e = arg y e ^ (1/3:ℝ) := rfl
    _ ≤ (((2 - e) * (1 + |y|))^3) ^ (1/3:ℝ) :=
        Real.rpow_le_rpow (neg_arg y he).le bound (by norm_num)
    _ = (2 - e) * (1 + |y|) := by
        rw [show (1/3:ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast k0 (by norm_num)

theorem minus_motion (b : Bool) (p e : ℝ) (he : e < 0) :
    ∃ γ : ℝ → Plane, IsMotion γ ∧ γ 0 = minusChart (orientation b) (p, e) := by
  have hv : Continuous (fun y => vneg y e) := by unfold vneg arg; fun_prop (disch := norm_num)
  obtain ⟨y, y0, hy⟩ := clock_motion (fun u => vneg u e) hv
    (fun u => Real.rpow_pos_of_pos (neg_arg u he) _) (2 - e) (by linarith) (minus_growth he)
    (orientation b) p
  refine ⟨fun t => minusChart (orientation b) (y t, e), fun t => ⟨?_, ?_⟩, by simp only [y0]⟩
  · change HasDerivAt (fun s => orientation b * arg (y s) e ^ (2/3:ℝ)) (y t) t
    have A := neg_arg (y t) he
    have ha : HasDerivAt (fun s => arg (y s) e)
        ((3/2:ℝ) * y t * (orientation b * vneg (y t) e)) t := by
      have h := ((((hy t).pow 2).div_const 2).sub_const e).const_mul (3/2:ℝ)
      convert h using 1
      simp only [Nat.cast_ofNat]
      ring
    have h := (ha.rpow_const (p := (2/3:ℝ)) (Or.inl A.ne')).const_mul (orientation b)
    convert h using 1
    have cancel : arg (y t) e ^ (1/3:ℝ) * arg (y t) e ^ (2/3 - 1 : ℝ) = 1 := by
      rw [← Real.rpow_add A]; norm_num
    have sq := square_orientation b
    unfold vneg
    linear_combination (-(y t)) * cancel - y t * arg (y t) e ^ (1/3:ℝ) *
      arg (y t) e ^ (2/3 - 1 : ℝ) * sq
  · change HasDerivAt y (force (orientation b * arg (y t) e ^ (2/3:ℝ))) t
    rw [force_signed b (neg_arg (y t) he)]
    exact hy t

/-- On a positive-energy branch every motion keeps its branch and runs its
    clock at unit rate in the direction of its velocity. -/
theorem plus_char {γ : ℝ → Plane} (hγ : IsMotion γ) (b : Bool) (q e : ℝ) (he : 0 < e)
    (h0 : γ 0 = plusChart (orientation b) (q, e)) (t : ℝ) :
    γ t = plusChart (orientation b) ((γ t).1, e) ∧
    clock (fun u h => (vpos u h)⁻¹) e (γ t).1 =
      orientation b * t + clock (fun u h => (vpos u h)⁻¹) e q := by
  have en (s : ℝ) : energy (γ s) = e := by
    rw [conserved hγ s, h0, plus_energy b q e he]
  have ab (s : ℝ) : |(γ s).2| = vpos (γ s).1 e := by
    rw [← en s]; exact (plus_root _ _).symm
  have q0 : (γ 0).1 = q := by rw [h0]; rfl
  have sgn := keeps_sign (motion_continuous hγ).2 (fun s => pos_speed (γ s).1 he) ab b
    (by rw [h0]; rfl)
  have branch (s : ℝ) : γ s = plusChart (orientation b) ((γ s).1, e) :=
    Prod.ext rfl (sgn s)
  refine ⟨branch t, ?_⟩
  have d (s : ℝ) : HasDerivAt (fun s => clock (fun u h => (vpos u h)⁻¹) e (γ s).1 -
      orientation b * s) 0 s := by
    have h := ((clock_derivative (w := fun u h => (vpos u h)⁻¹) (E := e) (plus_cont he) (γ s).1).comp s (hγ s).1).sub
      ((hasDerivAt_id s).const_mul (orientation b))
    convert h using 1
    rw [sgn s]
    have := pos_speed (γ s).1 he
    field_simp
    simp
  have k := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [mul_zero, sub_zero, q0] at k
  linarith

/-- On a negative-energy branch every motion keeps its side of the summit and
    runs the momentum clock at unit rate. -/
theorem minus_char {γ : ℝ → Plane} (hγ : IsMotion γ) (b : Bool) (p e : ℝ) (he : e < 0)
    (h0 : γ 0 = minusChart (orientation b) (p, e)) (t : ℝ) :
    γ t = minusChart (orientation b) ((γ t).2, e) ∧
    clock (fun u h => (vneg u h)⁻¹) e (γ t).2 =
      orientation b * t + clock (fun u h => (vneg u h)⁻¹) e p := by
  have en (s : ℝ) : energy (γ s) = e := by
    rw [conserved hγ s, h0, minus_energy b p e he]
  have ab (s : ℝ) : |(γ s).1| = arg (γ s).2 e ^ (2/3:ℝ) := by
    rw [← en s]; exact (minus_root _ _).symm
  have p0 : (γ 0).2 = p := by rw [h0]; rfl
  have sgn := keeps_sign (motion_continuous hγ).1
    (fun s => Real.rpow_pos_of_pos (neg_arg (γ s).2 he) _) ab b (by rw [h0]; rfl)
  have branch (s : ℝ) : γ s = minusChart (orientation b) ((γ s).2, e) :=
    Prod.ext (sgn s) rfl
  refine ⟨branch t, ?_⟩
  have d (s : ℝ) : HasDerivAt (fun s => clock (fun u h => (vneg u h)⁻¹) e (γ s).2 -
      orientation b * s) 0 s := by
    have h := ((clock_derivative (w := fun u h => (vneg u h)⁻¹) (E := e) (minus_cont he) (γ s).2).comp s (hγ s).2).sub
      ((hasDerivAt_id s).const_mul (orientation b))
    convert h using 1
    rw [sgn s, force_signed b (neg_arg (γ s).2 he)]
    have := Real.rpow_pos_of_pos (neg_arg (γ s).2 he) (1/3:ℝ)
    unfold vneg
    field_simp
    simp
  have k := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [mul_zero, sub_zero, p0] at k
  linarith

/-! ## Unique global motion and the flow -/

private theorem branches (z : Plane) (hz : energy z ≠ 0) :
    (∃ b q e, 0 < e ∧ plusChart (orientation b) (q, e) = z) ∨
    (∃ b p e, e < 0 ∧ minusChart (orientation b) (p, e) = z) := by
  rcases covered z hz with (h|h)|(h|h)
  · obtain ⟨⟨q, e⟩, he, rfl⟩ := (h : z ∈ plusChart (orientation true) '' upper)
    exact Or.inl ⟨true, q, e, he, rfl⟩
  · obtain ⟨⟨q, e⟩, he, rfl⟩ := (h : z ∈ plusChart (orientation false) '' upper)
    exact Or.inl ⟨false, q, e, he, rfl⟩
  · obtain ⟨⟨p, e⟩, he, rfl⟩ := (h : z ∈ minusChart (orientation true) '' lower)
    exact Or.inr ⟨true, p, e, he, rfl⟩
  · obtain ⟨⟨p, e⟩, he, rfl⟩ := (h : z ∈ minusChart (orientation false) '' lower)
    exact Or.inr ⟨false, p, e, he, rfl⟩

/-- Off the zero-energy curves each start has exactly one motion, defined for all time. -/
theorem unique_motion (z : Plane) (hz : energy z ≠ 0) : ∃! γ : ℝ → Plane, IsMotion γ ∧ γ 0 = z := by
  rcases branches z hz with ⟨b, q, e, he, rfl⟩|⟨b, p, e, he, rfl⟩
  · obtain ⟨γ, hγ, h0⟩ := plus_motion b q e he
    refine ⟨γ, ⟨hγ, h0⟩, fun δ ⟨hδ, d0⟩ => funext fun t => ?_⟩
    obtain ⟨gb, gc⟩ := plus_char hγ b q e he h0 t
    obtain ⟨db, dc⟩ := plus_char hδ b q e he d0 t
    have := (plus_mono he).injective (dc.trans gc.symm)
    rw [db, gb, this]
  · obtain ⟨γ, hγ, h0⟩ := minus_motion b p e he
    refine ⟨γ, ⟨hγ, h0⟩, fun δ ⟨hδ, d0⟩ => funext fun t => ?_⟩
    obtain ⟨gb, gc⟩ := minus_char hγ b p e he h0 t
    obtain ⟨db, dc⟩ := minus_char hδ b p e he d0 t
    have := (minus_mono he).injective (dc.trans gc.symm)
    rw [db, gb, this]

open Classical in
/-- The dome flow at time `t`: the state at time `t` of the unique motion
    through `z`. Starts without a unique motion are left in place. -/
def flow (t : ℝ) (z : Plane) : Plane :=
  if h : ∃! γ : ℝ → Plane, IsMotion γ ∧ γ 0 = z then h.exists.choose t else z

theorem flow_eq {γ : ℝ → Plane} (hγ : IsMotion γ) {z : Plane} (h0 : γ 0 = z)
    (hz : energy z ≠ 0) (t : ℝ) : flow t z = γ t := by
  have u := unique_motion z hz
  unfold flow
  rw [dif_pos u]
  exact congrFun (u.unique u.exists.choose_spec ⟨hγ, h0⟩) t

/-- The actual dome flow preserves planar Lebesgue area on every
    Lebesgue-measurable set of nonzero-energy starts. -/
theorem flow_preserves_area (t : ℝ) (A : Set Plane) (hA : NullMeasurableSet A volume)
    (off : ∀ z ∈ A, energy z ≠ 0) : volume (flow t '' A) = volume A := by
  apply dome_flow_area t (flow t) _ _ A hA off
  · intro b q e he
    obtain ⟨γ, hγ, h0⟩ := plus_motion b q e he
    obtain ⟨hb, hc⟩ := plus_char hγ b q e he h0 t
    refine ⟨(γ t).1, hc, ?_⟩
    rw [flow_eq hγ h0 (by rw [plus_energy b q e he]; exact he.ne') t, ← hb]
  · intro b p e he
    obtain ⟨γ, hγ, h0⟩ := minus_motion b p e he
    obtain ⟨hb, hc⟩ := minus_char hγ b p e he h0 t
    refine ⟨(γ t).2, hc, ?_⟩
    rw [flow_eq hγ h0 (by rw [minus_energy b p e he]; exact he.ne) t, ← hb]

/-! ## Two balls that merge at the summit -/

private theorem ramp_pow (T : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (max (T - s) 0)^(n+2))
      (-((n:ℝ)+2) * (max (T - t) 0)^(n+1)) t := by
  have poly (u : ℝ) : HasDerivAt (fun s => (T - s)^(n+2)) (-((n:ℝ)+2) * (T - u)^(n+1)) u := by
    have h := ((hasDerivAt_id u).const_sub T).pow (n+2)
    convert h using 1
    simp only [id]
    push_cast
    ring
  rcases lt_trichotomy t T with ht|rfl|ht
  · have e : (fun s => (T - s)^(n+2)) =ᶠ[𝓝 t] (fun s => (max (T - s) 0)^(n+2)) := by
      filter_upwards [gt_mem_nhds ht] with s hs
      rw [max_eq_left (by linarith)]
    rw [max_eq_left (by linarith)]
    exact (poly t).congr_of_eventuallyEq e.symm
  · have left : HasDerivWithinAt (fun s => (max (t - s) 0)^(n+2)) 0 (Iic t) t := by
      have h := (poly t).hasDerivWithinAt (s := Iic t)
      simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero] at h
      exact h.congr (fun s hs => by rw [max_eq_left (by simp at hs; linarith)])
        (by simp)
    have right : HasDerivWithinAt (fun s => (max (t - s) 0)^(n+2)) 0 (Ici t) t := by
      have h := (hasDerivWithinAt_const t (Ici t) (0:ℝ))
      exact h.congr (fun s hs => by
        rw [max_eq_right (by simp at hs; linarith)]; simp)
        (by simp)
    have h := (left.union right)
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    simpa using h
  · have e : (fun _ => (0:ℝ)) =ᶠ[𝓝 t] (fun s => (max (T - s) 0)^(n+2)) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [max_eq_right (by linarith)]
      simp
    rw [max_eq_right (by linarith)]
    simpa using (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e.symm

private theorem quarter_root (m : ℝ) : Real.sqrt (m^4/144) = m^2/12 := by
  rw [show m^4/144 = (m^2/12)^2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- Two balls sent up opposite sides on the exceptional curves reach the
    summit together at time `T` and stay there. -/
theorem merging_balls (T : ℝ) (hT : 0 < T) :
    ∃ γ₁ γ₂ : ℝ → Plane, IsMotion γ₁ ∧ IsMotion γ₂ ∧ (γ₁ 0).1 < 0 ∧ 0 < (γ₂ 0).1 ∧
      (∀ t < T, γ₁ t ≠ (0,0) ∧ γ₂ t ≠ (0,0)) ∧ (∀ t ≥ T, γ₁ t = (0,0) ∧ γ₂ t = (0,0)) := by
  have m0 (t : ℝ) : 0 ≤ max (T - t) 0 := le_max_right _ _
  have d4 (t : ℝ) := ramp_pow T 2 t
  have d3 (t : ℝ) := ramp_pow T 1 t
  refine ⟨fun t => (-(max (T - t) 0)^4/144, (max (T - t) 0)^3/36),
    fun t => ((max (T - t) 0)^4/144, -(max (T - t) 0)^3/36),
    fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · convert ((d4 t).neg).div_const 144 using 1
    dsimp only
    push_cast; ring
  · convert (d3 t).div_const 36 using 1
    dsimp only
    rcases (m0 t).lt_or_eq with pos|hz
    · have neg : -(max (T - t) 0)^4/144 < 0 := by have := pow_pos pos 4; linarith
      rw [force, if_pos neg, neg_div, neg_neg, quarter_root _]
      push_cast; ring
    · rw [← hz]; norm_num [force]
  · convert (d4 t).div_const 144 using 1
    dsimp only
    push_cast; ring
  · convert ((d3 t).neg).div_const 36 using 1
    dsimp only
    have nn : ¬ (max (T - t) 0)^4/144 < 0 := by have := pow_nonneg (m0 t) 4; linarith
    rw [force, if_neg nn, quarter_root _]
    push_cast; ring
  · show -(max (T - 0) 0)^4/144 < 0
    rw [sub_zero, max_eq_left hT.le]
    have := pow_pos hT 4; linarith
  · show 0 < (max (T - 0) 0)^4/144
    rw [sub_zero, max_eq_left hT.le]
    have := pow_pos hT 4; linarith
  · intro t ht
    have pos : 0 < max (T - t) 0 := lt_max_of_lt_left (by linarith)
    have := pow_pos pos 4
    constructor <;> intro h <;> have h1 := congrArg Prod.fst h <;> simp only at h1 <;> linarith
  · intro t ht
    have z : max (T - t) 0 = 0 := max_eq_right (by linarith)
    simp [z]

/-! ## Row 84b -/

/-- Row 84b, end to end. Starts that reach or leave the summit at rest have
    zero energy; the zero-energy set is the four exceptional curves and has
    zero area; off it every start has exactly one motion defined for all time,
    and the resulting flow preserves planar area; and two balls sent up
    opposite sides along the exceptional curves reach the summit together at
    any prescribed time and stay there. -/
theorem norton_dome :
    (∀ γ : ℝ → Plane, IsMotion γ → ∀ t₀, γ t₀ = (0,0) →
        ∀ t, γ t ∈ {z : Plane | energy z = 0}) ∧
    {z : Plane | energy z = 0} = ⋃ i, ⋃ j, summitCurve i j ∧
    volume {z : Plane | energy z = 0} = 0 ∧
    (∀ z : Plane, energy z ≠ 0 → ∃! γ : ℝ → Plane, IsMotion γ ∧ γ 0 = z) ∧
    (∀ (t : ℝ) (A : Set Plane), NullMeasurableSet A volume → (∀ z ∈ A, energy z ≠ 0) →
        volume (flow t '' A) = volume A) ∧
    (∀ T : ℝ, 0 < T → ∃ γ₁ γ₂ : ℝ → Plane, IsMotion γ₁ ∧ IsMotion γ₂ ∧
        (γ₁ 0).1 < 0 ∧ 0 < (γ₂ 0).1 ∧
        (∀ t < T, γ₁ t ≠ (0,0) ∧ γ₂ t ≠ (0,0)) ∧ (∀ t ≥ T, γ₁ t = (0,0) ∧ γ₂ t = (0,0))) :=
  ⟨fun _ hγ _ h t => summit_zero_energy hγ h t, exceptional_curves, exceptional_null,
    unique_motion, flow_preserves_area, merging_balls⟩

end DomeArea

/-- info: 'DomeArea.norton_dome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.norton_dome
