import ThieleBook.AreaChange
import ThieleBook.TranslatedPatch
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace DomeArea

def clock (w : ℝ → ℝ → ℝ) (E u : ℝ) := ∫ t in (0:ℝ)..u, w t E
def clockMap (w : ℝ → ℝ → ℝ) (z : Plane) : Plane := (clock w z.2 z.1, z.2)

private theorem clock_measurable {w : ℝ → ℝ → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable (clockMap w) := by
  have hd : Measurable (fun z : Plane × ℝ => w (z.1.1*z.2) z.1.2) :=
    hw.comp ((measurable_fst.fst.mul measurable_snd).prodMk measurable_fst.snd)
  have hI := hd.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))
  have eq (z : Plane) : clock w z.2 z.1 =
      z.1 * ∫ t in Ioc (0:ℝ) 1, w (z.1*t) z.2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa [clock] using
      (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (fun t => w t z.2) z.1).symm
  have equal := funext eq
  change Measurable (fun z : Plane => (clock w z.2 z.1, z.2))
  apply Measurable.prodMk _ measurable_snd
  rw [equal]
  exact measurable_fst.mul hI.measurable

theorem clock_derivative {w : ℝ → ℝ → ℝ} {E : ℝ}
    (hc : Continuous (fun u => w u E)) (x : ℝ) :
    HasDerivAt (clock w E) (w x E) x := by
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem clock_inj {w : ℝ → ℝ → ℝ} {D : Set Plane}
    (hc : ∀ z ∈ D, Continuous (fun u => w u z.2))
    (hp : ∀ z ∈ D, ∀ u, 0 < w u z.2) : InjOn (clockMap w) D := by
  rintro ⟨a,E⟩ ha ⟨b,F⟩ hb eq
  obtain rfl : E=F := congrArg Prod.snd eq
  have mono : StrictMono (clock w E) := by
    apply strictMono_of_deriv_pos
    intro u
    rw [(clock_derivative (hc (a,E) ha) u).deriv]
    exact hp (a,E) ha u
  exact Prod.ext (mono.injective (congrArg Prod.fst eq)) rfl

theorem clock_area (w : ℝ → ℝ → ℝ) (A : Set Plane) (hA : MeasurableSet A)
    (hm : Measurable (Function.uncurry w))
    (hc : ∀ z ∈ A, Continuous (fun u => w u z.2))
    (hp : ∀ z ∈ A, ∀ u, 0 < w u z.2) :
    volume (clockMap w '' A) = ∫⁻ E, ∫⁻ u in slice A E, ENNReal.ofReal |w u E| := by
  have turn (z : Plane) (hz : z ∈ A) : StrictMono (clock w z.2) := by
    apply strictMono_of_deriv_pos
    intro u
    rw [(clock_derivative (hc z hz) u).deriv]
    exact hp z hz u
  have inj := clock_inj hc hp
  change (volume.prod volume) (clockMap w '' A) = _
  rw [Measure.prod_apply_symm (hA.image_of_measurable_injOn (clock_measurable hm) inj)]
  apply lintegral_congr
  intro E
  have hU : MeasurableSet (slice A E) := measurable_prodMk_right hA
  have img : ((fun x : ℝ => (x,E)) ⁻¹' (clockMap w '' A)) = clock w E '' slice A E := by
    ext x
    constructor
    · rintro ⟨⟨a,F⟩, ha, he⟩
      obtain rfl : F=E := congrArg Prod.snd he
      exact ⟨a,ha,congrArg Prod.fst he⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(a,E),ha,rfl⟩
  have fi : InjOn (clock w E) (slice A E) := by
    intro a ha b _ h
    exact (turn (a,E) ha).injective h
  have eq := lintegral_image_eq_lintegral_abs_deriv_mul hU
    (fun u hu => (clock_derivative (hc (u,E) hu) u).hasDerivWithinAt) fi (fun _ => (1:ℝ≥0∞))
  rw [img]
  simpa using eq


private theorem pos_deriv (s x E : ℝ) (h : 0 < E) :
    HasDerivAt (fun e => s * vpos x e) (s * (vpos x E)⁻¹) E := by
  have pos := pos_speed x h
  have hh := (((hasDerivAt_id E).add_const (potential x)).const_mul 2).sqrt
    (by dsimp; linarith [potential_nonneg x])
  convert hh.const_mul s using 1 <;> (dsimp [vpos] at *; ring)

private theorem neg_deriv (s u E : ℝ) (h : E < 0) :
    HasDerivAt (fun e => s * ((arg u e) ^ (2/3:ℝ))) (-s * (vneg u E)⁻¹) E := by
  have positive := neg_arg u h
  have hh : HasDerivAt (arg u) (-(3/2)) E := by
    convert (((hasDerivAt_const E (u^2/2)).sub (hasDerivAt_id E)).const_mul (3/2)) using 1 <;> ring
  have he := (hh.rpow_const (p:=(2/3:ℝ)) (Or.inl (ne_of_gt positive))).const_mul s
  convert he using 1
  rw [show (2/3:ℝ)-1=-(1/3) by norm_num, Real.rpow_neg positive.le]
  unfold vneg
  ring

/-- Equal physical and clock area for any Borel patch in an energy branch. -/
theorem chart_clock_equal (g dg w : ℝ → ℝ → ℝ) (A : Set Plane) (hA : MeasurableSet A)
    (hg : Measurable (chart g)) (hinj : InjOn (chart g) A)
    (hd : ∀ x E, (x,E) ∈ A → HasDerivAt (g x) (dg x E) E)
    (hm : Measurable (fun z : Plane => ENNReal.ofReal |dg z.1 z.2|))
    (hw : Measurable (Function.uncurry w))
    (hc : ∀ z ∈ A, Continuous (fun u => w u z.2))
    (hp : ∀ z ∈ A, ∀ u, 0 < w u z.2)
    (weight : ∀ z ∈ A, |dg z.1 z.2| = |w z.1 z.2|) :
    volume (chart g '' A) = volume (clockMap w '' A) := by
  rw [by_energy g dg A hA hg hinj hd hm, clock_area w A hA hw hc hp]
  apply lintegral_congr
  intro E
  exact setLIntegral_congr_fun (measurable_prodMk_right hA) (fun x hx => congrArg _ (weight (x,E) hx))

private theorem plus_inj (s : ℝ) (hs : |s|=1) : InjOn (plusChart s) upper := by
  have nz : s≠0 := by intro eq; simp [eq] at hs
  rintro ⟨x,e⟩ he ⟨y,f⟩ hf eq
  obtain rfl : x=y := congrArg Prod.fst eq
  have v := mul_left_cancel₀ nz (congrArg Prod.snd eq : s*vpos x e=s*vpos x f)
  change 0<e at he
  change 0<f at hf
  have ae := Real.sq_sqrt (show 0≤2*(e+potential x) by linarith [potential_nonneg x])
  have af := Real.sq_sqrt (show 0≤2*(f+potential x) by linarith [potential_nonneg x])
  apply congrArg (Prod.mk x)
  change vpos x e = vpos x f at v
  unfold vpos at v
  nlinarith [congrArg (fun t : ℝ => t^2) v]

private theorem minus_inj (s : ℝ) (hs : |s|=1) : InjOn (minusChart s) lower := by
  have nz : s≠0 := by intro eq; simp [eq] at hs
  rintro ⟨x,e⟩ he ⟨y,f⟩ hf eq
  obtain rfl : x=y := congrArg Prod.snd eq
  have v := mul_left_cancel₀ nz (congrArg Prod.fst eq : s*(arg x e)^(2/3:ℝ)=s*(arg x f)^(2/3:ℝ))
  have h := (Real.rpow_left_inj (neg_arg x he).le (neg_arg x hf).le
    (by norm_num : (2/3:ℝ)≠0)).mp v
  apply congrArg (Prod.mk x)
  change arg x e = arg x f at h
  unfold arg at h
  linarith

theorem positive_chart (s : ℝ) (hs : |s|=1) (A : Set Plane) (ha : MeasurableSet A)
    (he : ∀ z ∈ A, 0 < z.2) :
    volume (chart (fun x e => s*vpos x e) '' A) = volume (clockMap (fun x e => (vpos x e)⁻¹) '' A) := by
  apply chart_clock_equal (dg:=fun x e=>s*(vpos x e)⁻¹) _ _ _ ha
  · unfold chart vpos potential; fun_prop
  · exact (plus_inj s hs).mono (fun z hz => he z hz)
  · intro x E h; exact pos_deriv s x E (he _ h)
  · unfold vpos potential; fun_prop
  · unfold Function.uncurry vpos potential; fun_prop
  · intro z hz
    apply Continuous.inv₀
    · unfold vpos potential; fun_prop
    · exact fun u => ne_of_gt (pos_speed u (he _ hz))
  · intro z hz u; exact inv_pos.mpr (pos_speed u (he _ hz))
  · intro z _; rw [abs_mul,hs,one_mul]

theorem negative_chart (s : ℝ) (hs : |s|=1) (A : Set Plane) (ha : MeasurableSet A)
    (he : ∀ z ∈ A, z.2 < 0) :
    volume (chart (fun u e => s*(arg u e)^(2/3:ℝ)) '' A) =
      volume (clockMap (fun u e => (vneg u e)⁻¹) '' A) := by
  apply chart_clock_equal (dg:=fun u e=> -s*(vneg u e)⁻¹) _ _ _ ha
  · unfold chart arg; fun_prop
  · intro u hu v hv h
    exact minus_inj s hs (he u hu) (he v hv) (congrArg Prod.swap h)
  · intro x E h; exact neg_deriv s x E (he _ h)
  · unfold vneg arg; fun_prop
  · unfold Function.uncurry vneg arg; fun_prop
  · intro z hz
    apply Continuous.inv₀
    · unfold vneg arg; fun_prop (disch := norm_num)
    · intro u; exact ne_of_gt (Real.rpow_pos_of_pos (neg_arg u (he _ hz)) _)
  · intro z hz u; exact inv_pos.mpr (Real.rpow_pos_of_pos (neg_arg u (he _ hz)) _)
  · intro z _; rw [abs_mul,abs_neg,hs,one_mul]



theorem positive_flow (s t : ℝ) (hs : |s|=1) (f : Plane → Plane)
    (motion : ∀ b e : ℝ, 0 < e → ∃ a : ℝ,
      clock (fun u h => (vpos u h)⁻¹) e a = s*t + clock (fun u h => (vpos u h)⁻¹) e b ∧
      f (plusChart s (b,e)) = plusChart s (a,e))
    (P : Set Plane) (sub : P ⊆ plusChart s '' upper) (hP : NullMeasurableSet P volume) :
    volume (f '' P) = volume P := by
  let w := fun u e => (vpos u e)⁻¹
  apply flow_patch upper (measurableSet_lt measurable_const measurable_snd) (clockMap w)
    (plusChart s) f _ _ _ (plus_inj s hs) (s*t,0) _ _ P sub hP
  · apply clock_measurable
    unfold Function.uncurry w vpos potential; fun_prop
  · apply clock_inj
    · intro z hz
      exact Continuous.inv₀ (by unfold vpos potential; fun_prop) (fun u => (pos_speed u hz).ne')
    · exact fun z hz u => inv_pos.mpr (pos_speed u hz)
  · unfold plusChart chart vpos potential; fun_prop
  · rintro ⟨u,e⟩ he
    obtain ⟨a,ec,ef⟩ := motion u e he
    refine ⟨(a,e),he,Prod.ext ec (by simp [clockMap]),ef⟩
  · exact fun A hA m => positive_chart s hs A m (fun z hz => hA hz)

theorem negative_flow (s t : ℝ) (hs : |s|=1) (f : Plane → Plane)
    (motion : ∀ b e : ℝ, e < 0 → ∃ a : ℝ,
      clock (fun u h => (vneg u h)⁻¹) e a = s*t + clock (fun u h => (vneg u h)⁻¹) e b ∧
      f (minusChart s (b,e)) = minusChart s (a,e))
    (P : Set Plane) (sub : P ⊆ minusChart s '' lower) (hP : NullMeasurableSet P volume) :
    volume (f '' P) = volume P := by
  let w := fun u e => (vneg u e)⁻¹
  apply flow_patch lower (measurableSet_lt measurable_snd measurable_const) (clockMap w)
    (minusChart s) f _ _ _ (minus_inj s hs) (s*t,0) _ _ P sub hP
  · apply clock_measurable
    unfold Function.uncurry w vneg arg; fun_prop
  · apply clock_inj
    · intro z hz
      exact Continuous.inv₀ (by unfold vneg arg; fun_prop (disch := norm_num))
        (fun u => (Real.rpow_pos_of_pos (neg_arg u hz) _).ne')
    · exact fun z hz u => inv_pos.mpr (Real.rpow_pos_of_pos (neg_arg u hz) _)
  · unfold minusChart chart arg; fun_prop
  · rintro ⟨u,e⟩ he
    obtain ⟨a,ec,ef⟩ := motion u e he
    exact ⟨(a,e),he,Prod.ext ec (by simp [clockMap]),ef⟩
  · intro A hA m
    unfold minusChart
    rw [show (fun z => (chart (fun u e => s * arg u e ^ (2 / 3 : ℝ)) z).swap) =
      Prod.swap ∘ chart (fun u e => s * arg u e ^ (2 / 3 : ℝ)) from rfl, Set.image_comp, swap_area]
    exact negative_chart s hs A m (fun z hz => hA hz)

/-- At any real time the nonzero-energy dome flow preserves Lebesgue area.
    The two trajectory identities are the scalar inverse-clock solution for
    each sign, including passages through zero position or zero momentum. -/
theorem dome_flow_area (t : ℝ) (f : Plane → Plane)
    (pm : ∀ b q e, 0 < e → ∃ a : ℝ,
      clock (fun u h => (vpos u h)⁻¹) e a =
        orientation b*t + clock (fun u h => (vpos u h)⁻¹) e q ∧
      f (plusChart (orientation b) (q,e)) = plusChart (orientation b) (a,e))
    (nm : ∀ b p e, e < 0 → ∃ a : ℝ,
      clock (fun u h => (vneg u h)⁻¹) e a =
        orientation b*t + clock (fun u h => (vneg u h)⁻¹) e p ∧
      f (minusChart (orientation b) (p,e)) = minusChart (orientation b) (a,e))
    (A : Set Plane) (hA : NullMeasurableSet A volume) (nonzero : ∀ z ∈ A, energy z ≠ 0) :
    volume (f '' A) = volume A := by
  apply four_patches volume face f _ cross_separation inside_separation _ _ A _ hA
  · intro i b
    cases i
    · apply MeasurableSet.image_of_measurable_injOn (measurableSet_lt measurable_snd measurable_const) _
        (minus_inj _ (abs_orientation b))
      unfold minusChart chart arg; fun_prop
    · apply MeasurableSet.image_of_measurable_injOn (measurableSet_lt measurable_const measurable_snd) _
        (plus_inj _ (abs_orientation b))
      unfold plusChart chart vpos potential; fun_prop
  · intro i b z h
    cases i
    · obtain ⟨⟨u,e⟩,he,rfl⟩ := h
      obtain ⟨a,_,ef⟩ := nm b u e he
      exact ⟨(a,e),he,ef.symm⟩
    · obtain ⟨⟨u,e⟩,he,rfl⟩ := h
      obtain ⟨a,_,ef⟩ := pm b u e he
      exact ⟨(a,e),he,ef.symm⟩
  · intro i b P hs hp
    cases i
    · exact negative_flow _ t (abs_orientation b) f (nm b) P hs hp
    · exact positive_flow _ t (abs_orientation b) f (pm b) P hs hp
  · exact fun z hz => covered z (nonzero z hz)

end DomeArea

/-- info: 'DomeArea.dome_flow_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.dome_flow_area
