import Site

noncomputable section
open scoped ComplexOrder RealInnerProductSpace Topology
open QuantumMemory SealedMemory HermitianMat Filter
namespace Smooth
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

def mix (y : MState A) (t : ℝ) : MState A :=
  if h : 0 < t ∧ t < 1 then
    ⟨t • (MState.uniform (d := A)).M + (1-t) • y.M,
      add_nonneg (smul_nonneg h.1.le MState.uniform.nonneg)
        (smul_nonneg (sub_pos.mpr h.2).le y.nonneg), by simp⟩
  else y

theorem value (y : MState A) {t : ℝ} (h : 0 < t ∧ t < 1) :
    (mix y t).M = t • (MState.uniform (d := A)).M + (1-t) • y.M := by
  rw [mix, dif_pos h]

theorem move (Φ : CPTPMap A A) (y : MState A) {t : ℝ} (h : 0 < t ∧ t < 1) :
    (Φ (mix y t)).M =
      t • (Φ MState.uniform).M + (1-t) • (Φ y).M := by
  let F := (Φ.toPTPMap : HermitianMat A ℂ →ₗ[ℝ] HermitianMat A ℂ)
  have a := congrArg F (value y h)
  rw [map_add,map_smul,map_smul] at a
  exact a

theorem pos (y : MState A) {t : ℝ} (h : 0 < t ∧ t < 1) :
    (mix y t).M.mat.PosDef := by
  rw [value y h,mat_add,mat_smul,mat_smul]
  exact (MState.uniform_posDef.smul h.1).add_posSemidef (y.psd.rsmul (sub_pos.mpr h.2).le)

theorem turned (i : A → Bool) (y : MState A) {t : ℝ} (h : 0 < t ∧ t < 1) :
    (Site.turn i (mix y t)).M.mat.PosDef := by
  have f : (Site.turn i).map 1 = 1 := by
    ext a b : 1
    rw [Site.turn, phase_map_entries]
    by_cases c : a = b <;> simp [c,Matrix.one_apply]
  rw [move _ _ h,unital_uniform _ f,← value _ h]
  exact pos _ h

theorem cost (x y : MState A) {t c : ℝ} (h : 0 < t ∧ t < 1)
    (finite : (qRelativeEnt x y).toEReal ≤ (c : EReal)) :
    (qRelativeEnt x (mix y t)).toEReal ≤ ((c + Real.log (1-t)⁻¹ : ℝ) : EReal) := by
  have d : y.M ≤ (1-t)⁻¹ • (mix y t).M := by
    have a : (1-t) • y.M ≤ (mix y t).M := by
      rw [value _ h]
      exact le_add_of_nonneg_left (smul_nonneg h.1.le MState.uniform.nonneg)
    simpa only [inv_smul_smul₀ (sub_pos.mpr h.2).ne'] using
      smul_le_smul_of_nonneg_left a (inv_nonneg.mpr (sub_pos.mpr h.2).le)
  have e := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (qRelEntropy_le_add_of_le_smul x d)
  have l := Real.log_nonneg ((one_le_inv₀ (sub_pos.mpr h.2)).mpr (sub_le_self 1 h.1.le))
  rw [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal] at e
  rw [EReal.coe_add]
  rw [max_eq_left l] at e
  exact e.trans (add_le_add_left finite _)

theorem tend (Φ : CPTPMap A A) (y : MState A) :
    Tendsto (fun t => Φ (mix y t)) (𝓝[>] 0) (𝓝 (Φ y)) := by
  have a : Topology.IsInducing (MState.M (d := A)) := ⟨rfl⟩
  rw [a.tendsto_nhds_iff]
  have b : Continuous (fun t : ℝ => t • (Φ MState.uniform).M + (1-t) • (Φ y).M) := by fun_prop
  have d := ((b.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  simp only [zero_smul,sub_zero,one_smul,zero_add] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht h
  exact (move Φ y ⟨ht,h⟩).symm

theorem pass (Φ : CPTPMap A A) (x y : MState A) (C : ℝ)
    (bound : ∀ t : ℝ, 0 < t ∧ t < 1 → (qRelativeEnt x (Φ (mix y t))).toEReal ≤
      ((C + Real.log (1-t)⁻¹ : ℝ) : EReal)) :
    (qRelativeEnt x (Φ y)).toEReal ≤ (C : EReal) := by
  have h : ContinuousAt (fun t : ℝ => C + Real.log (1-t)⁻¹) 0 := by
    fun_prop (disch := norm_num)
  have d := (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  simp only [sub_zero,inv_one,Real.log_one,add_zero] at d
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))
  have cn : 0 ≤ C := by
    apply ge_of_tendsto d
    filter_upwards [ev] with t ht
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_zero]
    exact (EReal.coe_ennreal_nonneg _).trans (bound t ht)
  suffices qRelativeEnt x (Φ y) ≤ ENNReal.ofReal C by
    have e := EReal.coe_ennreal_le_coe_ennreal_iff.mpr this
    rwa [EReal.coe_ennreal_ofReal,max_eq_left cn] at e
  by_contra! f
  obtain ⟨v,l,r⟩ := exists_between f
  have a := (tend Φ y).eventually (qRelativeEnt.lowerSemicontinuous x (Φ y) v r)
  have b := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp d).eventually (gt_mem_nhds l)
  obtain ⟨t,ht,aa,bb⟩ := (ev.and (a.and b)).exists
  have u := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (lt_trans bb aa)
  rw [Function.comp_apply,EReal.coe_ennreal_ofReal] at u
  exact (not_le.mpr u) ((bound t ht).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _)))
#print axioms cost
#print axioms pass
end Smooth
