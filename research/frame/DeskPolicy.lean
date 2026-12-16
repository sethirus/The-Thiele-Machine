import DeskThreshold

/- Independent row choices. Keep zero at every unreachable place.
   The positive-rate case has an actual stationary maximizing policy. -/
noncomputable section
open OutsideRoom DeskRate DeskThreshold Finset Real Filter
open scoped Topology
namespace DeskPolicy
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def seed (s : S) : ℝ := need D f k (Fintype.card S) s

def row (y : S) (i : Option I) (x : S → ℝ) : ℝ :=
  match i with
  | none => 0
  | some a => (∑ s ∈ univ.filter (fun s => f a s = y), x s) / k a

def best (y : S) (x : S → ℝ) := univ.sup' univ_nonempty fun i => row f k y i x

theorem limitRow (y : S) : Continuous (best f k y) := by
  have c (i : Option I) (_ : i ∈ univ) : Continuous (row f k y i) := by
    cases i with
    | none => exact continuous_const
    | some a => exact (continuous_finset_sum _ fun s _ => continuous_apply s).div_const _
  rw [show best f k y = univ.sup' univ_nonempty (row f k y) by
    funext t; simp [best,Finset.sup'_apply]]
  exact Continuous.finset_sup' univ_nonempty c

theorem scale (y : S) (x : S → ℝ) (a : ℝ) (p : 0 ≤ a) :
    best f k y (fun s => x s * a) = best f k y x * a := by
  rw [best,best,Finset.sup'_mul₀ p]
  apply Finset.sup'_congr _ rfl
  intro i _
  cases i <;> simp [row,← sum_mul,div_mul_eq_mul_div]

theorem mono (y : S) : Monotone (best f k y) := by
  intro u v le
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  refine le_trans ?_ (le_sup' (fun j => row f k y j v) hi)
  cases i with
  | none => exact le_rfl
  | some a => exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (Nat.cast_nonneg _)

theorem stay (pos : ∀ a, 0 < k a) (y : S) (dead : seed D f k y = 0)
    (x : S → ℝ) (support : ∀ s, seed D f k s = 0 → x s = 0) :
    best f k y x ≤ 0 := by
  let n := Fintype.card S
  have z : need D f k n y = 0 := by unfold seed at dead; exact_mod_cast dead
  have late : need D f k (n+1) y = 0 := Nat.eq_zero_of_not_pos fun p =>
    (Nat.ne_of_gt (accessible D f k pos _ y p)) z
  apply (Finset.sup'_le_iff _ _).mpr
  rintro (_|a) _
  · exact le_rfl
  · have e := incoming D f k pos n a y
    rw [late,zero_mul] at e
    simp only [row]
    rw [sum_eq_zero,zero_div]
    intro s hs
    have m := (single_le_sum (f := need D f k n) (fun _ _ => Nat.zero_le _) hs).trans e
    exact support _ (by unfold seed; exact_mod_cast Nat.eq_zero_of_le_zero m)

def advance (b : ℝ) (v : S → ℝ) (y : S) :=
  max (seed D f k y) ((best f k y v + seed D f k y) / b)

theorem fixed {b : ℝ} (bp : 1 < b) (pos : ∀ a, 0 < k a)
    (test : Test D f k (Fintype.card S) b) :
    ∃ v, (∀ y, seed D f k y ≤ v y) ∧ (∀ y, seed D f k y = 0 → v y = 0) ∧
      advance D f k b v = v := by
  let F := advance D f k b
  have pb : 0 < b := by linarith
  have m : Monotone F := fun x z xz y =>
    max_le_max le_rfl (div_le_div_of_nonneg_right
      (add_le_add_left (mono f k y xz) _) pb.le)
  let U := {z : S → ℝ | F z ≤ z}
  have nn (s : S) : 0 ≤ seed D f k s := Nat.cast_nonneg _
  have lower (z) (hz : z ∈ U) (y) : seed D f k y ≤ z y :=
    (le_max_left _ _).trans (hz y)
  have support : ∃ z ∈ U, ∀ s, seed D f k s = 0 → z s = 0 := by
    obtain ⟨w,first,pay⟩ := test
    let z := fun s => if seed D f k s = 0 then 0 else w s
    have small : z ≤ w := by
      intro s
      unfold z
      split
      · exact (nn s).trans (first s)
      · exact le_rfl
    have hv (s) (hs : seed D f k s = 0) : z s = 0 := if_pos hs
    refine ⟨z,fun y => ?_,hv⟩
    change max _ ((_ + _) / b) ≤ z y
    by_cases d : seed D f k y = 0
    · rw [hv _ d,d,add_zero]
      exact max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (stay D f k pos y d z hv) pb.le)
    rw [show z y = w y from if_neg d]
    refine max_le (first y) ((div_le_iff₀ pb).mpr ?_)
    rw [mul_comm,← le_sub_iff_add_le]
    refine (mono f k y small).trans ((Finset.sup'_le_iff _ _).mpr ?_)
    rintro (_|i) _
    · exact sub_nonneg.mpr ((first y).trans
        (le_mul_of_one_le_left ((nn y).trans (first y)) bp.le))
    · exact (div_le_iff₀ (by exact_mod_cast pos i : (0:ℝ) < k i)).mpr (pay i y)
  obtain ⟨z,hz,hv⟩ := support
  let v := sInf U
  have low : seed D f k ≤ v := le_csInf ⟨z,hz⟩ (fun x hx => lower x hx)
  have le (x) (hx : x ∈ U) : v ≤ x := csInf_le ⟨_,fun w hw => lower w hw⟩ hx
  have left : F v ≤ v := le_csInf ⟨z,hz⟩ (fun x hx => (m (le x hx)).trans hx)
  exact ⟨v,low, fun s hs => le_antisymm ((le z hz s).trans_eq (hv s hs))
    (hs ▸ low s), le_antisymm left (le _ (m left))⟩

def normalized (b z : ℝ) (w : S → ℝ) :=
  z + (∑ s, w s) = 1 ∧
  (∀ s, seed D f k s = 0 → w s = 0) ∧
  ∀ s, b * w s = max (b * (seed D f k s * z)) (best f k s w + seed D f k s * z)

theorem unit (pos : ∀ a, 0 < k a) {b : ℝ} (bp : 1 < b)
    (t : Test D f k (Fintype.card S) b) :
    ∃ p ∈ Set.Icc (0 : ℝ × (S → ℝ)) 1, normalized D f k b p.1 p.2 := by
  obtain ⟨v,lo,support,eq⟩ := fixed D f k bp pos t
  have vp (x) : 0 ≤ v x := (Nat.cast_nonneg _).trans (lo x)
  let C := 1 + ∑ s, v s
  have cp : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun x _ => vp x)
  have pc : 0 < C := by linarith
  let z := 1 / C
  have p : 0 < z := by unfold z; positivity
  have pb : 0 < b := by linarith
  refine ⟨(z,fun s => v s * z), ⟨⟨p.le,fun i => mul_nonneg (vp i) p.le⟩,
    ⟨one_div_le_one_div_of_le zero_lt_one cp |>.trans (by simp),?_⟩⟩,?_,?_,?_⟩
  · intro i
    change v i * (1/C) ≤ 1
    rw [← div_eq_mul_one_div]
    exact (div_le_one pc).mpr ((single_le_sum (f := v) (fun j _ => vp j)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
  · simp only [← sum_mul,← one_add_mul]
    exact show C * (1/C) = 1 by field_simp
  · intro i di
    simp [support i di]
  intro s
  have E : b * v s = max (b * seed D f k s) (best f k s v + seed D f k s) := by
    have a := congrFun eq s
    unfold advance at a
    have u := congrArg (fun z => b*z) a.symm
    dsimp at u
    rw [mul_max_of_nonneg _ _ pb.le, mul_div_cancel₀ _ pb.ne'] at u
    exact u
  rw [scale _ _ _ _ _ p.le,← mul_assoc,E,max_mul_of_nonneg _ _ p.le]
  simp [add_mul,mul_assoc]

theorem boundary (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) (pc : 0 < c) :
    ∃ p ∈ Set.Icc (0 : ℝ × (S → ℝ)) 1, normalized D f k (exp c) p.1 p.2 := by
  obtain ⟨b,_,gt,lim⟩ := exists_seq_strictAnti_tendsto (exp c)
  have ok (n) := (exp_lt_exp.mpr pc).trans (gt n)
  have h (n) := unit D f k pos (by simpa using ok n : 1 < b n)
    ((DeskThreshold.finite D f k _ pos start (by simpa using ok n) e).mpr
      ((lt_log_iff_exp_lt (by simpa using (lt_trans (exp_pos 0) (ok n)))).mpr (gt n)))
  choose p box laws using h
  obtain ⟨x,xb,φ,inc,sub⟩ := isCompact_Icc.tendsto_subseq box
  have z := (continuous_fst.tendsto x).comp sub
  have w := (continuous_snd.tendsto x).comp sub
  have l := lim.comp inc.tendsto_atTop
  have a (s) := tendsto_pi_nhds.mp w s
  refine ⟨x,xb,?_,?_,fun s => ?_⟩
  · exact tendsto_nhds_unique (z.add (tendsto_finset_sum univ fun i _ => a i))
      (tendsto_const_nhds.congr (fun n => (laws (φ n)).1.symm))
  · intro s dead
    exact tendsto_nhds_unique (a s)
      (tendsto_const_nhds.congr (fun n => ((laws (φ n)).2.1 s dead).symm))
  · have t := z.const_mul (seed D f k s)
    have m := ((limitRow f k s).tendsto x.2).comp w
    exact tendsto_nhds_unique (l.mul (a s))
      (((l.mul t).max (m.add t)).congr (fun n => ((laws (φ n)).2.2 s).symm))

theorem eigen (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) (pc : 0 < c) :
    ∃ w : S → ℝ, (∀ y, 0 ≤ w y) ∧ (∑ y, w y) = 1 ∧
      (∀ y, seed D f k y = 0 → w y = 0) ∧
      ∀ y, best f k y w = exp c * w y := by
  obtain ⟨⟨z,w⟩,⟨⟨pz,pw⟩,_⟩,full,supp,eq⟩ := boundary D f k pos start e pc
  change 0 ≤ z at pz
  have pb := exp_pos c
  have z0 : z = 0 := by
    by_contra nz
    have pz := lt_of_le_of_ne pz (Ne.symm nz)
    have no : ¬ Test D f k (Fintype.card S) (exp c) := by
      rw [DeskThreshold.finite D f k _ pos start (one_lt_exp_iff.mpr pc) e,log_exp]
      exact lt_irrefl _
    apply no
    refine ⟨fun s => w s / z, fun s => (le_div_iff₀ pz).mpr ?_,fun a s => ?_⟩
    · exact le_of_mul_le_mul_left ((le_max_left _ _).trans_eq (eq s).symm) pb
    have m : row f k s (some a) w ≤ best f k s w := le_sup' (fun i => row f k s i w) (mem_univ (some a))
    have v := (le_max_right _ _).trans_eq (eq s).symm
    have pk : (0:ℝ) < k a := by exact_mod_cast pos a
    have r := (div_le_iff₀ pk).mp (show row f k s (some a) w ≤
      exp c * w s - seed D f k s * z from m.trans (le_sub_iff_add_le.mpr v))
    simp only [div_eq_mul_inv,← sum_mul]
    refine (mul_le_mul_of_nonneg_right r (inv_nonneg.mpr pz.le)).trans_eq ?_
    unfold seed; field_simp
  refine ⟨w,pw,by simpa [z0] using full,supp,fun s => ?_⟩
  have nn : 0 ≤ best f k s w := le_sup' (fun i => row f k s i w) (mem_univ none)
  simpa [z0, max_eq_right nn] using (eq s).symm
end DeskPolicy
#print axioms DeskPolicy.limitRow
#print axioms DeskPolicy.scale
#print axioms DeskPolicy.mono
#print axioms DeskPolicy.stay
#print axioms DeskPolicy.fixed
#print axioms DeskPolicy.unit
#print axioms DeskPolicy.boundary
#print axioms DeskPolicy.eigen
