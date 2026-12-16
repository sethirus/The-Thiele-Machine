import DeskRound
import Degree

/- Zero exponential rate. The extra column forces full coverage,
   so reversal and trimming give an integer binomial certificate. -/
noncomputable section
open DeskPolicy DeskRate DeskRound OutsideRoom Finset
namespace DeskCritical
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

theorem trim (start : D.Nonempty) {m U} (h : Whole D f k m U) :
    ∃ d < m, ∃ L C, Degree.Cert D f k 1 d L (Fintype.card S) C ∧
      ∀ y, need D f k (Fintype.card S) y ≤ C 0 y := by
  classical
  let C (j : ℕ) := U (m-j)
  let active := (range (m+1)).filter fun j => ∃ y, 0 < C j y
  have low : 0 ∈ active := by
    obtain ⟨y,hy⟩ := start
    refine mem_filter.mpr ⟨by simp, y, ?_⟩
    have t := (grow D f k y (Nat.zero_le _)).trans (h.init y)
    simpa [C,need,hy] using t
  let d := active.max' ⟨0,low⟩
  have hit (j) (hj : j ∈ active) : j < m := by
    obtain ⟨hj,y,hpos⟩ := mem_filter.mp hj
    by_contra! bad
    simp [C,Nat.sub_eq_zero_of_le bad,h.base] at hpos
  have hd : d ∈ active := max'_mem _ _
  have lt := hit d hd
  have indexEq (j) (hj : j ≤ d) : m-j = m-(j+1)+1 := by omega
  let L := univ.sup (C 0) + 1
  refine ⟨d,lt,L,C,?_,h.init⟩
  refine ⟨by decide,Nat.succ_pos _,?_,(mem_filter.mp hd).2,
    fun y => (grow D f k y (Nat.zero_le _)).trans (h.init y),?_,?_,?_⟩
  · intro y
    by_contra! nz
    have next : d+1 ∈ active := mem_filter.mpr
      ⟨mem_range.mpr (by omega),y,Nat.pos_of_ne_zero nz⟩
    exact Nat.not_succ_le_self d (le_max' _ _ next)
  · intro y
    by_cases zero : need D f k (Fintype.card S) y = 0
    · have z : seed D f k y = 0 := by simp [seed,zero]
      exact le_trans (le_of_eq (h.dead _ z _ (Nat.sub_le _ _))) (Nat.zero_le _)
    · exact le_trans ((le_sup (f := C 0) (mem_univ y)).trans (Nat.le_succ _))
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero))
  · intro a y j hj
    unfold Degree.next C
    rw [indexEq j hj,one_mul]
    exact h.pay _ (by omega) a y
  · intro y
    rcases h.fill y with zero|⟨a,hit⟩
    · left
      intro j hj
      simp [Degree.next,C,zero (m-(j+1)) (by omega)]
    · right
      refine ⟨a,fun j hj => ?_⟩
      unfold Degree.next C
      rw [indexEq j hj,one_mul]
      exact hit _ (by omega)

theorem certificate (pos : ∀ a, 0 < k a) (start : D.Nonempty) (e : Rate D f k 0) :
    ∃ d < Fintype.card S, ∃ L C, Degree.Cert D f k 1 d L (Fintype.card S) C ∧
      ∀ y, need D f k (Fintype.card S) y ≤ C 0 y := by
  obtain ⟨p,m,v,r,h⟩ := DeskColumns.columns D f k pos start e
  rw [Real.exp_zero] at h
  obtain ⟨U,hU⟩ := whole pos h
  obtain ⟨d,lt,cert⟩ := trim D f k start hU
  exact ⟨d,lt.trans_le h.bound,cert⟩

theorem classification (pos : ∀ a, 0 < k a) (start : D.Nonempty) (e : Rate D f k 0) :
    ∃ d < Fintype.card S, ∃ A B : ℕ, ∀ t ≥ d + Fintype.card S,
      width D f k t ≤ (t+1)^d * A ∧ (t+1)^d ≤ B * width D f k t := by
  obtain ⟨d,lt,L,C,h,_⟩ := certificate D f k pos start e
  exact ⟨d,lt,by simpa using Degree.bounds h pos⟩

end DeskCritical
#print axioms DeskCritical.trim
#print axioms DeskCritical.certificate
#print axioms DeskCritical.classification
