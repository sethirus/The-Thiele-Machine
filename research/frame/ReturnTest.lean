import Lifetime
import Bank

/- What a single returned qubit can tell us about the pair test.
   All six preparations must go through the very same channel. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest QuantumMemory SealedMemory Finset
namespace ReturnTest

abbrev D := CPTPMap Safe Safe
abbrev M := Matrix Safe Safe ℂ
abbrev Joint := Matrix (Safe × Safe) (Safe × Safe) ℂ
def B := (MState.pure (pairs Safe)).m
def J (d : D) := ((CPTPMap.id (dIn := Safe)).prod d) (MState.pure (pairs Safe))
def pairScore (d : D) : ℝ := (targetRead (pairs Safe)).measure (J d) true
def score (d : D) (v : Ket Safe) : ℝ := (targetRead v).measure (d (MState.pure v)) true

theorem corners (r s i j : Safe) : B (r,i) (s,j) =
    if r = i then (if s = j then 1/2 else 0) else 0 := by
  rw [B, MState.pure_apply]
  change (if r=i then _ else 0) * (starRingEnd ℂ) (if s=j then _ else 0) = _
  by_cases h : r=i <;> by_cases h' : s=j <;>
    simp only [h, h', if_true, if_false, map_zero, zero_mul, mul_zero, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),safe_two]
  norm_num

theorem blocks (d : D) (r s i j : Safe) :
    (J d).m (r,i) (s,j) = d.map (Matrix.single r s 1) i j * (1/2) := by
  change ((CPTPMap.id (dIn := Safe)).map ⊗ₖₘ d.map) B (r,i) (s,j) = _
  rw [MatrixMap.kron_def]
  simp [CPTPMap.id_map, Matrix.single_apply, ite_and, Finset.sum_ite_eq', corners]

theorem send (d : D) (P H : M) :
    2 * ((J d).m * (Pᵀ ⊗ₖ H)).trace = (d.map P * H).trace := by
  have entry (i j : Safe) :
      d.map P i j = ∑ r, ∑ s, P r s * d.map (Matrix.single r s 1) i j := by
    have e : P = ∑ r, ∑ s, P r s • (Matrix.single r s (1:ℂ)) := by
      ext
      simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
    conv_lhs => rw [e]
    simp only [map_sum, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, blocks, Matrix.transpose_apply, entry, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext r
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

theorem point (d : D) (v : Ket Safe) :
    score d v = ((d.map (MState.pure v).m * (MState.pure v).m).trace).re := by
  rw [score, target_probability, MState.exp_val, HermitianMat.inner_eq_re_trace,
    MState.mat_M, MState.mat_M, CPTPMap.mat_coe_eq_apply_mat]
  rfl

theorem paired (d : D) : pairScore d = ((J d).m * B).trace.re := by
  rw [pairScore, target_probability, MState.exp_val, HermitianMat.inner_eq_re_trace,
    MState.mat_M, MState.mat_M]
  rfl

def bad (P : M) := Pᵀ ⊗ₖ (1-P)

theorem orth (v : Ket Safe) : bad (MState.pure v).m * B = 0 := by
  let P := (MState.pure v).m
  have e : (1-P)*P = 0 := by
    rw [sub_mul,one_mul,show P * P = P from MState.pure_mul_self v,sub_self]
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [bad, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, corners, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ,
    if_true, Matrix.zero_apply]
  by_cases h : s=j
  · simp only [h,if_true,← sum_mul]
    have u := congrArg (fun m : M => m i r) e
    change ((1-P)*P) i r = 0 at u
    rw [Matrix.mul_apply] at u
    simp_rw [mul_comm ((MState.pure v).m _ r) ((1-(MState.pure v).m) i _)]
    rw [u, zero_mul]
  · simp [h]

theorem left (v : Ket Safe) :
    (1 - B - bad (MState.pure v).m).PosSemidef := by
  let P := (MState.pure v).m
  let Q := bad P
  have herm : Pᴴ = P := (MState.pure v).psd.1
  have b : Bᴴ = B := (MState.pure (pairs Safe)).psd.1
  have h : Qᴴ = Q := by
    rw [show Q = Pᵀ ⊗ₖ (1-P) from rfl, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_sub,Matrix.conjTranspose_one,herm,
      show Pᵀᴴ = Pᵀ from (MState.pure v).psd.1.transpose]
  have pp : P * P = P := MState.pure_mul_self v
  have bb : B * B = B := MState.pure_mul_self (pairs Safe)
  have qq : Q*Q = Q := by
    rw [show Q = Pᵀ ⊗ₖ (1-P) from rfl,← Matrix.mul_kronecker_mul,
      ← Matrix.transpose_mul,pp, sub_mul,one_mul,mul_sub,mul_one,pp,sub_self,sub_zero]
  have qb : Q*B = 0 := orth v
  have bq := congrArg Matrix.conjTranspose qb
  rw [Matrix.conjTranspose_mul,b,h,Matrix.conjTranspose_zero] at bq
  have cert := Matrix.posSemidef_conjTranspose_mul_self (1-B-Q)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,Matrix.conjTranspose_one,b,h] at cert
  have proj : (1-B-Q)*(1-B-Q) = 1-B-Q := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,bb,qq,bq,qb,sub_zero,sub_self]
  rw [proj] at cert
  exact cert

theorem guarantee (d : D) (v : Ket Safe) : 1-score d v ≤ 2*(1-pairScore d) := by
  let P := (MState.pure v).m
  let R := 1-B-bad P
  let A : HermitianMat (Safe × Safe) ℂ := ⟨R,(left v).1⟩
  have h := (J d).exp_val_nonneg (T := A) (HermitianMat.zero_le_iff.mpr (left v))
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, MState.mat_M] at h
  change 0 ≤ (((J d).m * (1-B-bad P)).trace).re at h
  rw [Matrix.mul_sub, Matrix.mul_sub, mul_one, Matrix.trace_sub, Matrix.trace_sub,
      MState.tr', Complex.sub_re, Complex.sub_re, Complex.one_re] at h
  have g := send d P (1-P)
  have tr : (d.map P).trace = 1 := by
    rw [show d.map P = (d (MState.pure v)).m from (CPTPMap.mat_coe_eq_apply_mat _ _).symm,
      MState.tr']
  rw [Matrix.mul_sub,mul_one,Matrix.trace_sub,tr] at g
  have f := congrArg Complex.re g
  rw [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at f
  rw [point,paired]
  unfold bad at h
  dsimp [P] at h f
  linarith

def z : Safe := Bank.bit.symm false
def o : Safe := Bank.bit.symm true

theorem two {α : Type} [AddCommMonoid α] (g : Safe → α) :
    ∑ x, g x = g z + g o := by
  rw [← Bank.bit.symm.sum_comp]
  simp [z,o,add_comm]

def turn (w : ℂ) (h : ‖w‖ = 1) : Ket Safe where
  vec r := (if Bank.bit r then w else 1) * ↑(Real.sqrt 2)⁻¹
  normalized' := by
    rw [two]
    simp [z,o,h,Real.norm_eq_abs,inv_pow,sq_abs,Real.sq_sqrt]
    norm_num

def v0 := Ket.basis z
def v1 := Ket.basis o
def plus := turn 1 (by simp)
def minus := turn (-1) (by simp)
def leftI := turn Complex.I (by simp)
def rightI := turn (-Complex.I) (by simp)

def six (d : D) := (score d v0 + score d v1 + score d plus + score d minus +
  score d leftI + score d rightI)/6
def projector (v : Ket Safe) := (MState.pure v).m
def read (v : Ket Safe) := (projector v)ᵀ ⊗ₖ projector v

theorem axis (w : ℂ) (h : ‖w‖ = 1) (i j : Safe) :
    projector (turn w h) i j =
      ((if Bank.bit i then w else 1) * (starRingEnd ℂ) (if Bank.bit j then w else 1)) / 2 := by
  rw [projector,MState.pure_apply]
  simp only [Ket.apply,turn,map_mul,Complex.conj_ofReal]
  have k : (↑(Real.sqrt 2)⁻¹ : ℂ) * ↑(Real.sqrt 2)⁻¹ = 1/2 := by
    rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by positivity)]
    norm_num
  rw [mul_mul_mul_comm,k]
  ring

theorem choices (i : Safe) : i = z ∨ i = o := by
  rcases Bool.eq_false_or_eq_true (Bank.bit i) with h|h
  · right; exact Bank.bit.apply_eq_iff_eq.mp (by simpa [o] using h)
  · left; exact Bank.bit.apply_eq_iff_eq.mp (by simpa [z] using h)

theorem basis (i j k : Safe) :
    projector (Ket.basis k) i j = (if i=k then 1 else 0) * (if j=k then 1 else 0) := by
  simp [projector,MState.pure_apply,Ket.basis,Ket.apply,eq_comm]

set_option maxHeartbeats 2000000 in
theorem total :
    read v0 + read v1 + read plus + read minus + read leftI + read rightI = 1 + B + B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have c : z ≠ o := by decide
  simp only [read, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.one_apply, Prod.mk.injEq, corners, v0, v1, plus, minus, leftI, rightI, axis, basis]
  rcases choices i with rfl|rfl <;> rcases choices j with rfl|rfl <;>
    rcases choices k with rfl|rfl <;> rcases choices l with rfl|rfl <;>
    norm_num [c,Ne.symm c,show Bank.bit z=false from rfl,show Bank.bit o=true from rfl,
      Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

def weigh (d : D) (T : Joint) := ((J d).m * T).trace.re

theorem pay (d : D) (v : Ket Safe) : score d v = 2 * weigh d (read v) := by
  rw [point, ← send]
  simp only [weigh,read,projector,Complex.mul_re, Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero]

theorem average (d : D) : 3*six d = 1+2*pairScore d := by
  have h := congrArg (weigh d) total
  have e (A C : Joint) : weigh d (A+C) = weigh d A + weigh d C := by
    simp [weigh, mul_add,Matrix.trace_add]
  have t : weigh d 1 = 1 := by simp [weigh, MState.tr']
  rw [six, pay,pay,pay,pay,pay,pay,paired]
  simp only [e,t] at h
  change _ = 1 + 2 * weigh d B
  linarith

#print axioms blocks
#print axioms send
#print axioms guarantee
#print axioms total
#print axioms average

variable {n : ℕ}
def route (p : Prob) (t : ℕ) (enc : CPTPMap Safe (Wire n))
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (Λ : CPTPMap (Wire n) Safe) : D :=
  Λ ∘ₘ (later p Φ 0 t ∘ₘ enc)

set_option maxRecDepth 4096 in
theorem same (p : Prob) (t : ℕ) (enc : CPTPMap Safe (Wire n))
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (Λ : CPTPMap (Wire n) Safe) :
    pairScore (route p t enc Φ Λ) = readout p Φ (Joined.start enc) Λ t := by
  have h := run_add (p := p) (Φ := Φ) (ρ₀ := Joined.start enc) 0 t
  rw [Nat.zero_add,run] at h
  unfold pairScore J route readout
  rw [h, Joined.start, SealedMemory.prod_comp,SealedMemory.prod_comp,CPTPMap.compose_eq,CPTPMap.compose_eq]

def every (d : D) (f : ℝ) := ∀ v : Ket Safe, f ≤ score d v

theorem mean (d : D) {f : ℝ} (h : every d f) : f ≤ six d := by
  unfold six
  linarith [h v0,h v1,h plus,h minus,h leftI,h rightI]

/- The same construction passes the hardest single preparation.
    The ceiling already follows from the weaker six-state average. -/
set_option maxRecDepth 4096 in
theorem lifetime (p : Prob) {f : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (low : 2/3 < f) (high : f < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ (t : ℕ) (enc : CPTPMap Safe (Wire n))
        (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (Λ : CPTPMap (Wire n) Safe),
         c*n/Real.log n ≤ t ∧ (∀ j, (Φ j).IsUnitary) ∧ (∀ j, (Φ j).map 1 = 1) ∧
         every (route p t enc Φ Λ) f) ∧
      ∀ (t : ℕ) (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
        (Λ : CPTPMap (Wire n) Safe), (∀ j, (Φ j).map 1 = 1) →
        f ≤ six (route p t enc Φ Λ) → (t:ℝ) ≤ C*n/Real.log n := by
  obtain ⟨c,_,a,_,N,h⟩ := Lifetime.order p (δ := f/2) hp half (by linarith) (by linarith)
  obtain ⟨_,C,_,b,K,k⟩ := Lifetime.order p (δ := (3*f-2)/2) hp half (by linarith) (by linarith)
  refine ⟨c,C,a,b,max N K,?_⟩
  intro n hn
  obtain ⟨l,r⟩ := max_le_iff.mp hn
  constructor
  · obtain ⟨t,t0,enc,Φ,Λ,u,w,g⟩ := (h n l).1
    refine ⟨t,enc,Φ,Λ,t0,u,w,?_⟩
    intro v
    have e := guarantee (route p t enc Φ Λ) v
    rw [same] at e
    change 1/2+f/2 ≤ readout p Φ (Joined.start enc) Λ t at g
    linarith
  · intro t enc Φ Λ w m
    apply (k n r).2 t enc Φ Λ w
    have e := average (route p t enc Φ Λ)
    rw [same] at e
    linarith

#print axioms same
#print axioms mean
#print axioms lifetime
end ReturnTest
