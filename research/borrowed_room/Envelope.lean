import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- One measurement reports a sign and a word. Pairing opposite
   preparations avoids any assumption of separate word sectors. -/
noncomputable section
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder
namespace Envelope

variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def dot (A B : Mat) := (Aᴴ * B).trace.re

-- Positive contraction, with a Gram factor for the positive part.
structure Test (n : Type) [Fintype n] [DecidableEq n] where
  op : Matrix n n ℂ
  gram : ∃ C, op = Cᴴ * C
  rest : (1 - op).PosSemidef

lemma positive (A : Test n) : A.op.PosSemidef := by
  obtain ⟨C,h⟩ := A.gram
  rw [h]
  exact posSemidef_conjTranspose_mul_self C

lemma mixed (A : Test n) {B : Mat} (pos : B.PosSemidef) : 0 ≤ dot A.op B := by
  obtain ⟨C,h⟩ := A.gram
  rw [dot,(positive A).isHermitian.eq,h,trace_mul_cycle,trace_mul_cycle]
  simpa [Matrix.mul_assoc] using
    (Complex.nonneg_iff.mp (pos.mul_mul_conjTranspose_same C).trace_nonneg).1

lemma square (A : Test n) : dot A.op A.op ≤ A.op.trace.re := by
  have h := mixed A A.rest
  rw [dot, (positive A).isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, trace_sub,
      Complex.sub_re] at h
  rw [dot, (positive A).isHermitian.eq]
  exact sub_nonneg.mp h

lemma dist (A B : Test n) :
    dot (A.op-B.op) (A.op-B.op) ≤ A.op.trace.re + B.op.trace.re := by
  have e := mixed A (positive B)
  have f := mixed B (positive A)
  have a := square A
  have b := square B
  simp only [dot,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
    Complex.sub_re] at *
  linarith

omit [DecidableEq n] in
lemma young (P Q : Mat) :
    2 * √2 * dot P Q ≤ 2 * dot P P + dot Q Q := by
  let W := √2 • P - Q
  have sq : 0 ≤ dot W W :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self W).trace_nonneg).1
  have h := congrArg Complex.re (trace_conjTranspose (Pᴴ * Q))
  have sym : dot P Q = dot Q P := by simpa [dot] using h.symm
  have rt : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [W,dot,conjTranspose_sub,conjTranspose_smul,star_trivial,Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul] at sq
  rw [mul_sub,← mul_assoc,rt] at sq
  unfold dot at *
  rw [sym] at sq ⊢
  linarith

omit [DecidableEq n] in
lemma parallelogram (A B : Mat) :
    dot (A+B) (A+B) + dot (A-B) (A-B) = 2 * (dot A A + dot B B) := by
  simp only [dot,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

structure Answers (n : Type) [Fintype n] [DecidableEq n] where
  plus : Test n
  minus : Test n

def signs (A : Answers n) := A.plus.op - A.minus.op
def cost (A : Answers n) := A.plus.op.trace.re + A.minus.op.trace.re

structure Four (n : Type) [Fintype n] [DecidableEq n] where
  pp : Test n
  pm : Test n
  mp : Test n
  mm : Test n
  normalized : pp.op.trace.re = 1 ∧ pm.op.trace.re = 1 ∧
    mp.op.trace.re = 1 ∧ mm.op.trace.re = 1

def points (r : Four n) (A B : Answers n) :=
  dot (r.pp.op - r.mm.op) (signs A + signs B) +
  dot (r.pm.op - r.mp.op) (signs A - signs B)

lemma single (r : Four n) (A B : Answers n) :
    2 * √2 * points r A B ≤ 8 + 2 * (cost A + cost B) := by
  obtain ⟨e,f,g,h⟩ := r.normalized
  have a : dot (signs A) (signs A) ≤ cost A := dist _ _
  have b : dot (signs B) (signs B) ≤ cost B := dist _ _
  unfold points
  linarith only [a,b,e,f,g,h,dist r.pp r.mm,dist r.pm r.mp,
    parallelogram (signs A) (signs B),
    young (r.pp.op-r.mm.op) (signs A+signs B),
    young (r.pm.op-r.mp.op) (signs A-signs B)]

variable {L : Type} [Fintype L]
def complete (A : L → Answers n) :=
  ∑ i, ((A i).plus.op + (A i).minus.op) = 1

lemma total {A : L → Answers n} (h : complete A) :
    ∑ i, cost (A i) = Fintype.card n := by
  have t := congrArg (fun x : Mat => x.trace.re) h
  simpa [cost,trace_sum,Complex.re_sum,Finset.sum_add_distrib] using t

theorem ceiling (r : L → Four n) (A B : L → Answers n)
    (a : complete A) (b : complete B) (dim : (Fintype.card n : ℝ) ≤ 2 * Fintype.card L) :
    (∑ i, points (r i) (A i) (B i)) ≤ 4 * √2 * Fintype.card L := by
  have h := sum_le_sum (s:=univ) fun i _ => single (r i) (A i) (B i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    total a,total b,sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * √2 by positivity)
  have e : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linarith only [h,dim,congrArg (fun x : ℝ => x * Fintype.card L) e]


-- Count +1 or -1 only on responses carrying the correct word.
def cancelled (r : Four n) (A B : Answers n) :=
  (dot r.pp.op (signs A) + dot r.pp.op (signs B)) +
  (dot r.pm.op (signs A) - dot r.pm.op (signs B)) +
  (dot r.mp.op (signs B) - dot r.mp.op (signs A)) -
  (dot r.mm.op (signs A) + dot r.mm.op (signs B))

lemma opposite (r : Four n) (A B : Answers n) :
    cancelled r A B = points r A B := by
  simp only [cancelled,points,dot,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

-- Four starts per word, two questions. On a wrong-word response
-- the missing signed contribution is at most its probability.
theorem score (r : L → Four n) (A B : L → Answers n)
    (a : complete A) (b : complete B) (dim : (Fintype.card n : ℝ) ≤ 2 * Fintype.card L)
    (pos : (0:ℝ) < Fintype.card L) (hits errors : ℝ)
    (account : 2*hits - 8 * Fintype.card L ≤ (∑ i, cancelled (r i) (A i) (B i)) + errors) :
    2 * (hits / (8 * Fintype.card L)) - 1 - errors / (8 * Fintype.card L) ≤ √2 / 2 := by
  simp only [opposite] at account
  have h := ceiling r A B a b dim
  field_simp
  linarith

theorem time_share (e : ℝ) (lo : 0 ≤ e) :
    let t := min 1 (2*e)
    0 ≤ t ∧ t ≤ 1 ∧ t/2 ≤ e ∧ (1-t)*(3/4) + t = min 1 (3/4 + e/2) := by
  dsimp
  rcases le_total 1 (2*e) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : 1 ≤ 3/4 + e/2)]
    constructor; norm_num
    constructor; norm_num
    constructor <;> linarith
  · rw [min_eq_right h,min_eq_right (by linarith : 3/4 + e/2 ≤ 1)]
    exact ⟨by linarith,by linarith,by linarith,by ring⟩

theorem cancellation (yes no yesLost noLost : ℝ) (nonneg : 0 ≤ noLost) :
    2 * (yes + yesLost) - (yes + no + yesLost + noLost) ≤
      yes - no + (yesLost + noLost) := by linarith

-- Each fixed random tape has an affine bound, so mixing tapes is safe.
theorem average (p s e : L → ℝ) (base : ℝ) (hp : ∀ i, 0 ≤ p i)
    (unit : ∑ i, p i = 1) (h : ∀ i, s i ≤ base + e i / 2) :
    (∑ i, p i * s i) ≤ base + (∑ i, p i * e i) / 2 := by
  have z := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
  simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, unit, one_mul,
    ← mul_div_assoc, ← Finset.sum_div] using z

-- A real symmetric qubit matrix with entries (a,b;b,d) is a complex
-- Hermitian projection exactly when these three scalar entries agree.
def proj (a b d : ℝ) := a*a + b*b = a ∧ a*b + b*d = b ∧ b*b + d*d = d

theorem encode (u v : ℝ) (hu : u*u = 1) (hv : v*v = 1) :
    let t := √2 / 2
    let a := (1 + v*t) / 2
    let b := u*t / 2
    let d := (1 - v*t) / 2
    proj a b d ∧ a+d=1 ∧
      proj (1/2) (u/2) (1/2) ∧ proj ((1+v)/2) 0 ((1-v)/2) ∧
      a/2 + 2*b*(u/2) + d/2 = (1+t)/2 ∧
      a*((1+v)/2) + d*((1-v)/2) = (1+t)/2 := by
  have sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have us : (u * √2) ^ 2 = 2 := by rw [mul_pow,pow_two,pow_two,hu,sq];ring
  have vs : (v * √2) ^ 2 = 2 := by rw [mul_pow,pow_two,pow_two,hv,sq];ring
  have ux := congrArg (fun z : ℝ => z * √2) hu
  have vx := congrArg (fun z : ℝ => z * √2) hv
  dsimp [proj]
  refine ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩ <;> linarith

-- No restriction to real matrices or to separate copies of a qubit.
def effect (P : Mat) (pos : P.PosSemidef) (cap : (1-P).PosSemidef) : Test n :=
  ⟨P,CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (nonneg_iff_posSemidef.mpr pos),cap⟩

theorem joint_score (r : L → Four n) (A B : L → Answers n)
    (a : complete A) (b : complete B) (dim : (Fintype.card n : ℝ) ≤ 2 * Fintype.card L)
    (pos : (0:ℝ) < Fintype.card L)
    (yes no yesLost noLost : ℝ) (nonneg : 0 ≤ noLost)
    (mass : yes + no + yesLost + noLost = 8 * Fintype.card L)
    (kept : yes - no = ∑ i, cancelled (r i) (A i) (B i)) :
    (yes + yesLost) / (8 * Fintype.card L) ≤
      (1 + 1 / √2) / 2 + (yesLost + noLost) / (8 * Fintype.card L) / 2 := by
  have h := cancellation yes no yesLost noLost nonneg
  rw [mass,kept] at h
  have bound := score r A B a b dim pos _ _ h
  have k : 1 / √2 = √2 / 2 := by
    apply (div_eq_iff (by positivity : √2 ≠ 0)).mpr
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linarith

end Envelope

#print axioms Envelope.effect
#print axioms Envelope.opposite
#print axioms Envelope.joint_score
#print axioms Envelope.encode
#print axioms Envelope.average
#print axioms Envelope.time_share
