import OrbitReadings
import Vote
import OrbitSpaces

/- One sign per marked wire. Product probabilities come from the
   original independent phase channel. A measurement permuted by
   these signs reads the corresponding lottery on its own labels. -/
noncomputable section
open QuantumMemory SealedMemory PairTest Signed OrbitReserve Spill Real HermitianMat
open scoped Matrix ComplexOrder RealInnerProductSpace MatrixMap
open Finset CubeLaw
namespace OrbitSigns
variable {n : ℕ}

def sign (m x : Bool) : ℝ := if m && x then -1 else 1
def word (m x : Bits n) : ℝ := ∏ i, sign (m i) (x i)
abbrev Space (n : ℕ) := Safe × Wire n
def Z (m : Bits n) : Matrix (Space n) (Space n) ℂ :=
  Matrix.diagonal fun i => (word m i.2 : ℂ)
def shift (m : Bits n) (X : H (Space n)) := X.conj (Z m)

theorem change (m t : Bits n) : Z m * Z t = Z (Chance.change m t) := by
  unfold Z
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [← Complex.ofReal_mul,word,← prod_mul_distrib]
  apply congrArg Complex.ofReal
  apply prod_congr rfl
  intro j _
  unfold Chance.change sign
  cases m j <;> cases t j <;> cases i.2 j <;> norm_num

theorem self (m : Bits n) : (Z m)ᴴ = Z m := by
  simp [Z,Matrix.diagonal_conjTranspose]

theorem undo (m : Bits n) : Z m * Z m = 1 := by
  rw [change]
  ext i j
  by_cases h : i = j <;> simp [Z,word,sign,Chance.change,Matrix.one_apply,h]

theorem entry (m : Bits n) (X : H (Space n)) (i j : Space n) :
    (shift m X).mat i j = (word m i.2 : ℂ) * X.mat i j * (word m j.2 : ℂ) := by
  change (Z m * X.mat * (Z m)ᴴ) i j = _
  rw [self,Z,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem product (p : ℝ) (x y : Bits n) :
    (∑ m, Chance.throws p m * word m x * word m y) =
      ∏ i, if x i = y i then 1 else 1-2*p := by
  let f (i : Fin n) (m : Bool) :=
    (if m then p else 1-p) * sign m (x i) * sign m (y i)
  have e (i : Fin n) : (∑ m, f i m) = if x i = y i then 1 else 1-2*p := by
    cases hx : x i <;> cases hy : y i <;> simp [f,sign,hx,hy] <;> ring
  simp_rw [← e]
  rw [Fintype.prod_sum f]
  exact sum_congr rfl fun m _ => by simp only [f,prod_mul_distrib,Chance.throws,word]

theorem channel (p : Prob) (x : MState (Space n)) :
    (layer n p).act (pt x) = ∑ m, Chance.throws p m • shift m (pt x) := by
  rw [layer,PairTest.channel]
  apply HermitianMat.ext
  ext i j : 1
  simp only [HermitianMat.mat_finset_sum, Matrix.sum_apply, mat_smul,Matrix.smul_apply,entry]
  change (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x).m
      (j.1,i.2) (i.1,j.2) = _
  rw [Vote.layer,Vote.mixture,← product,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [PairTest.pt,mat_mk,Matrix.of_apply,Complex.real_smul,Complex.ofReal_mul]
  ring
theorem ordinary (p : Prob) (x : MState (Space n)) :
    (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x).M =
      ∑ m, Chance.throws p m • shift m x.M := by
  apply HermitianMat.ext
  ext i j : 1
  simp only [HermitianMat.mat_finset_sum, Matrix.sum_apply, mat_smul,Matrix.smul_apply,entry,MState.mat_M]
  rw [Vote.layer,Vote.mixture,← product,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem against (P X : H (Space n)) (m : Bits n) : ⟪P,shift m X⟫ = ⟪shift m P,X⟫ := by
  rw [inner_eq_re_trace,inner_eq_re_trace]
  change (P.mat * (Z m * X.mat * (Z m)ᴴ)).trace.re =
    (Z m * P.mat * (Z m)ᴴ * X.mat).trace.re
  rw [self,← Matrix.mul_assoc,Matrix.trace_mul_comm _ (Z m)]
  simp only [Matrix.mul_assoc]

theorem fair (n : ℕ) (m : Bits n) :
    Chance.throws PairTest.fair m = Chance.fair n := by
  have e (i : Fin n) : (if m i then (PairTest.fair:ℝ) else 1-(PairTest.fair:ℝ)) = 1/2 := by
    cases m i <;> norm_num [PairTest.fair]
  simp [Chance.throws,e,Chance.fair]
#print axioms change
#print axioms self
#print axioms undo
#print axioms entry
#print axioms product
#print axioms channel
#print axioms ordinary
#print axioms against
#print axioms fair
end OrbitSigns

noncomputable section
open QuantumMemory SealedMemory PairTest Signed OrbitReserve Spill Real HermitianMat
open scoped Matrix ComplexOrder RealInnerProductSpace MatrixMap
open Finset CubeLaw OrbitSigns ReadDrawers ReadWeights
namespace Moving
variable {n k : ℕ} {d : Fin k → ℕ}
variable (M : POVM (ReadDrawers.Cells d) (Space n)) (r : ∀ i, OrbitMap.Action n (Fin (d i)))

def exchange : Prop := ∀ i j m, shift m (M.mats ⟨i,j⟩) = M.mats ⟨i,(r i).run m j⟩

theorem self_inv {D : Type} (a : OrbitMap.Action n D) (m : Bits n) (j : D) :
    (a.run m).symm j = a.run m j := by
  apply (a.run m).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨x,rfl⟩ := a.reach j
  rw [← a.after,← a.after,← Slips.assoc,Slips.twice]

variable (x : MState (Space n))

theorem noise (p : Prob) (h : exchange M r) (i : Fin k) :
    signed M (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x) i =
      Piles.after (r i) p (signed M x i) := by
  funext j
  unfold signed Piles.after
  rw [← PairTest.channel]
  change ⟪_, (layer n p).act (pt x)⟫ = _
  rw [OrbitSigns.channel,inner_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_right,against,h,self_inv]

theorem wash (h : exchange M r) (i : Fin k) (j : Fin (d i)) :
    ⟪M.mats ⟨i,j⟩,(layer n PairTest.fair).act (pt x)⟫ =
      (∑ m, signed M x i ((r i).run m j)) * Chance.fair n := by
  rw [OrbitSigns.channel,inner_sum,mul_comm, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_right,against,h,OrbitSigns.fair]
  rfl

theorem reference (h : exchange M r) (i : Fin k) (j : Fin (d i)) :
    ref M (pinching_map (Fresh.soap Safe (Wire n)) x) i j =
      (∑ m, ref M x i ((r i).run m j)) * Chance.fair n := by
  have e := ordinary PairTest.fair (pour n x)
  rw [joint_noise,PairTest.fair_erase,erased_all] at e
  have a : pour n (pinching_map (Fresh.soap Safe (Wire n)) x) =
      pinching_map (Fresh.soap Safe (Wire n)) (pour n x) :=
    Fresh.comm MState.uniform x
  change ⟪M.mats ⟨i,j⟩,(pour n _).M⟫ = _
  rw [a]
  unfold Fresh.soap
  rw [e,inner_sum,mul_comm,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [real_inner_smul_right,against,h,OrbitSigns.fair]
  rfl

theorem sampled (p : Prob) (h : exchange M r) (before : pureSign M (pt x))
    (after : pureSign M ((layer n p).act (pt x))) :
    rows p x (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x) := by
  rw [layer, PairTest.channel] at after
  exact ReadDrawers.build M r x _ p before after (noise M r x p h)
    (fun i => wash M r x h i _) (reference M r x h)
#print axioms self_inv
#print axioms noise
#print axioms wash
#print axioms reference
#print axioms sampled
end Moving
