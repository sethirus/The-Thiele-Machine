import OrbitSigns
import Cut

/- Two names for a drawer. Split by all sign questions, then
   index copies by flip masks so the group action is explicit. -/
noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open Spill HermitianMat Finset
namespace Divide
variable {A I : Type} [Fintype A] [DecidableEq A]

def fixed (E P : H A) := E.mat * P.mat = 0 ∨ E.mat * P.mat = E.mat

def side (F : H A) (b : Bool) := if b then F else 1-F
def split (E F : H A) (b : Bool) := E.conj (side F b).mat

theorem parts (F : H A) (proj : F.mat*F.mat = F.mat) :
    ∑ b, split 1 F b = 1 := by
  rw [Fintype.sum_bool]
  apply HermitianMat.ext
  simp only [split,side,if_true,Bool.false_eq_true,if_false,mat_add,conj_apply_mat,
    conjTranspose_mat,mat_one,Matrix.mul_one]
  rw [mat_sub,mat_one]
  noncomm_ring [proj]

theorem current (E F : H A) (proj : F.mat*F.mat = F.mat) (b : Bool) :
    fixed (split E F b) F := by
  simp only [fixed,split,conj_apply_mat,conjTranspose_mat]
  cases b
  · left
    rw [Matrix.mul_assoc]
    simp only [side,Bool.false_eq_true,if_false,mat_sub,mat_one,Matrix.sub_mul,Matrix.one_mul,
      proj,sub_self,Matrix.mul_zero]
  · right
    simp only [side,if_true,Matrix.mul_assoc,proj]

theorem earlier (E F P : H A) (h : fixed E P) (c : Commute F.mat P.mat) (b : Bool) :
    fixed (split E F b) P := by
  have e : Commute (side F b).mat P.mat := by
    cases b
    · rw [side,if_neg (by decide),mat_sub,mat_one]
      exact (Commute.one_left _).sub_left c
    exact c
  simp only [fixed,split,conj_apply_mat,conjTranspose_mat]
  rw [Matrix.mul_assoc _ (side F b).mat P.mat,e.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ E.mat P.mat]
  rcases h with h|h <;> simp [h]

theorem family (P : I → H A) (pr : ∀ i, (P i).mat * (P i).mat = (P i).mat)
    (comm : ∀ i j, Commute (P i).mat (P j).mat) (L : List I) :
    ∃ k : ℕ, ∃ M : POVM (Fin k) A, ∀ i ∈ L, ∀ j, fixed (M.mats j) (P i) := by
  induction L with
  | nil =>
    exact ⟨1,⟨fun _ => 1,fun _ => zero_le_one,by simp⟩,by simp⟩
  | cons i L ih =>
    obtain ⟨k,M,h⟩ := ih
    let e := (Fintype.equivFin (Bool × Fin k)).symm
    let f (x : Bool × Fin k) := split (M.mats x.2) (P i) x.1
    have unit : ∑ j, f (e j) = 1 := by
      rw [Equiv.sum_comp e f,Fintype.sum_prod_type]
      simp only [f,split,← map_sum,M.normalized]
      exact parts (P i) (pr i)
    let N : POVM (Fin (Fintype.card (Bool × Fin k))) A :=
      ⟨fun j => f (e j),fun j => conj_nonneg _ (M.nonneg _),unit⟩
    refine ⟨_,N,?_⟩
    intro t ht j
    rcases List.mem_cons.mp ht with rfl | ht
    · exact current _ _ (pr _) _
    · exact earlier _ _ _ (h t ht _) (comm _ _) _

theorem separates (E X : H A) (h : fixed E (test X)) :
    ⟪E,X⁻⟫ = 0 ∨ ⟪E,X⁺⟫ = 0 := by
  obtain ⟨_,m,p⟩ := Cut.signs X
  rcases h with h|h
  · left
    rw [inner_eq_re_trace,← m,← Matrix.mul_assoc,h,Matrix.zero_mul,Matrix.trace_zero]
    rfl
  · right
    rw [inner_eq_re_trace,← p,← Matrix.mul_assoc,mat_sub,mat_one,Matrix.mul_sub,
      Matrix.mul_one,h,sub_self,Matrix.zero_mul,Matrix.trace_zero]
    rfl
#print axioms parts
#print axioms current
#print axioms earlier
#print axioms family
#print axioms separates
end Divide

noncomputable section
open PairTest Spill HermitianMat CubeLaw OrbitSigns ReadDrawers Finset
open scoped Matrix ComplexOrder RealInnerProductSpace
namespace Double
variable {n k : ℕ}

def number (n : ℕ) := Fintype.card (Bits n)
def key (n : ℕ) : Fin (number n) ≃ Bits n := (Fintype.equivFin _).symm
def flip (m : Bits n) (j : Fin (number n)) :=
  (key n).symm (Chance.change (key n j) m)
theorem twice (m : Bits n) (j : Fin (number n)) : flip m (flip m j) = j := by
  simp only [flip,Equiv.apply_symm_apply,Slips.twice,Equiv.symm_apply_apply]

def action (n : ℕ) : OrbitMap.Action n (Fin (number n)) where
  point := (key n).symm (fun _ => false)
  run m := ⟨flip m,flip m,twice m,twice m⟩
  after x m j := by
    change flip (Chance.change x m) j = flip m (flip x j)
    simp only [flip,Equiv.apply_symm_apply,Slips.assoc]
  reach j := by
    refine ⟨key n j,?_⟩
    change flip (key n j) ((key n).symm (fun _ => false)) = j
    simp [flip,show ∀ z : Bits n, Chance.change (fun _ => false) z = z from by
      intro z;funext i;simp [Chance.change]]

theorem shifted (m : Bits n) : shift m 1 = 1 := by
  apply HermitianMat.ext
  rw [shift,conj_apply_mat,mat_one,Matrix.mul_one,self,undo]

theorem chain (m t : Bits n) (X : H (Space n)) :
    shift m (shift t X) = shift (Chance.change t m) X := by
  rw [shift,shift,conj_conj,OrbitSigns.change,Slips.comm]
  rfl

variable (M : POVM (Fin k) (Space n))

def row (j : Fin k) (m : Bits n) := Chance.fair n • shift m (M.mats j)
theorem normalized : ∑ a : ReadDrawers.Cells (fun _ : Fin k => number n),
    row M a.1 (key n a.2) = 1 := by
  rw [Fintype.sum_sigma]
  simp_rw [Equiv.sum_comp (key n) (row M _)]
  rw [sum_comm]
  have e (m : Bits n) : ∑ i, row M i m = Chance.fair n • (1 : H (Space n)) := by
    simp only [row,shift,← Finset.smul_sum,← map_sum,M.normalized]
    rw [show (1 : H (Space n)).conj (Z m) = 1 from shifted m]
  simp_rw [e]
  rw [← Finset.sum_smul,Chance.unit,one_smul]

def observe : POVM (ReadDrawers.Cells (fun _ : Fin k => number n)) (Space n) where
  mats a := row M a.1 (key n a.2)
  nonneg a := smul_nonneg (by unfold Chance.fair;positivity) (conj_nonneg _ (M.nonneg _))
  normalized := normalized M

theorem exchange : Moving.exchange (observe M) (fun _ => action n) := by
  intro i j m
  change shift m (Chance.fair n • shift (key n j) (M.mats i)) =
    Chance.fair n • shift (key n (flip m j)) (M.mats i)
  rw [flip,Equiv.apply_symm_apply,← chain]
  apply HermitianMat.ext
  rw [shift,conj_apply_mat,mat_smul,Matrix.mul_smul,Matrix.smul_mul,mat_smul]
  rfl

#print axioms twice
#print axioms action
#print axioms shifted
#print axioms chain
#print axioms normalized
#print axioms exchange
end Double

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open PairTest Spill HermitianMat CubeLaw OrbitSigns ReadDrawers Finset Divide
namespace Tally
variable {n k : ℕ}

def U (m : Bits n) : Matrix.unitaryGroup (Space n) ℂ :=
  ⟨Z m,by
    change (Z m)ᴴ * Z m = 1 ∧ Z m * (Z m)ᴴ = 1
    rw [self,undo];exact ⟨rfl,rfl⟩⟩

theorem test_shift (m : Bits n) (X : H (Space n)) :
    test (shift m X) = shift m (test X) := by
  unfold test
  exact HermitianMat.cfc_conj_unitary _ _ (U m)

theorem pass (m : Bits n) (X E : H (Space n)) (c : ℝ)
    (h : fixed E (test (shift m X))) : fixed (c • shift m E) (test X) := by
  rw [test_shift] at h
  have e : (c • shift m E).mat * (test X).mat =
      c • (Z m * (E.mat * (shift m (test X)).mat) * Z m) := by
    simp only [shift,mat_smul,conj_apply_mat,self,Matrix.smul_mul]
    simp only [Matrix.mul_assoc,undo,Matrix.mul_one]
  rw [fixed,e]
  rcases h with h|h
  · left
    rw [h,Matrix.mul_zero,Matrix.zero_mul,smul_zero]
  · right
    rw [h,mat_smul,shift,conj_apply_mat,self]

theorem reads (M : POVM (Fin k) (Space n)) (X : H (Space n))
    (h : ∀ m j, fixed (M.mats j) (test (shift m X))) :
    pureSign (Double.observe M) X := by
  rintro ⟨j,i⟩
  exact separates _ _ (pass _ _ _ _ (h (Double.key n i) j))

def table (X Y : H (Space n)) (a : Bool × Bits n) :=
  shift a.2 (if a.1 then X else Y)

theorem resolve (X Y : H (Space n))
    (comm : ∀ i j, Commute (table X Y i).mat (table X Y j).mat) :
    ∃ k : ℕ, ∃ M : POVM (Fin k) (Space n),
      pureSign (Double.observe M) X ∧ pureSign (Double.observe M) Y := by
  let P i := test (table X Y i)
  have c (i j) : Commute (P i).mat (P j).mat := ((comm i j).cfc_left _).cfc_right _
  obtain ⟨l,M,h⟩ := family P (fun i => (Cut.signs _).1) c univ.toList
  refine ⟨l,M,reads M X (fun m => h (true,m) (by simp)),reads M Y (fun m => h (false,m) (by simp))⟩

#print axioms test_shift
#print axioms pass
#print axioms reads
#print axioms resolve
end Tally

noncomputable section
open scoped Matrix ComplexOrder RealInnerProductSpace
open PairTest Spill HermitianMat CubeLaw OrbitSigns ReadDrawers Finset Divide
open QuantumMemory SealedMemory OrbitReserve Real
namespace Meet
variable {n : ℕ}

def agree (X : H (Space n)) :=
  ∀ i j, Commute (shift i X).mat (shift j X).mat

theorem average (X : H (Space n)) (p : ℝ) (m : Bits n) :
    (shift m (∑ t, Chance.throws p t • shift t X)).mat =
      ∑ t, Chance.throws p t • (shift (Chance.change t m) X).mat := by
  rw [shift]
  rw [map_sum,mat_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conj_apply_mat,mat_smul,Matrix.mul_smul,Matrix.smul_mul,← Double.chain m i X]
  rfl

theorem together (X : H (Space n)) (p : ℝ) (a : agree X) (i j : Bool × Bits n) :
    let Y := ∑ m, Chance.throws p m • shift m X
    Commute (Tally.table X Y i).mat (Tally.table X Y j).mat := by
  intro Y
  have first (m : Bits n) (b : Bool × Bits n) :
      Commute (shift m X).mat (Tally.table X Y b).mat := by
    unfold Tally.table
    split
    · exact a _ _
    unfold Y
    rw [average]
    apply Commute.sum_right
    intro t _
    exact (a m _).smul_right _
  unfold Tally.table
  split
  · exact first _ _
  unfold Y
  rw [average]
  apply Commute.sum_left
  intro t _
  exact (first _ j).smul_left _

theorem one (p : Prob) (x : MState (Space n)) (a : agree (pt x)) :
    rows p x (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x) := by
  have c (i j) : Commute (Tally.table (pt x) ((layer n p).act (pt x)) i).mat
      (Tally.table (pt x) ((layer n p).act (pt x)) j).mat := by
    rw [OrbitSigns.channel]
    exact together _ p a i j
  obtain ⟨k,M,b,d⟩ := Tally.resolve _ _ c
  exact Moving.sampled (Double.observe M) (fun _ => Double.action n) x p
    (Double.exchange M) b d

theorem ceiling {p : Prob} {δ c : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (cp : 0 < c)
    (hn : 1 < (n:ℝ)) (large : -4*Real.log (2*Tuesdays.base p δ) ≤ Real.log n)
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (unital : ∀ j, (Φ j).map 1 = 1)
    (enc : CPTPMap Safe (Wire n)) (Λ : CPTPMap (Wire n) Safe)
    {t : ℕ} (ok : 1/2 + δ ≤ readout p Φ (start enc) Λ t)
    (s : Finset ℕ) (sub : s ⊆ range t) (many : c*t ≤ s.card)
    (comm : ∀ j ∈ s, agree (pt (run p Φ (start enc) j))) :
    (t:ℝ) ≤ (max 2 (8*Fraction.factor p δ)/c) * n/Real.log n := by
  apply from_readings p Φ enc s sub hp half unital dp cp hn large many Λ ok
  intro j hj
  have a := one p _ (comm j hj)
  rw [joint_noise] at a
  exact a
#print axioms average
#print axioms together
#print axioms one
#print axioms ceiling
end Meet
