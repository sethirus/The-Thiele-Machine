import OrbitDrawers
import Attain

/- The old notes label disjoint sectors. In one sector the
   partially transposed Bell projectors act as half a swap,
   with or without a simultaneous bit flip. Check both cases,
   including runs in which votes have gone wrong. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest Bank Majority Finset
namespace FourWay
variable {l m : ℕ}
abbrev Label (l m : ℕ) := Bit × Bit × Slot l m

def add (r : Bool) (x : Bit) : Bit := bit.symm (decide (bit x ≠ r))
theorem twice (r : Bool) (x : Bit) : add r (add r x) = x := by
  apply bit.injective
  cases r <;> simp [add]

theorem order (r s : Bool) (x : Bit) : add r (add s x) = add s (add r x) := by
  cases r <;> cases s <;> simp [add]

def send (r : Bool) (x : Label l m) : Label l m := (add r x.2.1, add r x.1,x.2.2)
def row (d : Slot l m) (r : Bool) : Matrix (Label l m) (Label l m) ℂ :=
  Matrix.of fun x y => if x.2.2 = d ∧ send r x = y then 1/2 else 0

set_option maxHeartbeats 600000 in
theorem product (d e : Slot l m) (r s : Bool) : Commute (row d r) (row e s) := by
  unfold Commute SemiconjBy
  ext x y
  have h : send r (send s x) = send s (send r x) := by simp only [send,order r s]
  simp only [Matrix.mul_apply,row,Matrix.of_apply,ite_and, ite_mul,zero_mul,
    Finset.sum_ite_eq,mem_univ,if_true,Finset.sum_ite_irrel,h]
  have k (r : Bool) : (send r x).2.2 = x.2.2 := rfl
  simp only [k]
  split_ifs <;> simp only [mul_zero,Finset.sum_const_zero]

def F (odd : Odd l) (m : ℕ) := (1 : Matrix Bit Bit ℂ) ⊗ₖ frame odd m
theorem unit (odd : Odd l) (m : ℕ) : (F odd m)ᴴ * F odd m = 1 := by
  rw [F,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,gram,
    Matrix.conjTranspose_one,Matrix.mul_one,Matrix.one_kronecker_one]

def install (odd : Odd l) (d : Slot l m) (r : Bool) :=
  F odd m * row d r * (F odd m)ᴴ

theorem compatible (odd : Odd l) (d e : Slot l m) (r s : Bool) :
    Commute (install odd d r) (install odd e s) := by
  have both (i j : Slot l m) (a b : Bool) :
      install odd i a * install odd j b = F odd m * (row i a * row j b) * (F odd m)ᴴ := by
    simp only [install,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (F odd m)ᴴ,unit,Matrix.one_mul]
  exact (both d e r s).trans (by rw [(product d e r s).eq,both])

#print axioms twice
#print axioms order
#print axioms product
#print axioms unit
#print axioms compatible
end FourWay
end
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest Bank Majority Finset FourWay
namespace FourBase
variable {l m : ℕ}
abbrev J (odd : Odd l) (d : Wire m) (s : Word l) :=
  (1 : Matrix Bit Bit ℂ) ⊗ₖ pick (idx odd d s)

theorem packed (odd : Odd l) (d : Wire m) (s : Word l) :
    J odd d s * (bell Bit).mat * (J odd d s)ᴴ =
      row ((vote odd s).2,d) (vote odd s).1 := by
  ext x y
  have e (a b : Bit) (t : Slot l m) :
      (a,t) = idx odd d s b ↔ b = add (vote odd s).1 a ∧ t = ((vote odd s).2,d) := by
    change (a,t) = (add (vote odd s).1 b,_) ↔ _
    rw [Prod.mk.injEq]
    have f (r : Bool) : a = add r b ↔ b = add r a := by
      constructor <;> rintro rfl <;> rw [twice]
    rw [f]
  rcases x with ⟨i,a,t⟩
  rcases y with ⟨j,b,u⟩
  simp only [J, Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply,pick,Matrix.of_apply,e,ite_and,
    ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,apply_ite (star : ℂ → ℂ),
    star_one,star_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.sum_ite_irrel,Finset.sum_const_zero,mem_univ,if_true]
  simp only [PairTest.swap (R := Bit) safe_two]
  have f (r : Bool) : i = add r b ↔ add r i = b := by
    constructor
    · rintro rfl; rw [twice]
    · intro h; rw [← h, twice]
  have ord (x y : Bit) : (i,x).swap = (j,y) ↔ x = j ∧ i = y := by rw [show (i,x).swap = (x,i) from rfl,Prod.mk.injEq]
  simp only [ord,f,row,send,Matrix.of_apply,Prod.mk.injEq]
  split_ifs <;> first | rfl | grind

def B (odd : Odd l) (d : Wire m) (s : Word l) :=
  (1 : Matrix Bit Bit ℂ) ⊗ₖ code odd d s

theorem packed_table (odd : Odd l) (d : Wire m) (s : Word l) :
    B odd d s * (bell Bit).mat * (B odd d s)ᴴ =
      install odd ((vote odd s).2,d) (vote odd s).1 := by
  have e : B odd d s = F odd m * J odd d s := by
    rw [F,J,← Matrix.mul_kronecker_mul, Matrix.one_mul];rfl
  rw [e,install,← packed odd d s,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem initial (odd : Odd l) (d : Wire m) (s : Word l) :
    (pt (OrbitReserve.start (Round.put odd d s))).mat =
      install odd ((vote odd s).2,d) (vote odd s).1 := by
  rw [OrbitReserve.start,← PairTest.channel]
  change (MatrixMap.id Safe ℂ ⊗ₖₘ MatrixMap.conj (code odd d s)) (bell Safe).mat = _
  rw [← MatrixMap.congruence_one_eq_id,MatrixMap.conj_kron]
  exact packed_table odd d s

#print axioms packed
#print axioms packed_table
#print axioms initial
end FourBase
end
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest Bank Majority Finset FourWay FourBase OrbitSigns CubeLaw
namespace FourShift
variable {l m : ℕ}

def cross (s : Word l) (u : Bits l) := univ.filter fun i => xor (decide (i ∈ s)) (u i)

theorem update (s : Word l) (u x : Bits l) :
    OrbitSigns.word u x * Vote.phase s x = Vote.phase (cross s u) x := by
  unfold OrbitSigns.word Vote.phase
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases b : i ∈ s <;> cases a : u i <;> cases x i <;>
    simp [sign,Vote.sign,cross,a,b]

theorem square (z d : Bits m) : OrbitSigns.word z d * OrbitSigns.word z d = 1 := by
  unfold OrbitSigns.word
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases a : z i <;> cases b : d i <;> norm_num [sign,a,b]

theorem expand (odd : Odd l) (d : Wire m) (s : Word l) (z : Bits (l+m)) :
    Z z * B odd d s =
      (OrbitSigns.word (Bank.splitAt l m z).2 d : ℂ) • B odd d (cross s (Bank.splitAt l m z).1) := by
  ext a b
  rw [Z,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  simp only [B,Matrix.kroneckerMap_apply, Bank.entry]
  have e : OrbitSigns.word z a.2 = OrbitSigns.word (Bank.splitAt l m z).1 (Bank.splitAt l m a.2).1 *
      OrbitSigns.word (Bank.splitAt l m z).2 (Bank.splitAt l m a.2).2 := by
    rw [OrbitSigns.word,Fin.prod_univ_add];rfl
  rw [e]
  split
  · rename_i h
    rw [h,← update]
    push_cast
    ring
  · simp

theorem slip (odd : Odd l) (d : Slot l m) (r : Bool) (z : Bits (l+m)) :
    ∃ e t, Z z * install odd d r * (Z z)ᴴ = install odd e t := by
  let s := (Majority.pairing odd).symm (r,d.1)
  have v : vote odd s = (r,d.1) := (Majority.pairing odd).right_inv _
  have e := packed_table odd d.2 s
  rw [v] at e
  let j := cross s (Bank.splitAt l m z).1
  refine ⟨((vote odd j).2,d.2),(vote odd j).1,?_⟩
  change _ = install odd ((vote odd j).2,d.2) (vote odd j).1
  rw [← packed_table,← show B odd d.2 s * (bell Bit).mat * (B odd d.2 s)ᴴ =
    install odd d r from e, ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (Z z)ᴴ,
    ← Matrix.conjTranspose_mul,expand,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← Complex.ofReal_mul,square,Complex.ofReal_one,one_smul]

#print axioms update
#print axioms square
#print axioms expand
#print axioms slip
end FourShift
end
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest Bank Majority Finset FourWay FourBase
namespace FourMove
variable {l m : ℕ}

def W (odd : Odd l) (π : Equiv.Perm (Slot l m)) := (1 : Matrix Bit Bit ℂ) ⊗ₖ Move.unit odd π

theorem carry (odd : Odd l) (π : Equiv.Perm (Slot l m)) (d e : Wire m) (s t : Word l)
    (same : (vote odd s).1 = (vote odd t).1)
    (go : π ((vote odd s).2,d) = ((vote odd t).2,e)) :
    W odd π * B odd d s = B odd e t := by
  rw [W,B,B,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  congr 1
  rw [Move.unit, code, code, Matrix.mul_assoc, ← Matrix.mul_assoc (frame odd m)ᴴ, gram, Matrix.one_mul]
  ext i j
  rw [select, select, select]
  have h : Move.perm π (idx odd d s j) = idx odd e t j := by
    simp only [Move.perm,idx,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,same,go]
  rw [h]

theorem order (odd : Odd l) (π : Equiv.Perm (Slot l m)) (d : Slot l m) (r : Bool) :
    W odd π * install odd d r * (W odd π)ᴴ = install odd (π d) r := by
  let word (b : Slot l m) := (Majority.pairing odd).symm (r,b.1)
  have v (b : Slot l m) : vote odd (word b) = (r,b.1) := (Majority.pairing odd).right_inv _
  have e (b : Slot l m) : B odd b.2 (word b) * (bell Bit).mat * (B odd b.2 (word b))ᴴ =
      install odd b r := by rw [packed_table,v]
  have f := carry odd π d.2 (π d).2 (word d) (word (π d)) (by rw [v,v]) (by rw [v,v])
  rw [← e, ← e (π d),← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (W odd π)ᴴ,
    ← Matrix.conjTranspose_mul,f]

#print axioms carry
#print axioms order
end FourMove
end
noncomputable section
open scoped Matrix ComplexOrder MatrixMap Kronecker
open PairTest Bank Majority Finset FourWay FourBase OrbitSigns CubeLaw QuantumMemory SealedMemory
namespace FourMix
variable {l m : ℕ}
abbrev T (n : ℕ) := Matrix (Space n) (Space n) ℂ

inductive built (odd : Odd l) (m : ℕ) : T (l+m) → Prop
  | base (d : Slot l m) (r : Bool) : built odd m (install odd d r)
  | sum (A : Bits (l+m) → T (l+m)) (p : Bits (l+m) → ℝ) (h : ∀ i, built odd m (A i)) :
      built odd m (∑ i, p i • A i)

variable {odd : Odd l} {X Y : T (l+m)}

theorem keep (x : built odd m X) (U : T (l+m))
    (ok : ∀ d : Slot l m, ∀ r, built odd m (U * install odd d r * Uᴴ)) :
    built odd m (U * X * Uᴴ) := by
  induction x with
  | base d r => exact ok d r
  | sum A p _ ih =>
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact .sum _ _ ih

theorem flip (x : built odd m X) (z : Bits (l+m)) : built odd m (Z z * X * (Z z)ᴴ) := by
  apply keep x
  intro d r
  obtain ⟨e,t,h⟩ := FourShift.slip odd d r z
  rw [h]
  exact .base _ _

theorem both (x : built odd m X) (y : built odd m Y) : Commute X Y := by
  induction x with
  | base d r =>
    induction y with
    | base e s => exact compatible odd d e r s
    | sum A p _ ih =>
      apply Commute.sum_right;intro i _;exact (ih i).smul_right (p i)
  | sum A p _ ih =>
    apply Commute.sum_left;intro i _;exact (ih i).smul_left (p i)

theorem noise (p : Prob) (ρ : MState (Space (l+m))) (x : built odd m (pt ρ).mat) :
    built odd m (pt (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange (l+m)))) ρ)).mat := by
  have e := OrbitSigns.channel p ρ
  rw [layer, PairTest.channel] at e
  rw [e,HermitianMat.mat_finset_sum]
  simp only [HermitianMat.mat_smul,shift,HermitianMat.conj_apply_mat]
  exact .sum _ _ (flip x)

theorem control (π : Equiv.Perm (Slot l m)) (ρ : MState (Space (l+m)))
    (x : built odd m (pt ρ).mat) :
    built odd m (pt (((CPTPMap.id (dIn := Safe)).prod (Move.control odd π)) ρ)).mat := by
  rw [← PairTest.channel]
  change built odd m ((MatrixMap.id Safe ℂ ⊗ₖₘ MatrixMap.conj (Move.unit odd π)) (pt ρ).mat)
  rw [← MatrixMap.congruence_one_eq_id, MatrixMap.conj_kron]
  refine keep x (FourMove.W odd π) ?_
  intro d r
  rw [FourMove.order]
  exact .base _ _

set_option maxRecDepth 4096 in
theorem every (odd : Odd l) (d : Wire m) (p : Prob) (π : ℕ → Equiv.Perm (Slot l m)) (j : ℕ) :
    Meet.agree (pt (run p (fun i => Move.control odd (π i))
      (OrbitReserve.start (Round.put odd d ∅)) j)) := by
  have h : built odd m (pt (run p (fun i => Move.control odd (π i))
      (OrbitReserve.start (Round.put odd d ∅)) j)).mat := by
    induction j with
    | zero => rw [run,initial];exact .base _ _
    | succ j ih =>
      rw [run,tick,SealedMemory.prod_comp,CPTPMap.compose_eq]
      have y := noise (odd := odd) (m := m) p (run p (fun i => Move.control odd (π i))
        (OrbitReserve.start (Round.put odd d ∅)) j) ih
      exact control (odd := odd) (π j) _ y
  intro a b
  rw [shift,shift,HermitianMat.conj_apply_mat,HermitianMat.conj_apply_mat]
  exact both (flip h a) (flip h b)

#print axioms keep
#print axioms flip
#print axioms both
#print axioms noise
#print axioms control
#print axioms every
end FourMix
end

/- Include the selected protocol in the smaller class at every time.
   Retain the success estimate even with all wrong votes present. -/
noncomputable section
open scoped Matrix MatrixMap
open Majority Vote Bank Store Move Round Guarantee SealedMemory
namespace FourAttain
variable {l m u h n : ℕ}

def can (p : Prob) (n t : ℕ) (f : ℝ) : Prop :=
  ∃ (enc : CPTPMap Bit (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
      (Λ : CPTPMap (Wire n) Bit),
    (∀ j, (Φ j).IsUnitary) ∧ (∀ j, (Φ j).map 1 = 1) ∧
      (∀ j, Meet.agree (PairTest.pt (run p Φ (OrbitReserve.start enc) j))) ∧
      f ≤ PairTest.readout p Φ (((CPTPMap.id (dIn := Bit)).prod enc) input) Λ t

set_option maxRecDepth 4096 in
theorem sealed (odd : Odd l) (L : Layout l m u h) (p : Prob)
    (init : start odd L = fun _ => false) :
    can p (l+m) (u+1) (1 - ((u:ℝ)+1)*Majority.failure p l) := by
  let d : Wire m := fun _ => false
  refine ⟨put odd d ∅, controls odd L, final odd m, fun j => unitary odd (shift L j),
    fun j => unital odd (shift L j), FourMix.every odd d p (shift L), ?_⟩
  have ready : fresh odd L 0 d := by rw [show d = start odd L from init.symm]; exact initial odd L
  have good := rounds odd L p u 0 (Nat.zero_add _) d ready
  unfold score endMap at good
  rw [SealedMemory.prod_comp, CPTPMap.compose_eq] at good
  have e := run_add (p := p) (Φ := controls odd L)
    (ρ₀ := packet odd d ∅ input) 0 (u+1)
  rw [Nat.zero_add, run] at e
  rw [← e] at good
  exact good

theorem finite (odd : Odd l) (p : Prob) {t : ℕ} (tp : 0 < t)
    (room : 1 + t*(l-1) ≤ n) :
    can p n t (1 - (t:ℝ)*Majority.failure p l) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  have lo : 0 < l := odd.pos
  rw [Nat.succ_mul] at room
  obtain ⟨h, eq⟩ : ∃ h, n = l + (u*(l-1)+h) :=
    ⟨n - (l + u*(l-1)), by omega⟩
  subst n
  obtain ⟨L, init⟩ := Attain.zeros odd u h
  rw [Nat.cast_succ]
  exact sealed odd L p init

open Real in
theorem lower (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (hq : (p:ℝ) < 1/2)
    (target : δ < 1/2) (hn : 1 < (n:ℝ)) (large : 1 ≤ log n)
    (slack : -log (1/2-δ) ≤ log n) (room : 2*rate p ≤ √(n:ℝ)) :
    ∃ t : ℕ, (n:ℝ)/(2*rate p*log n) ≤ t ∧ can p n t (1/2+δ) := by
  obtain ⟨l,odd,fit,cost,horizon,err⟩ :=
    blocks hp hq (sub_pos.mpr target) n hn large slack room
  have tp := Nat.div_pos fit odd.pos
  have use : 1 + (n/l)*(l-1) ≤ n := by
    have h := Nat.mul_sub_left_distrib (n/l) l 1
    rw [Nat.mul_one] at h
    have f := Nat.mul_le_mul_left (n/l) odd.pos
    rw [Nat.mul_one] at f
    omega
  obtain ⟨enc,Φ,Λ,un,fix,comm,success⟩ := finite odd p tp use
  exact ⟨n/l,horizon,enc,Φ,Λ,un,fix,comm,le_trans (by linarith) success⟩

open Real in
theorem asymptotic (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (hq : (p:ℝ) < 1/2)
    (target : δ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ t : ℕ, c * n / log n ≤ t ∧ can p n t (1/2+δ) := by
  obtain ⟨bp,bq⟩ := base_range hp hq
  have d := neg_pos.mpr (log_neg bp bq)
  have rp : 0 < rate p := by unfold rate; positivity
  let e := max 1 (-log (1/2-δ))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (1:ℝ) (exp e)) ((2*rate p)^2))
  refine ⟨(2*rate p)⁻¹, by positivity, N, ?_⟩
  intro n hn
  have big := hN.trans_le (Nat.cast_le.mpr hn)
  obtain ⟨h,room⟩ := max_lt_iff.mp big
  obtain ⟨np,lg⟩ := max_lt_iff.mp h
  have hi : e ≤ log n := by
    rw [← exp_le_exp, exp_log (show 0 < (n:ℝ) by linarith)]
    exact lg.le
  have hr : 2*rate p ≤ √(n:ℝ) := by
    exact (le_sqrt (by positivity) (by positivity)).mpr room.le
  obtain ⟨t,time,good⟩ := lower p hp hq target np (max_le_iff.mp hi).1 (max_le_iff.mp hi).2 hr
  exact ⟨t,le_trans (le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)) time,good⟩

#print axioms sealed
#print axioms finite
#print axioms lower
#print axioms asymptotic
end FourAttain
end
