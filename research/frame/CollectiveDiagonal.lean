import CollectiveWires

/- The wire model builds the wash recursively on block matrices.
   Compute its effect on a complete diagonal, keeping all port bits. -/
noncomputable section
open Matrix Finset WireNoise CollectiveOptimum CollectiveWash AgeNoise
namespace CollectiveDiagonal
variable {n : ℕ}

abbrev Basis (n : ℕ) := (AllWires.box n).pos
def prob (q : ℝ) (p : Basis n → ℝ) (y : Basis n) :=
  ∑ x, p x * law q ((digits n).symm x) ((digits n).symm y)

def join {S : Type} (x y : S → ℝ) := Sum.elim x y

theorem base (q : ℝ) (p : Bool → ℝ) :
    noise 0 q (classical p) = classical (prob (n := 0) q p) := by
  have e : prob (n := 0) q p = fun y : Bool => ∑ x, p x * bit q x y := by
    funext y
    apply sum_congr rfl
    intro x _
    simp [law, digits]
  rw [e]
  change WashSite.wash BlockEnergy.bit q (classical p) =
    classical (fun y => ∑ x : Bool, p x * bit q x y)
  ext i j
  cases i <;> cases j <;>
    simp [WashSite.wash,BlockEnergy.bit,SliceGain.tile,classical,bit,vote,Complex.real_smul] <;> ring

theorem old (n : ℕ) (q : ℝ) (p : Basis n ⊕ Basis n → ℝ) :
    BlockEnergy.old (noise n q) (classical p) =
    CornerGain.both (noise n q (classical (p ∘ Sum.inl)))
      (noise n q (classical (p ∘ Sum.inr))) := by
  have a : (classical p).toBlocks₁₁ = classical (p ∘ Sum.inl) := by
    ext; simp [toBlocks₁₁,classical,diagonal_apply]
  have b : (classical p).toBlocks₂₂ = classical (p ∘ Sum.inr) := by
    ext; simp [toBlocks₂₂,classical,diagonal_apply]
  have c : (classical p).toBlocks₁₂ = 0 := by ext; simp [toBlocks₁₂,classical]
  have d : (classical p).toBlocks₂₁ = 0 := by ext; simp [toBlocks₂₁,classical]
  rw [BlockEnergy.old,a,b,c,d,((WashProduct.laws (actual n)).2 q).zero]
  rfl

def mix {S : Type} (q : ℝ) (x y : S → ℝ) (b : Bool) (i : S) :=
  x i * bit q false b + y i * bit q true b

theorem add {S : Type} [DecidableEq S] (q : ℝ) (x y : S → ℝ) :
    WashSite.wash PauliBuilt.fresh q (CornerGain.both (classical x) (classical y)) =
    classical (join (mix q x y false) (mix q x y true)) := by
  ext i j
  cases i <;> cases j <;>
    simp [WashSite.wash,PauliBuilt.fresh,CornerGain.both,classical,Complex.real_smul,join,
      mix,bit,vote,diagonal_apply] <;> split <;> ring

theorem head (n : ℕ) (q : ℝ) (p : Basis (n+1) → ℝ) :
    prob (n := n+1) q p =
    join (mix q (prob (n := n) q (p ∘ Sum.inl)) (prob (n := n) q (p ∘ Sum.inr)) false)
         (mix q (prob (n := n) q (p ∘ Sum.inl)) (prob (n := n) q (p ∘ Sum.inr)) true) := by
  have L (i : Basis n) : (digits (n+1)).symm (Sum.inl i) =
      Fin.cons false ((digits n).symm i) := rfl
  have R (i : Basis n) : (digits (n+1)).symm (Sum.inr i) =
      Fin.cons true ((digits n).symm i) := rfl
  have cons (a b : Bool) (x y : Bits (n+1)) :
      law q (n := n+2) (Fin.cons a x) (Fin.cons b y) = bit q a b * law q x y := by
    unfold law
    rw [Fin.prod_univ_succ]
    simp
  have expand (y : Basis (n+1)) :
      prob q p y =
      (∑ i : Basis n, p (.inl i) * law q ((digits (n+1)).symm (.inl i)) ((digits (n+1)).symm y)) +
      (∑ i : Basis n, p (.inr i) * law q ((digits (n+1)).symm (.inr i)) ((digits (n+1)).symm y)) :=
    Fintype.sum_sum_type (fun i : Basis n ⊕ Basis n =>
      p i * law q ((digits (n+1)).symm i) ((digits (n+1)).symm y))
  funext y
  rw [expand]
  change Basis n ⊕ Basis n at y
  cases y <;> simp only [L,R,cons,join,Sum.elim_inl,Sum.elim_inr,mix,prob,Function.comp_apply,
    sum_mul] <;> congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem diagonal (n : ℕ) (q : ℝ) (p : Basis n → ℝ) :
    noise n q (classical p) = classical (prob q p) := by
  induction n with
  | zero => exact base q p
  | succ n ih =>
    rw [head, noise, WashProduct.extend, old, ih, ih, add]
end CollectiveDiagonal

namespace CollectiveDiagonal
open CollectiveWires AgeChannel
open scoped ComplexOrder
variable {k n : ℕ}

def state (h : 0 < k+n) (p : Joint k n → ℝ) : Table (k+n-1) :=
  classical (p ∘ (layout h).symm)

theorem valid (h : 0 < k+n) {p : Joint k n → ℝ} (hp : AgeEcho.Law p) :
    AgeState.density (state h p) := by
  constructor
  · exact posSemidef_diagonal_iff.mpr fun i => by simp [hp.1]
  · simp only [state,classical,trace_diagonal,Function.comp_apply,← Complex.ofReal_sum,
      Equiv.sum_comp, hp.2, Complex.ofReal_one]

theorem bitProb (q : ℝ) (a b : Bool) : bit q a b = AgeRisk.prob q (xor a b) := by
  cases a <;> cases b <;> simp [bit,vote,AgeRisk.prob,sub_eq_add_neg]

theorem transport {m : ℕ} (e : m = n) (q : ℝ) (x y : Bits m) :
    law q ((Equiv.cast (congrArg Bits e)) x) ((Equiv.cast (congrArg Bits e)) y) = law q x y := by
  subst m
  rfl

theorem wash (h : 0 < k+n) (q : ℝ) (p : Joint k n → ℝ) :
    noise (k+n-1) q (state h p) = state h (noisy q (split k n).symm p) := by
  rw [state, diagonal, state]
  apply congrArg classical
  funext y
  obtain ⟨z,rfl⟩ := (layout h).surjective y
  simp only [prob,Function.comp_apply,Equiv.symm_apply_apply,noisy]
  rw [← Equiv.sum_comp (layout h)]
  apply sum_congr rfl
  intro a _
  simp only [layout,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  rw [transport (Nat.sub_add_cancel h).symm q ((split k n).symm a) ((split k n).symm z)]
  simp only [law,bitProb,kernel]

theorem delivery (h : 0 < k+n) (enough : 3 ≤ k) (cmd : Bool × Bool)
    (p : Joint k n → ℝ) (g : Equiv.Perm (Joint k n)) :
    CollectiveDepth.port (layout h) (unit g) (raw enough cmd) (state h p) =
      state h (fun a => reset (input enough cmd) p (g.symm a)) := by
  have a : (state h p).submatrix (layout h) (layout h) = classical p := by
    ext i j
    simp [state,classical,diagonal_apply]
  have b : PortPower.fresh (raw enough cmd) (classical p) =
      install (input enough cmd) (classical p) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases hi : i = input enough cmd
    · subst i
      by_cases hj : j = input enough cmd
      · subst j
        simp [PortPower.fresh,PortPower.discard,raw,install]
      · simp [PortPower.fresh,raw,install,diagonal_apply,hj,Ne.symm hj]
    · simp [PortPower.fresh,raw,install,diagonal_apply,hi]
  rw [CollectiveDepth.port, a, SignalPort.deliver,b,replace]
  ext i j
  rw [submatrix_apply,permute]
  simp [state,classical,diagonal_apply]

theorem tick (h : 0 < k+n) (enough : 3 ≤ k) (cmd : Bool × Bool)
    (q : ℝ) (p : Joint k n → ℝ) (g : Equiv.Perm (Joint k n)) :
    noise (k+n-1) q (CollectiveDepth.port (layout h) (unit g) (raw enough cmd) (state h p)) =
      state h (step q (split k n).symm g (input enough cmd) p) := by
  rw [delivery,wash]; rfl
end CollectiveDiagonal
#print axioms CollectiveDiagonal.base
#print axioms CollectiveDiagonal.old
#print axioms CollectiveDiagonal.add
#print axioms CollectiveDiagonal.head
#print axioms CollectiveDiagonal.diagonal
#print axioms CollectiveDiagonal.valid
#print axioms CollectiveDiagonal.bitProb
#print axioms CollectiveDiagonal.transport
#print axioms CollectiveDiagonal.wash
#print axioms CollectiveDiagonal.delivery
#print axioms CollectiveDiagonal.tick
