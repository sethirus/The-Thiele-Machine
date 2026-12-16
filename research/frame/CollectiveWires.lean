import CollectiveOptimum
import CollectiveLists
import CollectivePort

/- Realize the rank permutation on the port and working wires of the
   optimized model. The low rank digits and the flip remain on the port. -/
noncomputable section
open Matrix CollectiveOptimum CollectiveLists CollectivePort AgeState AgeNoise
open scoped ComplexOrder
namespace CollectiveWires
variable {n k : ℕ}

abbrev Code (k : ℕ) := (Bool × Bool) × Bool × Fin (2^(k-3))
abbrev Joint (k n : ℕ) := Bits k × Bits n

def number (m : ℕ) : Bits m ≃ Fin (2^m) :=
  let e : Bits m ≃ Fin (2^m) := Fintype.equivFinOfCardEq (by simp [Bits])
  e.trans (Equiv.swap (e (fun _ => false)) 0)

theorem zeros (m : ℕ) : number m (fun _ => false) = 0 := by
  simp [number]

def header (m : ℕ) : Bits (m+3) ≃ (Bool × Bool) × Bool × Fin (2^m) :=
  let pop (i : ℕ) : Bits (i+1) ≃ Bool × Bits i :=
    (Fin.consEquiv (fun _ : Fin (i+1) => Bool)).symm
  let tag := (pop (m+2)).trans (Equiv.prodCongr (Equiv.refl _)
    ((pop (m+1)).trans (Equiv.prodCongr (Equiv.refl _)
      ((pop m).trans (Equiv.prodCongr (Equiv.refl _) (number m))))))
  tag.trans (Equiv.prodAssoc _ _ _).symm

def code (enough : 3 ≤ k) : Bits k ≃ Code k :=
  (Equiv.cast (congrArg Bits (Nat.sub_add_cancel enough).symm)).trans (header (k-3))

def pack (enough : 3 ≤ k) (odd : Odd n) :
    Joint k n ≃ Box (2^(n-1)) (2^(k-3)) where
  toFun z := ((code enough z.1).1,(lists odd z.2).1,(lists odd z.2).2,(code enough z.1).2)
  invFun x := ((code enough).symm (x.1,x.2.2.2),
               (lists odd).symm (x.2.1,x.2.2.1))
  left_inv z := by simp
  right_inv x := by simp

def input (enough : 3 ≤ k) (cmd : Bool × Bool) : Bits k :=
  (code enough).symm (cmd,false,0)

def raw (enough : 3 ≤ k) (cmd : Bool × Bool) : Fresh k :=
  Matrix.diagonal fun i => if i = input enough cmd then 1 else 0

theorem legal (enough : 3 ≤ k) (cmd : Bool × Bool) : density (raw enough cmd) := by
  constructor
  · apply posSemidef_diagonal_iff.mpr
    intro i
    split <;> simp
  · simp [raw,trace,Matrix.diag]

def executes (enough : 3 ≤ k) (odd : Odd n) (g : Equiv.Perm (Joint k n)) :=
  ∀ (cmd : Bool × Bool) (x : Bits n),
    pack enough odd (g (input enough cmd,x)) =
      move (by positivity) (cmd,(lists odd x).1,(lists odd x).2,false,0)

theorem wiring (enough : 3 ≤ k) (odd : Odd n) :
    ∃ g : Equiv.Perm (Joint k n), executes enough odd g := by
  obtain ⟨f,rule⟩ := permutation (2^(n-1)) (by positivity : 0 < 2^(k-3))
  let e := pack enough odd
  refine ⟨(e.trans f).trans e.symm, ?_⟩
  intro cmd x
  change e (e.symm (f (e (input enough cmd,x)))) = _
  rw [Equiv.apply_symm_apply]
  have h : e (input enough cmd,x) =
      (cmd,(lists odd x).1,(lists odd x).2,false,0) := by simp [e,pack,input]
  rw [h]
  exact rule _ ⟨rfl,rfl⟩

def device (enough : 3 ≤ k) (g : Equiv.Perm (Joint k n)) : Machine k n where
  positive := by omega
  U := unit g
  unit := (unitary g).1
  letters := Set.range (raw enough)
  inhabited := Set.range_nonempty _
  valid := by rintro _ ⟨cmd,rfl⟩; exact legal enough cmd

theorem build (enough : 3 ≤ k) (odd : Odd n) :
    ∃ (M : Machine k n) (g : Equiv.Perm (Joint k n)),
      M.U = unit g ∧ M.letters = Set.range (raw enough) ∧ executes enough odd g := by
  obtain ⟨g,h⟩ := wiring enough odd
  exact ⟨device enough g,g,rfl,rfl,h⟩

end CollectiveWires
#print axioms CollectiveWires.zeros
#print axioms CollectiveWires.legal
#print axioms CollectiveWires.wiring
#print axioms CollectiveWires.build

namespace CollectiveWires
variable {n k : ℕ}

/- A true pole bit means most wires are false. Inverting the output
   in this case expresses all votes relative to the selected pole. -/
def target (cmd : Bool × Bool) (b : Bool) := if cmd.1 then cmd.2 else b

def relative (b : Bool) (x : Bits n) : Bits n := fun i => b ^^ x i

theorem normalize (odd : Odd n) (x : Bits n) :
    lists odd (relative (lists odd x).1 x) = (false, (lists odd x).2) := by
  cases h : (lists odd x).1
  · rw [show relative false x = x by funext i; simp [relative]]
    exact Prod.ext h rfl
  · rw [show relative true x = fun i => !(x i) by funext i; simp [relative], paired, h]
    rfl

theorem output {enough : 3 ≤ k} {odd : Odd n} {g : Equiv.Perm (Joint k n)}
    (law : executes enough odd g) (cmd : Bool × Bool) (x : Bits n) :
    let out := g (input enough cmd,x)
    let pole := target cmd (lists odd x).1
    relative pole out.2 = compress odd k x ∧
    (code enough out.1).1 = cmd ∧
    (code enough out.1).2.1 = ((lists odd x).1 ^^ pole) ∧
    (code enough out.1).2.2.val = (lists odd x).2.val % 2^(k-3) := by
  have h := law cmd x
  simp only [pack,Equiv.coe_fn_mk,move,Prod.mk.injEq] at h
  obtain ⟨a,b,c,tail⟩ := h
  refine ⟨?_,a,congrArg Prod.fst tail,congrArg Fin.val (congrArg Prod.snd tail)⟩
  apply (lists odd).injective
  simp only [compress,Equiv.apply_symm_apply]
  unfold target
  rw [← b, normalize, c]

theorem physical (enough : 3 ≤ k) (odd : Odd n) :
    ∃ (M : Machine k n) (g : Equiv.Perm (Joint k n)),
      M.U = unit g ∧ M.letters = Set.range (raw enough) ∧ executes enough odd g ∧
      ∀ (cmd : Bool × Bool) (x : Bits n),
        let pole := target cmd (lists odd x).1
        let z := relative pole (g (input enough cmd,x)).2
        0 ≤ CollectiveWash.excess z ∧
        CollectiveGain.ranked n k |CollectiveWash.excess x| (CollectiveWash.excess z) := by
  obtain ⟨M,g,u,letters,h⟩ := build enough odd
  refine ⟨M,g,u,letters,h,fun cmd x => ?_⟩
  dsimp only
  rw [(output h cmd x).1]
  exact prepares odd k x
end CollectiveWires
#print axioms CollectiveWires.normalize
#print axioms CollectiveWires.output
#print axioms CollectiveWires.physical
