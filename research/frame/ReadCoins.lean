import ReadDigits

/- The incoming state can be rotated. Only its spectrum, including
   multiplicities, matters for the cost of an independent preparation. -/
noncomputable section
open Matrix Real Finset ReadDigits ReadPower ReadAllowance ReadPair AgeState
  AxesGain CornerAxes SignalPort WireNoise
open scoped MatrixOrder ComplexOrder
namespace ReadCoins
variable {n k : ℕ} {F R : Type} [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R]

def face (b : Bool) : ℝ := if b then 9/10 else 1/10

def coins (k : ℕ) (D : Matrix F F ℂ) :=
  ∃ (bits : F ≃ (Fin k → Bool)) (V : unitary (Matrix F F ℂ)),
    axes V D = diagR (fun x => ∏ i, face (bits x i))

theorem moment {D : Matrix F F ℂ} (d : density D) (h : coins k D) (r : ℝ) :
    power D r = mass r ^ k := by
  obtain ⟨bits,V,v⟩ := h
  rw [ReadPower.table d.1.isHermitian v]
  have pos (a : Bool) : 0 ≤ face a := by cases a <;> norm_num [face]
  let f (_i : Fin k) (a : Bool) := face a ^ r
  calc
    _ = ∑ x, ∏ i, f i (bits x i) := by
      apply sum_congr rfl
      intro x _
      rw [abs_of_nonneg (prod_nonneg (fun i _ => pos _))]
      exact (finset_prod_rpow univ (fun i => face (bits x i)) (fun i _ => pos _) r).symm
    _ = ∑ w : Fin k → Bool, ∏ i, f i (w i) :=
      Equiv.sum_comp bits (fun w => ∏ i, f i (w i))
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : Fin k => Bool) f).symm
    _ = _ := by simp [f,face,ReadDigits.mass]

theorem cost {D : Matrix F F ℂ} (d : density D) (h : coins k D) (r : ℝ) :
    ReadPrice.cost D r = k * ReadDigits.price r := by
  have card : Fintype.card F = 2^k := by
    obtain ⟨bits,_⟩ := h
    simpa [Fintype.card_fun] using Fintype.card_congr bits
  rw [ReadPrice.cost,card,Nat.cast_pow,Nat.cast_ofNat,log_pow,moment d h,log_pow,ReadDigits.price]
  ring

def supplied (k : ℕ) (P : Table n → Table n) :=
  ReadDepth.admitted k P ∧ ∀ r : ℝ, 0 < r → r < 1 → Pays P r (k * ReadDigits.price r)

theorem morning [Nonempty F] [Nonempty R] (e : (F × R) ≃ (AllWires.box n).pos)
    {D : Matrix F F ℂ} (d : density D) (h : coins k D)
    (U : AgeChannel.Box F R) (unit : Uᴴ * U = 1) :
    supplied k (fun X : Table n => (deliver D U (X.submatrix e e)).submatrix e.symm e.symm) := by
  have card : Fintype.card F = 2^k := by
    obtain ⟨bits,_⟩ := h
    simpa [Fintype.card_fun] using Fintype.card_congr bits
  obtain ⟨a,b⟩ := ReadStates.morning e d U unit card le_rfl
  refine ⟨a,?_⟩
  intro r lo hi
  rw [← cost d h r]
  exact b r lo hi

end ReadCoins
#print axioms ReadCoins.moment
#print axioms ReadCoins.cost
#print axioms ReadCoins.morning
