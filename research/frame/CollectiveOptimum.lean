import CollectiveDepth
import CollectiveHistory
import Mathlib.Data.Nat.Lattice

/- Optimize over all finite working widths in a family. At each width
   use one fixed port, input alphabet and unitary for both histories.
   Time in the past runs backwards, then forwards on the common suffix. -/
noncomputable section
open Matrix Real Filter WireNoise SignalSize SignalPort SignalChain AgeState
  ReadDepth ReadStretch ReadAllowance ReadPair ReservoirLimit PortHistory CollectiveDepth
open scoped Topology
namespace CollectiveOptimum

abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Fresh (k : ℕ) := Matrix (Bits k) (Bits k) ℂ

/- Box zero already has one wire. The outer sum chooses the first
   bit and the remaining bits index the smaller box in that summand. -/
def digits : (n : ℕ) → Bits (n+1) ≃ (AllWires.box n).pos
  | 0 => {
      toFun := fun x => x 0
      invFun := fun b _ => b
      left_inv := fun x => by funext i; exact congrArg x (by omega)
      right_inv := fun _ => rfl }
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+2) => Bool)).symm.trans
      ((Equiv.prodCongr (Equiv.refl Bool) (digits n)).trans (Equiv.boolProdEquivSum _))

def split (k m : ℕ) : Bits (k+m) ≃ Bits k × Bits m where
  toFun x := (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd k i))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := by ext <;> simp [Fin.append_left, Fin.append_right]

def layout {k m : ℕ} (positive : 0 < k+m) :
    Bits k × Bits m ≃ (AllWires.box (k+m-1)).pos :=
  (split k m).symm.trans ((Equiv.cast (congrArg Bits
    (Nat.sub_add_cancel positive).symm)).trans (digits (k+m-1)))

structure Machine (k m : ℕ) where
  positive : 0 < k+m
  U : AgeChannel.Box (Bits k) (Bits m)
  unit : Uᴴ * U = 1
  letters : Set (Fresh k)
  inhabited : letters.Nonempty
  valid : ∀ D ∈ letters, density D

variable {q ε : ℝ} {k m T : ℕ}

structure Echo (M : Machine k m) (q : ℝ) where
  state : ℕ → Table (k+m-1)
  letter : ℕ → Fresh k
  valid : ∀ i, density (state i)
  allowed : ∀ i, letter i ∈ M.letters
  step : ∀ i, state i = noise (k+m-1) q
    (port (layout M.positive) M.U (letter i) (state (i+1)))

def separates (M : Machine k m) (q ε : ℝ) (T : ℕ) :=
  ∃ X Y : Echo M q, (∀ i < T, X.letter i = Y.letter i) ∧
    ε < amt (SignalEcho.half (X.state 0) - SignalEcho.half (Y.state 0))

theorem suffix {M : Machine k m} (X : Echo M q) (C : ℕ → Fresh k)
    (h : ∀ i < T, C i = X.letter (T-1-i)) :
    trajectory (k+m-1) q (fun i => port (layout M.positive) M.U (C i)) (X.state T) T =
      X.state 0 := by
  have eq (j : ℕ) (le : j ≤ T) :
      trajectory (k+m-1) q (fun i => port (layout M.positive) M.U (C i)) (X.state T) j =
        X.state (T-j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [trajectory,ih (by omega), h j le]
      conv => rhs; rw [X.step]
      rw [show T-1-j = T-(j+1) by omega, show T-(j+1)+1 = T-j by omega]
  simpa using eq T le_rfl

theorem actualPair {M : Machine k m} (h : separates M q ε T) : witness q ε k T := by
  obtain ⟨X,Y,common,test⟩ := h
  let C := fun i => X.letter (T-1-i)
  refine fixedPort (layout M.positive) M.U M.unit (by simp [Bits])
    (fun i => X.letter (T+i)) (fun i => Y.letter (T+i)) C
    (fun i => M.valid _ (X.allowed _)) (fun i => M.valid _ (Y.allowed _))
    (fun i _ => M.valid _ (X.allowed _)) (fun i => X.state (T+i))
    (fun i => Y.state (T+i)) (fun i => X.valid _) (fun i => Y.valid _)
    (fun i => X.step _) (fun i => Y.step _) ?_
  simp only [Nat.add_zero]
  rw [suffix X C (T := T) (fun _ _ => rfl),
      suffix Y C (T := T) (fun i lt => common _ (by omega))]
  exact test

/- A larger budget is an allowance. No new wires are added to the machine. -/
theorem allowance {w : ℕ} (le : k ≤ w) (h : witness q ε k T) : witness q ε w T := by
  obtain ⟨n,P,X,Y,hP,x,y,test⟩ := h
  have pay : (k:ℝ) * log 2 ≤ w * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le) (log_pos (by norm_num)).le
  have lift (Z : ℕ → Table n) (z : SignalEcho.History n q (k * log 2) Z) :
      SignalEcho.History n q (w * log 2) Z := by
    refine ⟨z.state, fun i => ?_⟩
    obtain ⟨D,d,e⟩ := z.earlier i
    exact ⟨D,SignalStates.increase d pay,e⟩
  refine ⟨n,P,X,Y,fun i lt => ⟨SignalStates.increase (hP i lt).1 pay,?_⟩,
    lift X x,lift Y y,test⟩
  intro r lo hi
  exact ReadAllowance.more ((hP i lt).2 r lo hi)
    (mul_le_mul_of_nonneg_left pay (div_nonneg (sub_nonneg.mpr hi.le) lo.le))

theorem finite (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (k : ℕ) :
    ∃ N : ℕ, ∀ T, witness q ε k T → T < N := by
  let c := (∑' j, AgeSeries.term (q^2) j) + 1
  obtain ⟨K,U⟩ := ReadStates.uniform lo hi ep (c := c) (by unfold c; linarith)
  let w := k + K + 1
  have pos : (0:ℝ) < w := by unfold w; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (c * w * log 2))
  refine ⟨N, fun T h => ?_⟩
  obtain ⟨n,P,X,Y,hP,x,y,test⟩ := allowance (w := w) (by unfold w; omega) h
  have r := U w (by unfold w; omega) n T P hP X Y x y test
  have e := (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mp
    ((div_le_iff₀ pos).mp r)
  have v := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < ((T+1:ℕ):ℝ))).mp e
  have t : T + 1 < N := by exact_mod_cast v.trans_lt hN
  omega

def depth (M : Machine k m) (q ε : ℝ) :=
  sInf {T | ¬ separates M q ε T}

theorem least (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (M : Machine k m) :
    IsLeast {T | ¬ separates M q ε T} (depth M q ε) := by
  obtain ⟨N,H⟩ := finite lo hi ep k
  have ok : ¬ separates M q ε N := fun h => (lt_irrefl N) (H N (actualPair h))
  exact ⟨Nat.sInf_mem ⟨N,ok⟩,fun _ h => Nat.sInf_le h⟩

/- The family selects working widths m at each port width k. Use
   all m for 91s or just the prescribed odd width for 91t. -/
def depths (family : ℕ → ℕ → Prop) (q ε : ℝ) (k : ℕ) : Set ℕ :=
  {d | ∃ m, family k m ∧ ∃ M : Machine k m, depth M q ε = d}

def optimum (family : ℕ → ℕ → Prop) (q ε : ℝ) (k : ℕ) :=
  sSup (depths family q ε k)

variable (family : ℕ → ℕ → Prop)

theorem bounded (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (k : ℕ) :
    BddAbove (depths family q ε k) := by
  obtain ⟨N,H⟩ := finite lo hi ep k
  refine ⟨N, ?_⟩
  rintro d ⟨m,_,M,rfl⟩
  exact (least lo hi ep M).2 (show ¬ separates M q ε N from
    fun h => (lt_irrefl N) (H N (actualPair h)))

theorem atOptimum (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (ok : family k m) (M : Machine k m) (X Y : Echo M q)
    (same : ∀ i < optimum family q ε k, X.letter i = Y.letter i) :
    amt (SignalEcho.half (X.state 0) - SignalEcho.half (Y.state 0)) ≤ ε := by
  have le : depth M q ε ≤ optimum family q ε k :=
    le_csSup (bounded family lo hi ep k) ⟨m,ok,M,rfl⟩
  by_contra! test
  exact (least lo hi ep M).1 ⟨X,Y,fun i lt => same i (lt.trans_le le),test⟩

theorem attained (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (e : optimum family q ε k = T+1) :
    ∃ m, family k m ∧ ∃ M : Machine k m, depth M q ε = T+1 ∧ separates M q ε T := by
  have ne : (depths family q ε k).Nonempty := by
    by_contra empty
    rw [optimum, Set.not_nonempty_iff_eq_empty.mp empty, csSup_empty] at e
    change 0 = T+1 at e
    omega
  have mem : optimum family q ε k ∈ depths family q ε k :=
    Nat.sSup_mem ne (bounded family lo hi ep k)
  rw [e] at mem
  obtain ⟨m,ok,M,d⟩ := mem
  refine ⟨m,ok,M,d,?_⟩
  by_contra h
  have prev : depth M q ε ≤ T := (least lo hi ep M).2 h
  omega

theorem realized (lo : 0 < q) (hi : q < 1) (ep : 0 < ε)
    (k T : ℕ) (e : optimum family q ε k = T+1) : witness q ε k T := by
  obtain ⟨_,_,_,_,s⟩ := attained family lo hi ep e
  exact actualPair s

/- The lower estimate can be for one machine depending on k. It need
   not have optimal depth. This is the external input from (5). -/
theorem sandwich (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (small : ε < 1)
    (κ : ℕ → ℝ) (C : ℝ)
    (correction : ∀ᶠ k : ℕ in atTop, |κ k - k * log 2| ≤ C * log k)
    (lower : ∀ᶠ k : ℕ in atTop, ∃ m, family k m ∧ ∃ M : Machine k m,
      (1-ε) * exp (κ k * ∑' j, AgeSeries.term (q^2) j) ≤ (depth M q ε : ℝ) + 1) :
    Tendsto (CollectiveRate.rate (optimum family q ε)) atTop
      (𝓝 (∑' j, AgeSeries.term (q^2) j)) := by
  apply ofEstimate lo hi ep small _ κ C (realized family lo hi ep) correction
  filter_upwards [lower] with k h
  obtain ⟨m,ok,M,b⟩ := h
  have le : depth M q ε ≤ optimum family q ε k :=
    le_csSup (bounded family lo hi ep k) ⟨m,ok,M,rfl⟩
  exact b.trans (add_le_add_left (by exact_mod_cast le : (depth M q ε : ℝ) ≤ optimum family q ε k) _)

end CollectiveOptimum
#print axioms CollectiveOptimum.suffix
#print axioms CollectiveOptimum.actualPair
#print axioms CollectiveOptimum.allowance
#print axioms CollectiveOptimum.finite
#print axioms CollectiveOptimum.least
#print axioms CollectiveOptimum.bounded
#print axioms CollectiveOptimum.atOptimum
#print axioms CollectiveOptimum.attained
#print axioms CollectiveOptimum.realized
#print axioms CollectiveOptimum.sandwich

open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``CollectiveOptimum.sandwich).run env).run {}
  for dependency in [``CollectiveOptimum.attained, ``CollectiveOptimum.least,
      ``CollectiveOptimum.finite, ``CollectiveDepth.fixedPort, ``ReadStates.morning,
      ``CollectiveDepth.ofEstimate, ``ReadStates.uniform, ``TwoBudgets.logarithmic] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"

namespace CollectiveOptimum
open CollectiveHistory
variable {q ε : ℝ}

def oddWidth (k : ℕ) := k^2 + (1 - k^2 % 2)

theorem width (k : ℕ) : k^2 ≤ oddWidth k ∧ oddWidth k ≤ k^2+1 ∧
    oddWidth k % 2 = 1 ∧ ∀ n, k^2 ≤ n → n % 2 = 1 → oddWidth k ≤ n := by
  unfold oddWidth
  refine ⟨?_,?_,?_,fun n le odd => ?_⟩ <;> omega

/- A single supplier of physical trials works for both optimization
   problems. The observer bound is on the two actual echoes, with no
   assumed accuracy at the unknown optimum. -/
def supplies (q : ℝ) (k : ℕ) :=
  ∃ M : Machine k (oddWidth k), ∀ d : ℕ,
    ∃ (X Y : Echo M q) (zero one : Record (oddWidth k) k d q),
      (∀ i < d, X.letter i = Y.letter i) ∧
      (1 - miss one) - miss zero ≤ amt (SignalEcho.half (X.state 0) - SignalEcho.half (Y.state 0))

theorem fromTrials (family : ℕ → ℕ → Prop) (ok : ∀ k, family k (oddWidth k))
    (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (small : ε < 1)
    (trials : ∀ᶠ k in atTop, supplies q k) :
    Tendsto (CollectiveRate.rate (optimum family q ε)) atTop
      (𝓝 (∑' j, AgeSeries.term (q^2) j)) := by
  apply CollectiveHistory.exactRate (N := oddWidth) lo hi ep small
    (Eventually.of_forall fun k => ⟨(width k).1,(width k).2.1⟩) _ (realized family lo hi ep)
  filter_upwards [trials] with k h
  obtain ⟨M,runs⟩ := h
  obtain ⟨X,Y,z,o,same,read⟩ := runs (optimum family q ε k)
  exact ⟨z,o,read.trans (atOptimum family lo hi ep (ok k) M X Y same)⟩

theorem both (lo : 0 < q) (hi : q < 1) (ep : 0 < ε) (small : ε < 1)
    (trials : ∀ᶠ k in atTop, supplies q k) :
    Tendsto (CollectiveRate.rate (optimum (fun _ _ => True) q ε)) atTop
      (𝓝 (∑' j, AgeSeries.term (q^2) j)) ∧
    Tendsto (CollectiveRate.rate (optimum (fun k m => m = oddWidth k) q ε)) atTop
      (𝓝 (∑' j, AgeSeries.term (q^2) j)) :=
  ⟨fromTrials _ (fun _ => trivial) lo hi ep small trials,
   fromTrials _ (fun _ => rfl) lo hi ep small trials⟩
end CollectiveOptimum
#print axioms CollectiveOptimum.width
#print axioms CollectiveOptimum.fromTrials
#print axioms CollectiveOptimum.both

open Lean in
run_cmd do
  let env ← getEnv
  let (_, proof) := ((CollectAxioms.collect ``CollectiveOptimum.both).run env).run {}
  for dependency in [``CollectiveOptimum.attained, ``CollectiveOptimum.atOptimum,
      ``CollectiveHistory.exactRate, ``CollectiveGain.square, ``CollectiveDepth.fixedPort,
      ``ReadStates.uniform, ``TwoBudgets.logarithmic] do
    unless proof.visited.contains dependency do
      throwError "missing application of {dependency}"
