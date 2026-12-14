import Guarantee

/- Finite and asymptotic guarantees for the same run and readout
   as the proposed upper estimate. -/
noncomputable section
open scoped Matrix MatrixMap
open Majority Vote Bank Store Move Round Guarantee SealedMemory
namespace Attain
variable {l m u h n : ℕ}

/-- Arrange the classical labels so the initial reserve really is all zeros. -/
theorem zeros (odd : Odd l) (u h : ℕ) :
    ∃ L : Layout l (u*(l-1)+h) u h, start odd L = fun _ => false := by
  let L := layout odd u h
  let z : Wire (u*(l-1)+h) := fun _ => false
  let t := start odd L
  let L' := (Equiv.swap t z).trans L
  refine ⟨L', ?_⟩
  change Equiv.swap t z t = z
  exact Equiv.swap_apply_left t z

def can (p : Prob) (n t : ℕ) (f : ℝ) : Prop :=
  ∃ (enc : CPTPMap Bit (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
      (Λ : CPTPMap (Wire n) Bit),
    (∀ j, (Φ j).IsUnitary) ∧ (∀ j, (Φ j).map 1 = 1) ∧
      f ≤ PairTest.readout p Φ (((CPTPMap.id (dIn := Bit)).prod enc) input) Λ t

set_option maxRecDepth 4096 in
theorem sealed (odd : Odd l) (L : Layout l m u h) (p : Prob)
    (init : start odd L = fun _ => false) :
    can p (l+m) (u+1) (1 - ((u:ℝ)+1)*Majority.failure p l) := by
  let d : Wire m := fun _ => false
  refine ⟨put odd d ∅, controls odd L, final odd m, fun j => unitary odd (shift L j),
    fun j => unital odd (shift L j), ?_⟩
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
  obtain ⟨L, init⟩ := zeros odd u h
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
  obtain ⟨enc,Φ,Λ,un,fix,success⟩ := finite odd p tp use
  exact ⟨n/l,horizon,enc,Φ,Λ,un,fix,le_trans (by linarith) success⟩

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

set_option maxRecDepth 4096 in
open SealedMemory QuantumMemory Real in
/-- Read back the conclusion using only the original sealed protocol. -/
theorem readback (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (hq : (p:ℝ) < 1/2)
    (target : δ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ t : ℕ, c * n / log n ≤ t ∧
      ∃ (enc : CPTPMap (Fin 1 → Bool) (Fin n → Bool))
        (Φ : ℕ → CPTPMap (Fin n → Bool) (Fin n → Bool))
        (Λ : CPTPMap (Fin n → Bool) (Fin 1 → Bool)),
        (∀ j, (Φ j).IsUnitary) ∧ (∀ j, (Φ j).map 1 = 1) ∧
        1/2 + δ ≤ ((targetRead (pairs (Fin 1 → Bool))).measure
          (((CPTPMap.id (dIn := Fin 1 → Bool)).prod Λ)
            (run p Φ (((CPTPMap.id (dIn := Fin 1 → Bool)).prod enc)
              (MState.pure (pairs (Fin 1 → Bool)))) t)) true : ℝ) :=
  asymptotic p hp hq target

/-- info: 'Attain.readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms readback
#print axioms zeros
#print axioms sealed
#print axioms finite
#print axioms lower
#print axioms asymptotic
end Attain
