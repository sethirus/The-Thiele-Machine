import SignalPort

/- A run is fixed by its initial signal, the sequence of deliveries
   and the common retention. No later trace or norm estimates are input. -/
noncomputable section
open Matrix Real WireNoise SignalDelivery SignalSize SignalRun SignalSigns ReservoirLimit
open scoped MatrixOrder ComplexOrder
namespace SignalChain

def trajectory (k : ℕ) (q : ℝ) (D : ℕ → Table k → Table k) (Z : Table k) : ℕ → Table k
  | 0 => Z
  | i+1 => noise k q (D i (trajectory k q D Z i))

theorem make (k : ℕ) {T : ℕ} {q : ℝ} (lo : 0 < q) (hi : q < 1)
    (D : ℕ → Table k → Table k) (s : ℕ → ℝ)
    (d : ∀ i < T, Delivery (D i) (s i - s (i+1)))
    {Z : Table k} (z : Z.IsHermitian) (tr : avg Z = 0) (m : amt Z ≤ 1) :
    (trajectory k q D Z T).IsHermitian ∧
    Run k T q (trajectory k q D Z) (fun i => D i (trajectory k q D Z i)) s := by
  let X := trajectory k q D Z
  have state (i : ℕ) (l : i ≤ T) : (X i).IsHermitian ∧ avg (X i) = 0 := by
    induction i with
    | zero => exact ⟨z,tr⟩
    | succ i ih =>
      have a : i < T := l
      have prev := ih a.le
      have h := SignalDelivery.contract (d i a) prev.1 prev.2
      obtain ⟨A,B,p,r,e,_⟩ := signs h.1 h.2.1
      change (noise k q (D i (X i))).IsHermitian ∧ avg (noise k q (D i (X i))) = 0
      refine ⟨?_, (same (actual k) q _).trans h.2.1⟩
      have law := (WashProduct.laws (actual k)).2 q
      have sub : noise k q (D i (X i)) = noise k q A - noise k q B := by
        rw [e, sub_eq_add_neg, law.sum]
        simpa [sub_eq_add_neg] using congrArg (fun M => noise k q A + M) (law.scale (-1) B)
      rw [sub]
      exact (WashLimits.positive (actual k) p lo.le hi.le).isHermitian.sub
        (WashLimits.positive (actual k) r lo.le hi.le).isHermitian
  have f (i : ℕ) (l : i < T) :=
    SignalDelivery.contract (d i l) (state i l.le).1 (state i l.le).2
  refine ⟨(state T le_rfl).1, ?_⟩
  exact ⟨m, fun i l => (f i l).1, fun i l => (f i l).2.1, fun i l => (f i l).2.2,
    fun i l => (d i l).size _, fun _ _ => rfl⟩

theorem ceiling (k : ℕ) {T : ℕ} (t : 0 < T) {q p ε : ℝ}
    (lo : 0 < q) (hi : q < 1) (pos : 0 < p) (cap : p < 1-q^2) (ep : 0 < ε)
    (D : ℕ → Table k → Table k) (s : ℕ → ℝ)
    (d : ∀ i < T, Delivery (D i) (s i - s (i+1)))
    {A B : Table k} (a : A.PosSemidef) (b : B.PosSemidef)
    (m : avg A = 1/2) (l : avg B = 1/2)
    (finish : ε < amt (trajectory k q D (A-B) T)) :
    let r := other q p
    let b := (1-r)/r
    T * log (SignalStep.charge ε p b * T) ≤ rate q p *
      ((s 0 - s T) + log (sqr (A-B)) - log (sqr (trajectory k q D (A-B) T))) := by
  obtain ⟨h,tr,w⟩ := SignalDelivery.start a b m l
  have f := SignalRun.bound k t lo hi pos cap ep _ _ s (make k lo hi D s d h tr w).2 finish
  rw [show trajectory k q D (A-B) 0 = A-B from rfl] at f
  exact f

end SignalChain
#print axioms SignalChain.make
#print axioms SignalChain.ceiling
