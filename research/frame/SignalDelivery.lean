import SignalRun

/- Separate the bill for a delivery from the loss at the wire layer.
   A delivery may act differently at every tick. -/
noncomputable section
open Matrix Real SignalSize ShiftedGain SignalTest SignalSigns
open scoped MatrixOrder ComplexOrder
namespace SignalDelivery
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

structure Delivery (D : Mat → Mat) (c : ℝ) : Prop where
  sub : ∀ A B, D (A-B) = D A - D B
  pos : ∀ {A}, Matrix.PosSemidef A → (D A).PosSemidef
  trace : ∀ A, avg (D A) = avg A
  size : ∀ A, sqr (D A) ≤ sqr A * exp c

theorem difference {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef)
    (tr : avg (A-B) = 0) : amt (A-B) ≤ 2 * avg A := by
  obtain ⟨H,h,r,e⟩ := SignalTest.choose (a.isHermitian.sub b.isHermitian) tr
  have m := SignedWash.nonnegative (SignalTest.positive r) a
  have l := SignedWash.nonnegative (SignalTest.positive h) b
  rw [leftSub] at m
  rw [rightSub] at e
  have p := div_le_div_of_nonneg_right
    (show pair H A - pair H B ≤ pair 1 A by linarith only [m,l])
    (by positivity : (0 : ℝ) ≤ Fintype.card n)
  unfold avg
  linarith only [p,e]

theorem contract {D : Mat → Mat} {c : ℝ} (d : Delivery D c)
    {X : Mat} (h : X.IsHermitian) (tr : avg X = 0) :
    (D X).IsHermitian ∧ avg (D X) = 0 ∧ amt (D X) ≤ amt X := by
  obtain ⟨A,B,a,b,e,u,_,_,_⟩ := signs h tr
  have t := (d.trace X).trans tr
  have eq : D X = D A - D B := by rw [e,d.sub]
  rw [eq] at t ⊢
  refine ⟨(d.pos a).isHermitian.sub (d.pos b).isHermitian,t,?_⟩
  apply (difference (d.pos a) (d.pos b) t).trans
  rw [d.trace,u]
  exact le_of_eq (by ring)

theorem start {A B : Mat} (a : A.PosSemidef) (b : B.PosSemidef)
    (m : avg A = 1/2) (l : avg B = 1/2) :
    (A-B).IsHermitian ∧ avg (A-B) = 0 ∧ amt (A-B) ≤ 1 := by
  have t : avg (A-B) = 0 := by rw [avg,rightSub,sub_div,← avg,← avg,m,l,sub_self]
  refine ⟨a.isHermitian.sub b.isHermitian,t,(difference a b t).trans ?_⟩
  rw [m]
  norm_num

end SignalDelivery
#print axioms SignalDelivery.difference
#print axioms SignalDelivery.contract
#print axioms SignalDelivery.start
