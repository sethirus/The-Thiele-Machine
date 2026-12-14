import ReadBlock

/- A cap for the far past remains a cap at the beginning of each block.
   The cap applies per step. Unused earlier allowance cannot be borrowed. -/
noncomputable section
open Matrix Real Finset WireNoise SignalChain SignalSize SignalDelivery SignalEcho
  PortHistory ReservoirLimit ReadAllowance ReadPair ReadBlock
open scoped MatrixOrder ComplexOrder
namespace ReadStretch
variable {n : ℕ}

def ready (X : Table n) (w : ℝ) :=
  X.IsHermitian ∧ avg X = 0 ∧ amt X ≤ 1 ∧ sqr X ≤ exp w

theorem initial {q b : ℝ} (lo : 0 < q) (hi : q < 1) (cost : 0 ≤ b)
    {X Y : ℕ → Table n} (x : History n q b X) (y : History n q b Y) :
    ready (SignalEcho.half (X 0) - SignalEcho.half (Y 0)) (budget (theta q) b) := by
  obtain ⟨a,m⟩ := SignalEcho.start (x.state 0)
  obtain ⟨d,l⟩ := SignalEcho.start (y.state 0)
  obtain ⟨u,v,t⟩ := SignalDelivery.start a d m l
  refine ⟨u,v,t,?_⟩
  have g := SignalWindow.cap lo hi cost x y
  exact le_trans (le_exp_log _) (exp_le_exp.mpr g)

theorem nextState {q b : ℝ} (lo : 0 < q) (hi : q < 1)
    {X : Table n} (x : ready X (budget (theta q) b)) {P : Table n → Table n}
    (d : Delivery P b) : ready (noise n q (P X)) (budget (theta q) b) ∧
      amt (noise n q (P X)) ≤ amt X := by
  obtain ⟨h,tr,m,size⟩ := x
  obtain ⟨y,t,u⟩ := SignalDelivery.contract d h tr
  have less := (SignalRun.contract n y t lo.le hi.le).trans u
  have herm := (SignalChain.make n (T := 1) lo hi (fun _ => P) (fun i => -(i:ℝ)*b)
    (by intro i l; simpa [show i = 0 by omega] using d) h tr m).1
  refine ⟨⟨herm,(SignalSigns.same (actual n) q _).trans t,less.trans m,?_⟩,less⟩
  by_cases alive : 0 < sqr (noise n q (P X))
  · have s := SignalSize.first n y (u.trans m) lo hi alive
    have nz : P X ≠ 0 := by
      intro z
      rw [z,((WashProduct.laws (actual n)).2 q).zero] at alive
      simp [sqr,ShiftedGain.pair] at alive
    have v : 0 < sqr (P X) := div_pos (ShiftedGain.self_pos nz) (by positivity)
    have a := (d.size X).trans (mul_le_mul_of_nonneg_right size (exp_pos b).le)
    rw [← exp_add] at a
    have ht : theta q < 1 := by unfold theta; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have id : theta q * (budget (theta q) b + b) = budget (theta q) b := by
      unfold budget
      field_simp [ne_of_gt (sub_pos.mpr ht)]
      ring
    exact (log_le_iff_le_exp alive).mp (s.trans ((mul_le_mul_of_nonneg_left
      ((log_le_iff_le_exp v).mpr a) (by unfold theta; positivity)).trans_eq id))
  · exact (le_of_not_gt alive).trans (exp_pos _).le

theorem split (q : ℝ) (P : ℕ → Table n → Table n) (X : Table n) (j l : ℕ) :
    trajectory n q (fun i => P (j+i)) (trajectory n q P X j) l =
      trajectory n q P X (j+l) := by
  induction l with
  | zero => rfl
  | succ i ih =>
    change noise n q (P (j+i) (trajectory n q (fun i => P (j+i)) (trajectory n q P X j) i)) =
      noise n q (P (j+i) (trajectory n q P X (j+i)))
    rw [ih]
theorem every {q b : ℝ} (lo : 0 < q) (hi : q < 1)
    {P : ℕ → Table n → Table n} {T : ℕ} (d : ∀ i < T, Delivery (P i) b)
    {X : Table n} (x : ready X (budget (theta q) b)) (i : ℕ) (l : i ≤ T) :
    ready (trajectory n q P X i) (budget (theta q) b) := by
  induction i with
  | zero => exact x
  | succ i ih => exact (nextState lo hi (ih (by omega)) (d i l)).1

theorem earlier {q b : ℝ} (lo : 0 < q) (hi : q < 1)
    {P : ℕ → Table n → Table n} {T : ℕ} (d : ∀ i < T, Delivery (P i) b)
    {X : Table n} (x : ready X (budget (theta q) b)) {i j : ℕ} (h : i ≤ j) (l : j ≤ T) :
    amt (trajectory n q P X j) ≤ amt (trajectory n q P X i) := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (nextState lo hi (every lo hi d x j (by omega)) (d j l)).2.trans (ih (by omega))


end ReadStretch
#print axioms ReadStretch.initial
#print axioms ReadStretch.nextState
#print axioms ReadStretch.split
#print axioms ReadStretch.every
#print axioms ReadStretch.earlier
