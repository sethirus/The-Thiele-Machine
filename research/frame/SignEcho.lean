import SignPort

/- Keep the box fixed while backing up in time. States use normalized
   trace one here, so their scaled eigenvalues sum to the dimension. -/
noncomputable section
open Matrix Real Finset WireGauge SignalSize SignRecovery SignPort SignDiagonal
  SignCancel WireNoise PortHistory
open scoped MatrixOrder ComplexOrder
namespace SignEcho
variable {n k : ℕ} {q : ℝ}

theorem bound {X : Table n} (x : state X) :
    deficit X ≤ log (Fintype.card (AllWires.box n).pos) := by
  let v := x.1.isHermitian.eigenvalues
  let D : ℝ := Fintype.card (AllWires.box n).pos
  have p : 0 < D := by unfold D;positivity
  have e := axesOf x.1.isHermitian
  have m := x.2
  rw [average _ e,div_eq_iff p.ne',one_mul] at m
  have a (i) : v i * log (v i) ≤ v i * log D := by
    rcases (x.1.eigenvalues_nonneg i).eq_or_lt with z|l
    · simp [v,← z]
    have b : v i ≤ D := (single_le_sum (f := v)
      (fun j _ => x.1.eigenvalues_nonneg j) (mem_univ i)).trans_eq m
    exact mul_le_mul_of_nonneg_left (log_le_log l b) l.le
  rw [deficit,table x.1.isHermitian e,div_le_iff₀ p,mul_comm]
  have g := sum_le_sum (s := univ) (fun i _ => a i)
  rw [← sum_mul,show ∑ i, v i = D from m] at g
  exact g

structure Past (q : ℝ) (k : ℕ) (X : ℕ → Table n) : Prop where
  prepared : ∀ i, state (X i)
  old : ∀ i, ∃ w P, w ≤ k ∧ port w P ∧ X i = noise n q (P (X (i+1)))

theorem cap (lo : 0 < q) (hi : q < 1) {X : ℕ → Table n} (x : Past q k X) :
    deficit (X 0) ≤ budget (q^2) (k*log 2) := by
  refine forever (sq_nonneg q) (by nlinarith) (fun i => deficit (X i)) ?_
    (fun i => bound (x.prepared i))
  intro i
  obtain ⟨w,P,h,d,e⟩ := x.old i
  have a := (send lo hi d (x.prepared (i+1)) le_rfl).2.2.2
  dsimp only
  rw [e]
  exact a.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (log_pos (by norm_num : (1:ℝ) < 2)).le)) (sq_nonneg q))

theorem initial (lo : 0 < q) (hi : q < 1) {X Y : ℕ → Table n}
    (x : Past q k X) (y : Past q k Y) {d : ℝ} (pd : 0 < d)
    (val : amt (X 0 - Y 0) = 2*d) :
    ∃ s, records (X 0 - Y 0) d s ∧ d*s ≤ budget (q^2) (k*log 2) + 1 := by
  obtain ⟨s,f,h,_⟩ := recover (x.prepared 0) (y.prepared 0)
    (show X 0 - Y 0 = (1:ℝ) • (X 0 - Y 0) by simp) one_pos pd val
    (cap lo hi x) (cap lo hi y)
  exact ⟨s,f,by simpa using h⟩

end SignEcho
#print axioms SignEcho.bound
#print axioms SignEcho.cap
#print axioms SignEcho.initial
