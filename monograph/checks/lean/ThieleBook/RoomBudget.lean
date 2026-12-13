import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The charge of a move is its demand less any supply delivered on it.
A finite walk includes the reserve at the place where it stops. -/
noncomputable section
namespace RoomBudget
variable {X : Type*} {edge : X → ℝ → X → Prop} {hold : X → ℝ}

/-- A demand, including the option to stop immediately. -/
inductive Demand (edge : X → ℝ → X → Prop) (hold : X → ℝ) : X → ℝ → Prop where
  | stop (s : X) : Demand edge hold s (hold s)
  | step {s t : X} {c d : ℝ} : edge s c t → Demand edge hold t d → Demand edge hold s (c+d)

def Covers (edge : X → ℝ → X → Prop) (hold room : X → ℝ) : Prop :=
  (∀ s, hold s ≤ room s) ∧ (∀ s c t, edge s c t → c + room t ≤ room s)

theorem sound {room : X → ℝ} (ok : Covers edge hold room) {s : X} {d : ℝ}
    (h : Demand edge hold s d) : d ≤ room s := by
  induction h with
  | stop s => exact ok.1 s
  | step h _ ih => exact (add_le_add_right ih _).trans (ok.2 _ _ _ h)

/-- The least reserve that handles every continuation. No finiteness or
    attainment assumption on the set of moves, states, or demands. -/
theorem least_cover (finite : ∀ s, BddAbove {d | Demand edge hold s d}) :
    ∃ room, Covers edge hold room ∧
      (∀ other, Covers edge hold other → ∀ s, room s ≤ other s) ∧
      ∀ s, room s = sSup {d | Demand edge hold s d} := by
  let D := fun s => {d | Demand edge hold s d}
  have nonempty (s : X) : (D s).Nonempty := ⟨_, Demand.stop s⟩
  refine ⟨fun s => sSup (D s), ⟨fun s => le_csSup (finite s) (.stop s), ?_⟩,
    ?_, fun s => rfl⟩
  · intro s c t move
    rw [add_comm, ← le_sub_iff_add_le]
    apply csSup_le (nonempty t)
    intro d hd
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact le_csSup (finite s) (Demand.step move hd)
  · intro other ok s
    exact csSup_le (nonempty s) (fun _ hd => sound ok hd)

theorem bounded_iff :
    (∀ s, BddAbove {d | Demand edge hold s d}) ↔ ∃ room, Covers edge hold room := by
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := least_cover h
    exact ⟨r,hr⟩
  · rintro ⟨r, hr⟩ s
    exact ⟨r s, fun _ hd => sound hr hd⟩

/-- A path with a fixed lower charge and a final reserve. -/
theorem path (T : ℕ) (room : ℕ → ℝ) (c w : ℝ)
    (step : ∀ j < T, c + room (j+1) ≤ room j) (last : w ≤ room T) :
    T * c + w ≤ room 0 := by
  let move := fun (i : ℕ) (q : ℝ) (j : ℕ) => i < T ∧ q = c ∧ j = i + 1
  have ok : Covers move room room := by
    refine ⟨fun _ => le_rfl, ?_⟩
    rintro i _ _ ⟨h, rfl, rfl⟩
    exact step i h
  have suffix : ∀ m i, i + m = T → Demand move room i ((m:ℕ) * c + room T) := by
    intro m
    induction m with
    | zero => intro i e; simp at e; subst i; simpa using (Demand.stop (edge := move) (hold := room) T)
    | succ m ih =>
      intro i e
      have d := Demand.step (show move i c (i+1) from ⟨by omega,rfl,rfl⟩)
        (ih (i+1) (by omega))
      convert d using 1
      push_cast
      ring
  exact (add_le_add_right last _).trans (sound ok (suffix T 0 (by omega)))

/-- S is entropy before noise. N is entropy immediately after noise, prior
    to the control. Supply between layers can lower entropy by at most
    the stated amount. No division by a, and no control after the last tick. -/
theorem noisy (S N C D supply : ℕ → ℝ) (T : ℕ) (pos : 0 < T) (M L a : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (gain : ∀ j < T, N j - S j = C j - D j)
    (dial : ∀ j < T, D j ≤ a * C j)
    (read : ∀ j < T, L ≤ D j)
    (control : ∀ j, j+1 < T → N j ≤ S (j+1) + (supply (j+1) - supply j))
    (cap : N (T-1) + D (T-1) ≤ M) :
    (1-a) * T * L + a * L ≤ a * (M - S 0 + (supply (T-1) - supply 0)) := by
  let R := fun j => a * (M - S j - (supply j - supply 0))
  have tick (j : ℕ) (hj : j < T) : (1-a)*L ≤ a * (N j - S j) := by
    rw [gain j hj]
    linarith [dial j hj, mul_le_mul_of_nonneg_left (read j hj) (sub_nonneg.mpr ha1)]
  have last : T-1 < T := by omega
  have paid : (1-a)*L + a*L - a*(supply (T-1) - supply 0) ≤ R (T-1) := by
    dsimp [R]
    linarith [tick _ last, mul_le_mul_of_nonneg_left (show N (T-1) + L ≤ M by
      linarith [read _ last]) ha]
  have earlier (j : ℕ) (hj : j < T-1) : (1-a)*L + R (j+1) ≤ R j := by
    dsimp [R]
    linarith [tick j (by omega), mul_le_mul_of_nonneg_left (control j (by omega)) ha]
  have h := path (T-1) R _ _ earlier paid
  dsimp [R] at h
  rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one] at h
  linarith

/-- In the drawer count, time is the number of applications still to make.
    The one setting for the shut start cannot be spent. -/
theorem drawers (T k : ℕ) :
    let line := fun (t : ℕ) (c : ℝ) (u : ℕ) => t = u+1 ∧ c = k
    let hold := fun _ : ℕ => (1 : ℝ)
    let room := fun t : ℕ => 1 + (t:ℝ) * k
    Covers line hold room ∧ Demand line hold T (room T) := by
  intro line hold room
  constructor
  · constructor
    · intro s
      simp only [hold, room]; exact le_add_of_nonneg_right (by positivity)
    · rintro _ _ u ⟨rfl, rfl⟩
      simp only [room, Nat.cast_add, Nat.cast_one]
      linarith
  · induction T with
    | zero => simpa [room, hold] using (Demand.stop (edge := line) (hold := hold) 0)
    | succ t ih =>
      have next := Demand.step (s := t+1) (c := k) (t := t) (show line _ _ _ from ⟨rfl,rfl⟩) ih
      convert next using 1
      simp only [room, Nat.cast_add, Nat.cast_one]; ring

end RoomBudget
/-- info: 'RoomBudget.least_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RoomBudget.least_cover
/-- info: 'RoomBudget.bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RoomBudget.bounded_iff
/-- info: 'RoomBudget.drawers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RoomBudget.drawers
/-- info: 'RoomBudget.noisy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RoomBudget.noisy
