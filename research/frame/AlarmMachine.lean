import Alarm
import Machine

/-!
The alarm as a machine.

An instruction is one check of odd width n on n fresh zeros. It costs n,
the supply it uses in bits. A state is the chance of a false alarm run up
so far, and that is the reading. The start is no risk.

Every check raises the reading and every check is paid for, so no move of
this machine is free. The machine's own laws give the count of checks as a
floor on the total price, and room that grows with the turns. The clock's
logarithm is not one of those laws. It comes from `Words.event`, the
inequality about one noisy check, through `Alarm.clock`.
-/

noncomputable section
open Real Finset Majority Watch
namespace AlarmMachine

/-- A check of odd width. -/
abbrev Check := {n : ℕ // Odd n}

def card (c : Check) : Alarm.Card := Alarm.block c.2

abbrev alarm (p : Prob) : System ℝ where
  State := ℝ
  Instr := Check
  step := fun q c => q + Alarm.falseAlarm p (card c)
  cost := fun c => c.1
  read := id

theorem falseAlarm_nonneg (p : Prob) (a : Alarm.Card) : 0 ≤ Alarm.falseAlarm p a := by
  unfold Alarm.falseAlarm Watch.chance
  exact Finset.sum_nonneg fun s _ => mul_nonneg Prob.zero_le_coe Prob.zero_le_coe

theorem failure_pos {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) {l : ℕ} (pos : 0 < l) :
    0 < Majority.failure p l := by
  unfold Majority.failure
  have mem : (univ : Word l) ∈ ((univ : Word l).powerset.filter fun s => l < 2 * s.card) := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.card_univ, Fintype.card_fin]
    omega
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ => ?_) mem)
  · unfold weight
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos hp l
  · unfold weight
    exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (by linarith) _)

/-- The price of an instruction is the model's own bill, in bits. -/
theorem bill (p : Prob) (c : Check) :
    Alarm.price (card c) = ((alarm p).cost c : ℝ) * log 2 :=
  Alarm.bill c.2

/-- A check raises the reading by the chance that the majority fails. -/
theorem risk (p : Prob) (q : ℝ) (c : Check) :
    (alarm p).read ((alarm p).step q c) = (alarm p).read q + Majority.failure p c.1 := by
  show q + Alarm.falseAlarm p (Alarm.block c.2) = q + Majority.failure p c.1
  rw [Alarm.risk]

theorem member {p : Prob} (hp : 0 < (p:ℝ)) : (alarm p).Member (fun q => q = 0) := by
  refine ⟨fun _ c _ => c.2.pos, fun q c => ?_, (0:ℝ), [⟨1, odd_one⟩], rfl, ?_⟩
  · show q ≤ q + Alarm.falseAlarm p (card c)
    linarith [falseAlarm_nonneg p (card c)]
  · show ¬ ((0:ℝ) + Alarm.falseAlarm p (Alarm.block odd_one) ≤ 0)
    rw [Alarm.risk]
    linarith [failure_pos hp Prob.coe_le_one (l := 1) one_pos]

/-- Every check raises the reading, so none is free. -/
theorem every_check_raises {p : Prob} (hp : 0 < (p:ℝ)) (q : ℝ) (c : Check) :
    (alarm p).Exits q c := by
  show ¬ (q + Alarm.falseAlarm p (Alarm.block c.2) ≤ q)
  rw [Alarm.risk]
  linarith [failure_pos hp Prob.coe_le_one c.2.pos]

theorem step_injective (p : Prob) (c : Check) : (alarm p).StepInjective c := by
  intro a b e
  have h : a + Alarm.falseAlarm p (card c) = b + Alarm.falseAlarm p (card c) := e
  linarith

theorem read_run (p : Prob) (tr : List Check) (q : ℝ) :
    (alarm p).read ((alarm p).run tr q) =
      q + (tr.map fun c => Alarm.falseAlarm p (card c)).sum := by
  induction tr generalizing q with
  | nil => simp [System.run]
  | cons c tr ih =>
    show (alarm p).read ((alarm p).run tr (q + Alarm.falseAlarm p (card c))) = _
    rw [ih, List.map_cons, List.sum_cons]
    ring

theorem used_eq (p : Prob) (tr : List Check) :
    (tr.map fun c => Alarm.price (card c)).sum = log 2 * ((alarm p).total tr : ℝ) := by
  induction tr with
  | nil => simp [System.total]
  | cons c tr ih =>
    rw [List.map_cons, List.sum_cons, ih]
    show Alarm.price (Alarm.block c.2) + _ = log 2 * ((c.1 + (alarm p).total tr : ℕ) : ℝ)
    rw [Alarm.bill, Nat.cast_add]
    ring

theorem sum_getD {α : Type} (f : α → ℝ) (d : α) (l : List α) :
    ∑ j ∈ range l.length, f (l.getD j d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

/-- The machine's own floor: the checks are counted by the total price. -/
theorem checks_paid (p : Prob) (tr : List Check) : tr.length ≤ (alarm p).total tr := by
  induction tr with
  | nil => exact le_rfl
  | cons c tr ih =>
    show tr.length + 1 ≤ c.1 + (alarm p).total tr
    have := c.2.pos
    omega

/-- The clock, as a bound on the total price of a run whose risk is at most a half. -/
theorem clock {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (tr : List Check)
    (pos : 0 < tr.length) (ok : (alarm p).read ((alarm p).run tr 0) ≤ 1/2) :
    (tr.length : ℝ) * log (tr.length / 2) ≤
      (2 * Uniform.K p) * (log 2 * ((alarm p).total tr : ℝ)) := by
  let a : ℕ → Alarm.Card := fun j => card (tr.getD j ⟨1, odd_one⟩)
  have e : Alarm.errors p a tr.length = (alarm p).read ((alarm p).run tr 0) := by
    rw [read_run, zero_add]
    exact sum_getD (fun c => Alarm.falseAlarm p (card c)) _ tr
  have u : Alarm.used a tr.length = log 2 * ((alarm p).total tr : ℝ) := by
    rw [← used_eq]
    exact sum_getD (fun c => Alarm.price (card c)) _ tr
  have z := Alarm.clock hp half a pos (by rw [e]; exact ok)
  rw [u] at z
  exact z

/-- The alarm is a member, so the laws of every machine hold of it, and with
    the inequality about one noisy check its clock bounds the total price. -/
theorem law {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) :
    (alarm p).Member (fun q => q = 0) ∧
    (∀ (q : ℝ) (tr back : List Check),
      ¬ (alarm p).read ((alarm p).run tr q) ≤ (alarm p).read q →
      (alarm p).run back ((alarm p).run tr q) ≠ q) ∧
    (∃ x tr, x = 0 ∧ ∀ (room : Finset ℝ) (T : ℕ),
      (∀ n ≤ T, (alarm p).turns tr n x ∈ room) → T + 1 ≤ room.card) ∧
    (∀ tr : List Check, tr.length ≤ (alarm p).total tr) ∧
    (∀ tr : List Check, 0 < tr.length → (alarm p).read ((alarm p).run tr 0) ≤ 1/2 →
      (tr.length : ℝ) * log (tr.length / 2) ≤
        (2 * Uniform.K p) * (log 2 * ((alarm p).total tr : ℝ))) := by
  have m := member hp
  have r := (alarm p).root m
  exact ⟨m, r.1, r.2.2 (step_injective p), checks_paid p,
    fun tr pos ok => clock hp half tr pos ok⟩

#print axioms member
#print axioms every_check_raises
#print axioms bill
#print axioms risk
#print axioms checks_paid
#print axioms clock
#print axioms law
end AlarmMachine
