import SealedMachine
import Refill

/- The box with fresh deliveries as a member of the machine. A delivery may
   be any channel on the box, so the joint entropy can fall and is no longer
   a reading. The reading is how much of the pair between safe and box is
   gone, which no channel on the box can restore. The noise of a tick and a
   delivery cost one each; a unital control that another undoes is free.
   The balance and the paid rate are then statements about a run. -/
noncomputable section
open scoped Matrix ComplexOrder
open Real QuantumMemory SealedMemory PairTest Joined Spill
namespace RefillMachine
open SealedMachine (two_controls no_control run_shift run_glue glue id_unital failure_one found Starts)
set_option maxRecDepth 4096

variable {n : ℕ}

/-- The moves on the box. -/
inductive Move (n : ℕ) : Type
  | wear
  | deliver (c : CPTPMap (Wire n) (Wire n))
  | turn (c back : CPTPMap (Wire n) (Wire n)) (unital : c.map 1 = 1)
      (unitalBack : back.map 1 = 1) (undo : back ∘ₘ c = CPTPMap.id)

def price : Move n → ℕ
  | .wear => 1
  | .deliver _ => 1
  | .turn _ _ _ _ _ => 0

/-- What a move does to the box. -/
def does (p : Prob) : Move n → CPTPMap (Wire n) (Wire n)
  | .wear => boxNoise p (List.finRange n)
  | .deliver c => c
  | .turn c _ _ _ _ => c

def act (p : Prob) (m : Move n) (x : MState (Safe × Wire n)) : MState (Safe × Wire n) :=
  ((CPTPMap.id (dIn := Safe)).prod (does p m)) x

/-- What is left of the pair between safe and box. -/
def left (x : MState (Safe × Wire n)) : ℝ := (pt x)⁻.trace

/-- How much of the pair is gone. -/
def gone (x : MState (Safe × Wire n)) : ℝ := 1/2 - left x

abbrev refilled (n : ℕ) (p : Prob) : System ℝ where
  State := MState (Safe × Wire n)
  Instr := Move n
  step := fun x m => act p m x
  cost := price
  read := gone

/-- No channel on the box restores the pair. -/
theorem grows (p : Prob) : (refilled n p).Grows := by
  intro x m
  have h : left (act p m x) ≤ left x := local_loss (R := Safe) (does p m) x
  show 1/2 - left x ≤ 1/2 - left (act p m x)
  linarith

theorem turn_keeps {c back : CPTPMap (Wire n) (Wire n)} (undo : back ∘ₘ c = CPTPMap.id)
    (x : MState (Safe × Wire n)) :
    left (((CPTPMap.id (dIn := Safe)).prod c) x) = left x := by
  apply le_antisymm (local_loss (R := Safe) c x)
  have h : left (((CPTPMap.id (dIn := Safe)).prod back) (((CPTPMap.id (dIn := Safe)).prod c) x)) ≤
      left (((CPTPMap.id (dIn := Safe)).prod c) x) := local_loss (R := Safe) back _
  rw [two_controls, undo, no_control] at h
  exact h

/-- Only the noise and a delivery can raise the reading, and each costs one. -/
theorem toll (p : Prob) : (refilled n p).Toll := by
  intro x m up
  cases m with
  | wear => exact le_rfl
  | deliver c => exact le_rfl
  | turn c back u ub undo =>
    exfalso
    apply up
    show 1/2 - left (((CPTPMap.id (dIn := Safe)).prod c) x) ≤ 1/2 - left x
    rw [turn_keeps undo]

/-- A delivery may be the channel the noise is. So no reading of the state
    can be raised by the noise and by no delivery: the reading here rises
    only at priced moves, the noise or a delivery, and not at the noise alone. -/
theorem delivery_can_wear (p : Prob) (x : MState (Safe × Wire n)) :
    act p (Move.deliver (boxNoise p (List.finRange n))) x = act p Move.wear x := rfl

theorem noise_alone_cannot_be_read (p : Prob) (r : MState (Safe × Wire n) → ℝ)
    (x : MState (Safe × Wire n)) (up : ¬ r (act p Move.wear x) ≤ r x) :
    ∃ c : CPTPMap (Wire n) (Wire n), ¬ r (act p (Move.deliver c) x) ≤ r x :=
  ⟨boxNoise p (List.finRange n), up⟩

/-- Every box with a bit or more is a member under noise below one half:
    the first tick of a protocol that works takes some of the pair. -/
theorem member {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (pos : 0 < n) :
    (refilled n p).Member Starts := by
  obtain ⟨enc, Φ, Λ, -, -, good⟩ :=
    Attain.finite (l := 1) (n := n) odd_one p (t := 1) one_pos (by omega)
  rw [failure_one] at good
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1/2 - (p:ℝ) := ⟨_, rfl⟩
  have dp : 0 < δ := by rw [hδ]; linarith
  have good' : 1 - ((1:ℕ):ℝ) * (p:ℝ) ≤ readout p Φ (start enc) Λ 1 := good
  have endtest : 1/2 + δ ≤ readout p Φ (start enc) Λ 1 := by
    rw [hδ]; push_cast at good'; linarith
  have kp := (Uniform.ranges hp half).2.2.2.2
  have pay := payment Φ enc Λ (Uniform.one hp half _) (Charge.paid dp) dp kp.le
    (show 0 < 1 from one_pos) endtest
  have Ap : 0 < A δ (Uniform.K p) := by unfold A; positivity
  have took := lt_of_lt_of_le (mul_pos Ap (exp_pos _)) pay
  refine ⟨toll p, grows p, start enc, [Move.wear, Move.deliver (Φ 0)], ⟨enc, rfl⟩, ?_⟩
  have e : (refilled n p).run [Move.wear, Move.deliver (Φ 0)] (start enc) =
      SealedMemory.run p Φ (start enc) 1 := by
    show ((CPTPMap.id (dIn := Safe)).prod (Φ 0))
      (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) (start enc)) = _
    rw [two_controls]
    rfl
  show ¬ (1/2 - left ((refilled n p).run [Move.wear, Move.deliver (Φ 0)] (start enc)) ≤
    1/2 - left (start enc))
  rw [e]
  have a : mass p Φ (start enc) 0 = left (start enc) := rfl
  have b : mass p Φ (start enc) (0+1) = left (SealedMemory.run p Φ (start enc) 1) := rfl
  rw [a, b] at took
  linarith

/-! ## The entropy the noise puts in and the deliveries take out -/

/-- The entropy the noise adds along a run. -/
def added (p : Prob) : List (Move n) → MState (Safe × Wire n) → ℝ
  | [], _ => 0
  | .wear :: tr, x => (Sᵥₙ (act p .wear x) - Sᵥₙ x) + added p tr (act p .wear x)
  | m :: tr, x => added p tr (act p m x)

/-- The entropy the deliveries and controls remove along a run. -/
def removed (p : Prob) : List (Move n) → MState (Safe × Wire n) → ℝ
  | [], _ => 0
  | .wear :: tr, x => removed p tr (act p .wear x)
  | m :: tr, x => (Sᵥₙ x - Sᵥₙ (act p m x)) + removed p tr (act p m x)

def ticks : List (Move n) → ℕ
  | [] => 0
  | .wear :: tr => ticks tr + 1
  | _ :: tr => ticks tr

def deliveries : List (Move n) → ℕ
  | [] => 0
  | .deliver _ :: tr => deliveries tr + 1
  | _ :: tr => deliveries tr

/-- The price of a run counts its ticks and its deliveries. -/
theorem price_counts (p : Prob) (tr : List (Move n)) :
    (refilled n p).total tr = ticks tr + deliveries tr := by
  induction tr with
  | nil => rfl
  | cons m tr ih =>
    cases m with
    | wear =>
      show 1 + (refilled n p).total tr = ticks tr + 1 + deliveries tr
      omega
    | deliver c =>
      show 1 + (refilled n p).total tr = ticks tr + (deliveries tr + 1)
      omega
    | turn c back u ub undo =>
      show 0 + (refilled n p).total tr = ticks tr + deliveries tr
      omega

/-- The balance: what the noise added less what was removed is the change
    in the joint entropy over the run. -/
theorem balance (p : Prob) (tr : List (Move n)) : ∀ x : MState (Safe × Wire n),
    added p tr x - removed p tr x = Sᵥₙ ((refilled n p).run tr x) - Sᵥₙ x := by
  induction tr with
  | nil => intro x; simp [added, removed, System.run]
  | cons m tr ih =>
    intro x
    have h := ih (act p m x)
    cases m with
    | wear =>
      show (Sᵥₙ (act p .wear x) - Sᵥₙ x) + added p tr (act p .wear x) -
        removed p tr (act p .wear x) = Sᵥₙ ((refilled n p).run tr (act p .wear x)) - Sᵥₙ x
      linarith
    | deliver c =>
      show added p tr (act p (.deliver c) x) -
        ((Sᵥₙ x - Sᵥₙ (act p (.deliver c) x)) + removed p tr (act p (.deliver c) x)) =
        Sᵥₙ ((refilled n p).run tr (act p (.deliver c) x)) - Sᵥₙ x
      linarith
    | turn c back u ub undo =>
      show added p tr (act p (.turn c back u ub undo) x) -
        ((Sᵥₙ x - Sᵥₙ (act p (.turn c back u ub undo) x)) +
          removed p tr (act p (.turn c back u ub undo) x)) =
        Sᵥₙ ((refilled n p).run tr (act p (.turn c back u ub undo) x)) - Sᵥₙ x
      linarith

/-- A free control removes nothing, and a delivery removes at most what
    the box and the safe can hold. -/
theorem removed_le (p : Prob) (tr : List (Move n)) : ∀ x : MState (Safe × Wire n),
    removed p tr x ≤ deliveries tr * (((n:ℝ)+1) * log 2) := by
  induction tr with
  | nil => intro x; simp [removed, deliveries]
  | cons m tr ih =>
    intro x
    have h := ih (act p m x)
    cases m with
    | wear =>
      show removed p tr (act p .wear x) ≤ deliveries tr * (((n:ℝ)+1) * log 2)
      exact h
    | deliver c =>
      show (Sᵥₙ x - Sᵥₙ (act p (.deliver c) x)) + removed p tr (act p (.deliver c) x) ≤
        ((deliveries tr + 1 : ℕ) : ℝ) * (((n:ℝ)+1) * log 2)
      have cap := Refill.capacity x
      have low := Sᵥₙ_nonneg (act p (.deliver c) x)
      push_cast
      linarith
    | turn c back u ub undo =>
      show (Sᵥₙ x - Sᵥₙ (act p (.turn c back u ub undo) x)) +
        removed p tr (act p (.turn c back u ub undo) x) ≤ deliveries tr * (((n:ℝ)+1) * log 2)
      have same : Sᵥₙ (act p (.turn c back u ub undo) x) = Sᵥₙ x :=
        SealedMachine.turn_keeps u ub undo x
      linarith

/-! ## Runs of the machine and runs of the protocol with any controls -/

/-- The entropy the noise adds over the first `t` ticks of a protocol. -/
def gainOf (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (ρ : MState (Safe × Wire n))
    (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, (Sᵥₙ (noisyRun p Φ ρ j) - Sᵥₙ (SealedMemory.run p Φ ρ j))

theorem gain_glue (p : Prob) (first : CPTPMap (Wire n) (Wire n))
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (ρ : MState (Safe × Wire n)) (t : ℕ) :
    gainOf p (glue first Φ) ρ (t+1) = (Sᵥₙ (noisyRun p (glue first Φ) ρ 0) - Sᵥₙ ρ) +
      gainOf p Φ
        (((CPTPMap.id (dIn := Safe)).prod (first ∘ₘ boxNoise p (List.finRange n))) ρ) t := by
  unfold gainOf
  have rest : ∀ j ∈ Finset.range t,
      Sᵥₙ (noisyRun p (glue first Φ) ρ (j+1)) - Sᵥₙ (SealedMemory.run p (glue first Φ) ρ (j+1)) =
      Sᵥₙ (noisyRun p Φ
        (((CPTPMap.id (dIn := Safe)).prod (first ∘ₘ boxNoise p (List.finRange n))) ρ) j) -
      Sᵥₙ (SealedMemory.run p Φ
        (((CPTPMap.id (dIn := Safe)).prod (first ∘ₘ boxNoise p (List.finRange n))) ρ) j) := by
    intro j _
    unfold noisyRun
    rw [run_glue]
  rw [Finset.sum_range_succ', Finset.sum_congr rfl rest]
  exact add_comm _ _

/-- Every run of the machine is a run of the protocol: what is done before
    the first tick joins the start, and what is done after a tick is that
    tick's control. The ticks and the entropy the noise adds agree. -/
theorem shape (p : Prob) (tr : List (Move n)) : ∀ x : MState (Safe × Wire n),
    ∃ (G : CPTPMap (Wire n) (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n)),
      (refilled n p).run tr x =
        SealedMemory.run p Φ (((CPTPMap.id (dIn := Safe)).prod G) x) (ticks tr) ∧
      added p tr x = gainOf p Φ (((CPTPMap.id (dIn := Safe)).prod G) x) (ticks tr) := by
  induction tr with
  | nil =>
    intro x
    refine ⟨CPTPMap.id, fun _ => CPTPMap.id, (no_control x).symm, ?_⟩
    simp [added, gainOf, ticks]
  | cons m tr ih =>
    intro x
    obtain ⟨G, Φ, e, g⟩ := ih (act p m x)
    cases m with
    | wear =>
      have noisy : noisyRun p (glue G Φ) x 0 = act p .wear x := by
        show TickBudget.noisy (noise p) (List.finRange n) x =
          ((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x
        rw [joint_noise]
      have step : (refilled n p).run (Move.wear :: tr) x =
          (refilled n p).run tr (act p .wear x) := rfl
      have head : added p (Move.wear :: tr) x =
          (Sᵥₙ (act p .wear x) - Sᵥₙ x) + added p tr (act p .wear x) := rfl
      have count : ticks (Move.wear :: tr) = ticks tr + 1 := rfl
      refine ⟨CPTPMap.id, glue G Φ, ?_, ?_⟩
      · rw [count, step, e, no_control, run_glue, ← two_controls]
        rfl
      · rw [count, head, g, no_control, gain_glue, noisy, ← two_controls]
        rfl
    | deliver c =>
      refine ⟨G ∘ₘ c, Φ, ?_, ?_⟩
      · show (refilled n p).run tr (act p (.deliver c) x) =
          SealedMemory.run p Φ (((CPTPMap.id (dIn := Safe)).prod (G ∘ₘ c)) x) (ticks tr)
        rw [e, ← two_controls]
        rfl
      · show added p tr (act p (.deliver c) x) =
          gainOf p Φ (((CPTPMap.id (dIn := Safe)).prod (G ∘ₘ c)) x) (ticks tr)
        rw [g, ← two_controls]
        rfl
    | turn c back u ub undo =>
      refine ⟨G ∘ₘ c, Φ, ?_, ?_⟩
      · show (refilled n p).run tr (act p (.turn c back u ub undo) x) =
          SealedMemory.run p Φ (((CPTPMap.id (dIn := Safe)).prod (G ∘ₘ c)) x) (ticks tr)
        rw [e, ← two_controls]
        rfl
      · show added p tr (act p (.turn c back u ub undo) x) =
          gainOf p Φ (((CPTPMap.id (dIn := Safe)).prod (G ∘ₘ c)) x) (ticks tr)
        rw [g, ← two_controls]
        rfl

/-- The paid rate. A run from a box with its partner in the safe that still
    passes the test after `t` ticks has had this much entropy put in by the
    noise. -/
theorem paid (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    (x : MState (Safe × Wire n)) (tr : List (Move n)) (Λ : CPTPMap (Wire n) Safe)
    (begin : Starts x) (some : 0 < ticks tr)
    (endtest : 1/2 + δ ≤ found Λ ((refilled n p).run tr x)) :
    (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤
      B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) * added p tr x := by
  obtain ⟨enc, rfl⟩ := begin
  obtain ⟨G, Φ, e, g⟩ := shape p tr (start enc)
  have s : ((CPTPMap.id (dIn := Safe)).prod G) (start enc) = start (G ∘ₘ enc) := by
    unfold start
    rw [prod_comp, CPTPMap.compose_eq]
  rw [e, s] at endtest
  rw [g, s]
  exact Refill.paid p Φ (G ∘ₘ enc) Λ hp half dp some endtest

/-- The same rate as a count of deliveries: each takes out at most what the
    safe and the box can hold, so a run that still passes needs this many. -/
theorem deliveries_needed (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (x : MState (Safe × Wire n)) (tr : List (Move n))
    (Λ : CPTPMap (Wire n) Safe) (begin : Starts x) (some : 0 < ticks tr)
    (endtest : 1/2 + δ ≤ found Λ ((refilled n p).run tr x)) :
    (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤
      B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) *
        ((deliveries tr + 1 : ℝ) * (((n:ℝ)+1) * log 2)) := by
  have rate := paid p hp half dp x tr Λ begin some endtest
  have bal := balance p tr x
  have out := removed_le p tr x
  have cap := Refill.capacity ((refilled n p).run tr x)
  have low := Sᵥₙ_nonneg x
  have kp : 0 < Uniform.K p := (Uniform.ranges hp half).2.2.2.2
  have lp : 0 < 1 - (1 - 2*(p:ℝ))^2 := by nlinarith
  have factor : 0 ≤ B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) := by unfold B; positivity
  refine rate.trans (mul_le_mul_of_nonneg_left ?_ factor)
  linarith

/-- The refilled box is a member, so the laws of every machine hold of it,
    and with the inequality about one noisy bit a run that still passes has
    paid for its deliveries at the stated rate. -/
theorem law (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (dp : 0 < δ)
    (pos : 0 < n) :
    (refilled n p).Member Starts ∧
    (∀ (x : MState (Safe × Wire n)) (tr back : List (Move n)),
      ¬ (refilled n p).read ((refilled n p).run tr x) ≤ (refilled n p).read x →
      (refilled n p).run back ((refilled n p).run tr x) ≠ x) ∧
    (∀ (x : MState (Safe × Wire n)) (tr : List (Move n)),
      ¬ (refilled n p).read ((refilled n p).run tr x) ≤ (refilled n p).read x →
      1 ≤ (refilled n p).total tr) ∧
    (∀ tr : List (Move n), (refilled n p).total tr = ticks tr + deliveries tr) ∧
    (∀ (x : MState (Safe × Wire n)) (tr : List (Move n)) (Λ : CPTPMap (Wire n) Safe),
      Starts x → 0 < ticks tr → 1/2 + δ ≤ found Λ ((refilled n p).run tr x) →
      (ticks tr : ℝ) * log (2 * A δ (Uniform.K p) * ticks tr) ≤
        B δ (Uniform.K p) / (1 - (1 - 2*(p:ℝ))^2) *
          ((deliveries tr + 1 : ℝ) * (((n:ℝ)+1) * log 2))) := by
  have m := member (n := n) hp half pos
  exact ⟨m, ((refilled n p).root m).1, fun x tr up => (refilled n p).floor m.1 tr x up,
    price_counts p, fun x tr Λ b s e => deliveries_needed p hp half dp x tr Λ b s e⟩

#print axioms member
#print axioms toll
#print axioms grows
#print axioms noise_alone_cannot_be_read
#print axioms price_counts
#print axioms balance
#print axioms shape
#print axioms paid
#print axioms deliveries_needed
#print axioms law
end RefillMachine
