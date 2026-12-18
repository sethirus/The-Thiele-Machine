import Lifetime
import Linked
import Machine

/- The sealed box as a member of the machine. A state is the safe and the
   box together, and the reading is their joint entropy. A tick is the phase
   noise on every bit of the box followed by a unital control, and it costs
   one. A control that another unital control undoes costs nothing. The two
   lifetime ceilings are then bounds on the total price of a run. -/
noncomputable section
open Real QuantumMemory SealedMemory PairTest Joined
namespace SealedMachine
set_option maxRecDepth 4096

variable {n : ℕ}

/-- The moves on the box. -/
inductive Move (n : ℕ) : Type
  | tick (c : CPTPMap (Wire n) (Wire n)) (unital : c.map 1 = 1)
  | turn (c back : CPTPMap (Wire n) (Wire n)) (unital : c.map 1 = 1)
      (unitalBack : back.map 1 = 1) (undo : back ∘ₘ c = CPTPMap.id)

def price : Move n → ℕ
  | .tick _ _ => 1
  | .turn _ _ _ _ _ => 0

def act (p : Prob) : Move n → MState (Safe × Wire n) → MState (Safe × Wire n)
  | .tick c _, x =>
    ((CPTPMap.id (dIn := Safe)).prod (c ∘ₘ boxNoise p (List.finRange n))) x
  | .turn c _ _ _ _, x => ((CPTPMap.id (dIn := Safe)).prod c) x

abbrev sealed (n : ℕ) (p : Prob) : System ℝ where
  State := MState (Safe × Wire n)
  Instr := Move n
  step := fun x m => act p m x
  cost := price
  read := fun x => Sᵥₙ x

/-- A sealed box starts with its partner in the safe. -/
def Starts (x : MState (Safe × Wire n)) : Prop := ∃ enc : CPTPMap Safe (Wire n), x = start enc

theorem coherence_nonneg (x : MState (Safe × Wire n)) : 0 ≤ coherence x := by
  unfold coherence TickBudget.coherence
  rw [erased_all]
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_zero, ← coherence_cost]
  exact EReal.coe_ennreal_nonneg _

theorem rate_nonneg (p : Prob) : 0 ≤ 1 - (1 - 2*(p:ℝ))^2 := by
  nlinarith [p.2.1, p.2.2]

/-- The noise of a tick never lowers the reading. -/
theorem noise_grows (p : Prob) (x : MState (Safe × Wire n)) :
    Sᵥₙ x ≤ Sᵥₙ (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x) := by
  have h := tick_gain (Site.all 1 n p) x
  have c := mul_nonneg (rate_nonneg p) (coherence_nonneg x)
  linarith

theorem tick_split (p : Prob) (c : CPTPMap (Wire n) (Wire n)) (x : MState (Safe × Wire n)) :
    ((CPTPMap.id (dIn := Safe)).prod (c ∘ₘ boxNoise p (List.finRange n))) x =
      ((CPTPMap.id (dIn := Safe)).prod c)
        (((CPTPMap.id (dIn := Safe)).prod (boxNoise p (List.finRange n))) x) := by
  rw [prod_comp, CPTPMap.compose_eq]

theorem two_controls (a b : CPTPMap (Wire n) (Wire n)) (x : MState (Safe × Wire n)) :
    ((CPTPMap.id (dIn := Safe)).prod a) (((CPTPMap.id (dIn := Safe)).prod b) x) =
      ((CPTPMap.id (dIn := Safe)).prod (a ∘ₘ b)) x := by
  rw [prod_comp, CPTPMap.compose_eq]

theorem no_control (x : MState (Safe × Wire n)) :
    ((CPTPMap.id (dIn := Safe)).prod (CPTPMap.id (dIn := Wire n))) x = x := by
  rw [prod_id, CPTPMap.id_MState]

theorem id_unital : (CPTPMap.id (dIn := Wire n)).map 1 = 1 := by
  rw [CPTPMap.id_map]; rfl

theorem comp_unital {a b : CPTPMap (Wire n) (Wire n)} (ua : a.map 1 = 1) (ub : b.map 1 = 1) :
    (a ∘ₘ b).map 1 = 1 := by
  show a.map (b.map 1) = 1
  rw [ub, ua]

/-- A control that can be undone leaves the reading where it was. -/
theorem turn_keeps {c back : CPTPMap (Wire n) (Wire n)} (u : c.map 1 = 1)
    (ub : back.map 1 = 1) (undo : back ∘ₘ c = CPTPMap.id) (x : MState (Safe × Wire n)) :
    Sᵥₙ (((CPTPMap.id (dIn := Safe)).prod c) x) = Sᵥₙ x := by
  apply le_antisymm
  · have h := local_control back ub (((CPTPMap.id (dIn := Safe)).prod c) x)
    rw [two_controls, undo, no_control] at h
    exact h
  · exact local_control c u x

theorem grows (p : Prob) : (sealed n p).Grows := by
  intro x m
  cases m with
  | tick c u =>
    show Sᵥₙ x ≤ Sᵥₙ (((CPTPMap.id (dIn := Safe)).prod (c ∘ₘ boxNoise p (List.finRange n))) x)
    rw [tick_split]
    exact (noise_grows p x).trans (local_control c u _)
  | turn c back u ub undo => exact local_control c u x

/-- Only a tick can raise the reading, and a tick costs one. -/
theorem toll (p : Prob) : (sealed n p).Toll := by
  intro x m up
  cases m with
  | tick c u => exact le_rfl
  | turn c back u ub undo => exact absurd (turn_keeps u ub undo x).le up

/-- If the pair is still found more than half the time after a tick or more,
    the start had something for the noise to take. -/
theorem holds_something {p : Prob} {Φ : ℕ → CPTPMap (Wire n) (Wire n)}
    {x : MState (Safe × Wire n)} (Λ : CPTPMap (Wire n) Safe) {t : ℕ} (tp : 0 < t)
    (good : 1/2 < readout p Φ x Λ t) : 0 < coherence x := by
  obtain ⟨v, vk, _, vp, cost⟩ := tick_readout (p := p) (Φ := Φ) (ρ₀ := x) Λ t 0 tp
  have F1 : readout p Φ x Λ t ≤ 1 := ((targetRead (pairs Safe)).measure _ true).2.2
  have bit := TickBudget.one_bit_cost good.le F1
    (vp (show (0:ℝ) < readout p Φ x Λ t by linarith)) (by simpa using vk)
  have strict : binEntropy (readout p Φ x Λ t) < log 2 :=
    binEntropy_lt_log_two.2 (by intro e; rw [e] at good; norm_num at good)
  have after : 0 < coherence (noisyRun p Φ x 0) := by
    have := bit.trans cost
    linarith
  have fix : ∀ (i : Fin n) (y : MState (Safe × Wire n)),
      erase i (noise p i y) = erase i y := fun i y => pinch_after_phase p _ y
  have comm : ∀ (i j : Fin n) (y : MState (Safe × Wire n)),
      erase i (noise p j y) = noise p j (erase i y) := fun i j y => pinch_phase_comm p _ _ y
  have e := TickBudget.erased_noisy fix comm (List.finRange n) x
  have up := noise_grows p x
  rw [joint_noise] at up
  simp only [coherence, TickBudget.coherence, noisyRun, SealedMemory.run, e] at after ⊢
  linarith

/-- The first tick raises the reading of such a start. -/
theorem first_tick {p : Prob} (hp : 0 < (p:ℝ)) (one : (p:ℝ) < 1)
    {x : MState (Safe × Wire n)} (some : 0 < coherence x) :
    ¬ (sealed n p).read ((sealed n p).run [Move.tick CPTPMap.id id_unital] x) ≤
      (sealed n p).read x := by
  show ¬ Sᵥₙ (((CPTPMap.id (dIn := Safe)).prod
    (CPTPMap.id ∘ₘ boxNoise p (List.finRange n))) x) ≤ Sᵥₙ x
  rw [CPTPMap.id_compose]
  have h := tick_gain (Site.all 1 n p) x
  have b : 0 < 1 - (1 - 2*(p:ℝ))^2 := by nlinarith
  have := mul_pos b some
  linarith

/-- The box is a member whenever some protocol keeps the pair for a tick. -/
theorem member_of_works {p : Prob} (hp : 0 < (p:ℝ)) (one : (p:ℝ) < 1)
    (works : ∃ (enc : CPTPMap Safe (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
      (Λ : CPTPMap (Wire n) Safe) (t : ℕ), 0 < t ∧ 1/2 < readout p Φ (start enc) Λ t) :
    (sealed n p).Member Starts := by
  obtain ⟨enc, Φ, Λ, t, tp, good⟩ := works
  exact ⟨toll p, grows p, start enc, [Move.tick CPTPMap.id id_unital], ⟨enc, rfl⟩,
    first_tick hp one (holds_something Λ tp good)⟩

theorem failure_one (p : ℝ) : Majority.failure p 1 = p := by
  unfold Majority.failure
  have e : ((Finset.univ : Majority.Word 1).powerset.filter fun s => 1 < 2 * s.card) = {Finset.univ} := by
    decide
  rw [e, Finset.sum_singleton]
  simp [Majority.weight]

/-- Every box with a bit or more is a member under noise below one half. -/
theorem member {p : Prob} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2) (pos : 0 < n) :
    (sealed n p).Member Starts := by
  apply member_of_works hp (by linarith)
  obtain ⟨enc, Φ, Λ, -, -, good⟩ :=
    Attain.finite (l := 1) (n := n) odd_one p (t := 1) one_pos (by omega)
  rw [failure_one] at good
  exact ⟨enc, Φ, Λ, 1, one_pos, lt_of_lt_of_le (by push_cast; linarith) good⟩

/-! ## Runs of the machine and runs of the sealed protocol -/

theorem run_shift (p : Prob) (Ψ : ℕ → CPTPMap (Wire n) (Wire n)) (ρ : MState (Safe × Wire n)) :
    ∀ j, SealedMemory.run p Ψ ρ (j+1) =
      SealedMemory.run p (fun m => Ψ (m+1)) (SealedMemory.run p Ψ ρ 1) j
  | 0 => rfl
  | j+1 => by
    show ((CPTPMap.id (dIn := Safe)).prod (tick p Ψ (j+1))) (SealedMemory.run p Ψ ρ (j+1)) =
      ((CPTPMap.id (dIn := Safe)).prod (tick p (fun m => Ψ (m+1)) j))
        (SealedMemory.run p (fun m => Ψ (m+1)) (SealedMemory.run p Ψ ρ 1) j)
    rw [run_shift p Ψ ρ j]
    rfl

/-- A protocol with one more control in front. -/
def glue (first : CPTPMap (Wire n) (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n)) :
    ℕ → CPTPMap (Wire n) (Wire n)
  | 0 => first
  | j+1 => Φ j

theorem run_glue (p : Prob) (first : CPTPMap (Wire n) (Wire n))
    (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (ρ : MState (Safe × Wire n)) (t : ℕ) :
    SealedMemory.run p (glue first Φ) ρ (t+1) =
      SealedMemory.run p Φ
        (((CPTPMap.id (dIn := Safe)).prod (first ∘ₘ boxNoise p (List.finRange n))) ρ) t := by
  rw [run_shift]
  rfl

/-- Every run of the machine is a run of the sealed protocol: free controls
    before the first tick join the start, the others join the control of the
    tick before them, and the ticks are counted by the total price. -/
theorem shape (p : Prob) (tr : List (Move n)) : ∀ x : MState (Safe × Wire n),
    ∃ (G : CPTPMap (Wire n) (Wire n)) (Φ : ℕ → CPTPMap (Wire n) (Wire n)),
      G.map 1 = 1 ∧ (∀ j, (Φ j).map 1 = 1) ∧
      (sealed n p).run tr x =
        SealedMemory.run p Φ (((CPTPMap.id (dIn := Safe)).prod G) x) ((sealed n p).total tr) := by
  induction tr with
  | nil =>
    intro x
    exact ⟨CPTPMap.id, fun _ => CPTPMap.id, id_unital, fun _ => id_unital, (no_control x).symm⟩
  | cons m tr ih =>
    intro x
    cases m with
    | tick c u =>
      obtain ⟨G, Φ, uG, uΦ, e⟩ := ih (act p (Move.tick c u) x)
      refine ⟨CPTPMap.id, glue (G ∘ₘ c) Φ, id_unital, ?_, ?_⟩
      · intro j
        cases j with
        | zero => exact comp_unital uG u
        | succ j => exact uΦ j
      · have cost : (sealed n p).total (Move.tick c u :: tr) = (sealed n p).total tr + 1 :=
          Nat.add_comm 1 _
        have step : (sealed n p).run (Move.tick c u :: tr) x =
            (sealed n p).run tr (act p (Move.tick c u) x) := rfl
        rw [cost, step, e, no_control, run_glue, CPTPMap.compose_assoc, ← two_controls]
        rfl
    | turn c back u ub undo =>
      obtain ⟨G, Φ, uG, uΦ, e⟩ := ih (act p (Move.turn c back u ub undo) x)
      refine ⟨G ∘ₘ c, Φ, comp_unital uG u, uΦ, ?_⟩
      show (sealed n p).run tr (act p (Move.turn c back u ub undo) x) =
        SealedMemory.run p Φ (((CPTPMap.id (dIn := Safe)).prod (G ∘ₘ c)) x)
          (0 + (sealed n p).total tr)
      rw [e, Nat.zero_add, ← two_controls]
      rfl

/-- The ticks of a sealed protocol, as instructions. -/
def ticks (Φ : ℕ → CPTPMap (Wire n) (Wire n)) (unital : ∀ j, (Φ j).map 1 = 1) (t : ℕ) :
    List (Move n) :=
  (List.range t).map fun j => Move.tick (Φ j) (unital j)

/-- Every unital sealed protocol is a run of the machine, at a price equal to its length. -/
theorem protocol_is_run (p : Prob) (Φ : ℕ → CPTPMap (Wire n) (Wire n))
    (unital : ∀ j, (Φ j).map 1 = 1) (x : MState (Safe × Wire n)) : ∀ t,
    (sealed n p).run (ticks Φ unital t) x = SealedMemory.run p Φ x t ∧
      (sealed n p).total (ticks Φ unital t) = t
  | 0 => ⟨rfl, rfl⟩
  | t+1 => by
    obtain ⟨r, c⟩ := protocol_is_run p Φ unital x t
    unfold ticks at r c ⊢
    rw [List.range_succ, List.map_append, System.run_append, System.total_append, r, c]
    exact ⟨rfl, rfl⟩

/-- The pair test at the end of a run. -/
def found (Λ : CPTPMap (Wire n) Safe) (x : MState (Safe × Wire n)) : ℝ :=
  (targetRead (pairs Safe)).measure (((CPTPMap.id (dIn := Safe)).prod Λ) x) true

/-! ## The ceilings, as bounds on the total price -/

/-- The linear ceiling. Whatever state the run starts from, if the pair is
    found more than half the time at the end, the total price is bounded by
    the size of the box. -/
theorem linear (p : Prob) (x : MState (Safe × Wire n)) (tr : List (Move n))
    (Λ : CPTPMap (Wire n) Safe) :
    let a := (1 - 2*(p:ℝ))^2
    let F := found Λ ((sealed n p).run tr x)
    1/2 < F →
      (1 - a) * ((sealed n p).total tr : ℝ) * (1 - binEntropy F / log 2) ≤ a * (n + 1) := by
  intro a F good
  obtain ⟨G, Φ, -, uΦ, e⟩ := shape p tr x
  have h := (Linked.sealed_memory (k := 1) (p := p)
    (ρ₀ := ((CPTPMap.id (dIn := Safe)).prod G) x) uΦ Λ ((sealed n p).total tr)).2.2 rfl
  simp only [F, found, e] at good ⊢
  exact (h good).1

/-- The ceiling of order `n / log n`, for a box that starts with its
    partner in the safe. -/
theorem ceiling (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (target : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (x : MState (Safe × Wire n)) (tr : List (Move n)) (Λ : CPTPMap (Wire n) Safe),
        Starts x → 1/2 + δ ≤ found Λ ((sealed n p).run tr x) →
        ((sealed n p).total tr : ℝ) ≤ C * n / log n := by
  obtain ⟨c, C, -, Cp, N, h⟩ := Lifetime.order p hp half dp target
  refine ⟨C, Cp, N, fun n big x tr Λ ⟨enc, at_start⟩ good => ?_⟩
  subst at_start
  obtain ⟨G, Φ, -, uΦ, e⟩ := shape p tr (start enc)
  have s : ((CPTPMap.id (dIn := Safe)).prod G) (start enc) = start (G ∘ₘ enc) := by
    unfold start
    rw [prod_comp, CPTPMap.compose_eq]
  rw [e, s] at good
  exact (h n big).2 _ (G ∘ₘ enc) Φ Λ uΦ good

/-- The ceiling is reached to within a constant: some run of that order
    still passes the test. -/
theorem attained (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (target : δ < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (x : MState (Safe × Wire n)) (tr : List (Move n)) (Λ : CPTPMap (Wire n) Safe),
        Starts x ∧ c * n / log n ≤ ((sealed n p).total tr : ℝ) ∧
        1/2 + δ ≤ found Λ ((sealed n p).run tr x) := by
  obtain ⟨c, C, cp, -, N, h⟩ := Lifetime.order p hp half dp target
  refine ⟨c, cp, N, fun n big => ?_⟩
  obtain ⟨t, long, enc, Φ, Λ, -, unital, good⟩ := (h n big).1
  obtain ⟨r, cost⟩ := protocol_is_run p Φ unital (start enc) t
  refine ⟨start enc, ticks Φ unital t, Λ, ⟨enc, rfl⟩, ?_, ?_⟩
  · rw [cost]; exact long
  · rw [r]; exact good

/-- The sealed box is a member, so the laws of every machine hold of it, and
    with the inequality about one noisy bit its lifetime is a bound on the
    total price. -/
theorem law (p : Prob) {δ : ℝ} (hp : 0 < (p:ℝ)) (half : (p:ℝ) < 1/2)
    (dp : 0 < δ) (target : δ < 1/2) :
    (∀ n : ℕ, 0 < n → (sealed n p).Member Starts ∧
      (∀ (x : MState (Safe × Wire n)) (tr back : List (Move n)),
        ¬ (sealed n p).read ((sealed n p).run tr x) ≤ (sealed n p).read x →
        (sealed n p).run back ((sealed n p).run tr x) ≠ x) ∧
      (∀ (x : MState (Safe × Wire n)) (tr : List (Move n)),
        ¬ (sealed n p).read ((sealed n p).run tr x) ≤ (sealed n p).read x →
        1 ≤ (sealed n p).total tr) ∧
      (∀ (x : MState (Safe × Wire n)) (tr : List (Move n)) (Λ : CPTPMap (Wire n) Safe),
        1/2 < found Λ ((sealed n p).run tr x) →
        (1 - (1 - 2*(p:ℝ))^2) * ((sealed n p).total tr : ℝ) *
          (1 - binEntropy (found Λ ((sealed n p).run tr x)) / log 2) ≤
            (1 - 2*(p:ℝ))^2 * (n + 1))) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (x : MState (Safe × Wire n)) (tr : List (Move n)) (Λ : CPTPMap (Wire n) Safe),
        Starts x → 1/2 + δ ≤ found Λ ((sealed n p).run tr x) →
        ((sealed n p).total tr : ℝ) ≤ C * n / log n := by
  refine ⟨fun n pos => ?_, SealedMachine.ceiling p hp half dp target⟩
  have m := member (n := n) hp half pos
  exact ⟨m, ((sealed n p).root m).1, fun x tr up => (sealed n p).floor m.1 tr x up,
    fun x tr Λ good => linear p x tr Λ good⟩

#print axioms member
#print axioms toll
#print axioms grows
#print axioms shape
#print axioms protocol_is_run
#print axioms linear
#print axioms ceiling
#print axioms attained
#print axioms law
end SealedMachine
