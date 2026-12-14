import Window
import Boundary

/- A finite scheduled run. Work is allowed before the first layer
   and after each layer. No operation has access to the safe. -/
noncomputable section
open scoped MatrixMap
open Vote Waiting Blocks SealedMemory Window
namespace Flow
variable {n k m N b t : ℕ}
abbrev Joint (k n : ℕ) := MState (Wire k × Wire n)
abbrev Control (N : ℕ) := CPTPMap (Wire N) (Wire N)

inductive Runs (p : Prob) (x : Joint k n) : {m : ℕ} → Joint k m → ℕ → ℕ → Prop where
  | start {m a} {y : Joint k m} (prep : Work x y a) : Runs p x y 0 a
  | next {m m' t b a} {y : Joint k m} {z : Joint k m'}
      (steps : Runs p x y t b) (w : Work (Waiting.tick p y) z a) :
      Runs p x z (t+1) (b+a)

def more (Φ : ℕ → Control N) (c : Control N) (t j : ℕ) := if j < t then Φ j else c

theorem prefix_eq (p : Prob) (x : Joint k N) (Φ : ℕ → Control N) (c : Control N)
    (t j : ℕ) (h : j ≤ t) :
    run p (more Φ c t) x j = run p Φ x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,run,ih (by omega),SealedMemory.tick,SealedMemory.tick,more,if_pos (by omega)]

theorem advance (p : Prob) (x : Joint k N) (Φ : ℕ → Control N) (c : Control N) (t : ℕ) :
    run p (more Φ c t) x (t+1) = act c (Waiting.tick p (run p Φ x t)) := by
  rw [run,prefix_eq p _ Φ c t t le_rfl,SealedMemory.tick,more,if_neg (lt_irrefl t)]
  exact Blocks.chain _ _ _

theorem simulate_prefix (p : Prob) {x : Joint k n} {y : Joint k m} (w : Runs p x y t b) :
    ∀ a : ℕ, b ≤ a → ∃ r : ℕ, ∃ h : m+(a-b)+r=n+a, ∃ c : Control (n+a), ∃ Φ : ℕ → Control (n+a),
      c.map 1 = 1 ∧
      (∀ j, (Φ j).map 1 = 1) ∧ ready h (run p Φ (act c (Boundary.init a x)) t) y := by
  induction w with
  | start prep =>
    intro a cap
    obtain ⟨s,g,c,v,link⟩ := Window.extend prep (show n+a+0=n+a from rfl) cap
    exact ⟨s,g,c,fun _ => CPTPMap.id,v,fun _ => rfl,link _ (Boundary.start a x)⟩
  | @next m m' t b d y z steps w ih =>
    intro a cap
    obtain ⟨r,h,init,Φ,first,u,ok⟩ := ih a (by omega)
    have s := Window.extend w h (by omega)
    rw [show a-b-d=a-(b+d) by omega] at s
    obtain ⟨r',g,c,v,link⟩ := s
    refine ⟨r',g,init,more Φ c t,first,?_,?_⟩
    · intro j
      unfold more
      split
      · exact u j
      · exact v
    · rw [advance]
      exact link _ (Waiting.noise p ok)

theorem simulate (p : Prob) {x : Joint k n} {y : Joint k m} (w : Runs p x y t b)
    (Λ : CPTPMap (Wire m) (Wire k)) :
    ∃ ρ : Joint k (n+b), ∃ Φ : ℕ → Control (n+b), ∃ D : CPTPMap (Wire (n+b)) (Wire k),
      (∀ j, (Φ j).map 1 = 1) ∧ Sᵥₙ x ≤ Sᵥₙ ρ ∧
      act D (run p Φ ρ t) = act Λ y := by
  obtain ⟨r,h,c,Φ,first,u,ok⟩ := simulate_prefix p w b le_rfl
  have en := QuantumMemory.local_control c first (Boundary.init b x)
  rw [Boundary.entropy] at en
  refine ⟨act c (Boundary.init b x),Φ,Λ ∘ₘ Boundary.read h,u,en,?_⟩
  rw [chain,Boundary.finish h ok]

#print axioms advance
#print axioms prefix_eq
#print axioms simulate_prefix
#print axioms simulate
end Flow
