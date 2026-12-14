import Keep
import Issue
import Retire

/- Between noise layers there may be several supplies and several
   retirements. Each uses a declared position in a fixed schedule. -/
noncomputable section
open scoped MatrixMap
open Vote Waiting Blocks
namespace Window
variable {n q r N b m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

inductive Work (x : MState (R × Wire n)) :
    {m : ℕ} → MState (R × Wire m) → ℕ → Prop where
  | idle : Work x x 0
  | operate {m b} {y : MState (R × Wire m)} (w : Work x y b)
      (c : CPTPMap (Wire m) (Wire m)) (u : c.map 1 = 1) :
      Work x (act c y) b
  | receive {m b} {y : MState (R × Wire m)} {z : MState (R × Wire (m+1))}
      (w : Work x y b) (e : Issue.received y z) : Work x z (b+1)
  | drop {m b} {y : MState (R × Wire (m+1))} {z : MState (R × Wire m)}
      (w : Work x y b) (e : Retire.retired y z) : Work x z b

def sim {m : ℕ} (x : MState (R × Wire n)) (y : MState (R × Wire m)) (b : ℕ) :=
  ∀ {q r N : ℕ} (h : n+q+r=N), b ≤ q →
  ∃ s : ℕ, ∃ g : m+(q-b)+s=N, ∃ c : CPTPMap (Wire N) (Wire N),
    c.map 1 = 1 ∧ ∀ ρ, ready h ρ x → ready g (act c ρ) y

theorem extend {x : MState (R × Wire n)} {y : MState (R × Wire m)}
    (w : Work x y b) : sim x y b := by
  induction w with
  | idle =>
    intro q r N h _
    refine ⟨r,h,CPTPMap.id,rfl,?_⟩
    intro ρ ok
    simpa only [act,SealedMemory.prod_id,CPTPMap.id_MState] using ok
  | @operate m b y w c u ih =>
    intro q r N h bn
    obtain ⟨s,g,d,v,f⟩ := ih h bn
    refine ⟨s,g,Keep.lift g c ∘ₘ d,?_,?_⟩
    · change (Keep.lift g c).map (d.map 1) = _
      rw [v,Keep.keep g c u]
    · intro ρ ok
      rw [chain]
      exact Keep.works g c (f ρ ok)
  | @receive m b y z w e ih =>
    intro q r N h bn
    have prev := ih h (by omega)
    rw [show q-b=1+(q-(b+1)) by omega] at prev
    obtain ⟨s,g,d,v,f⟩ := prev
    have g' : m+1+(q-(b+1))+s=N := by omega
    let a := CPTPMap.ofEquiv (Issue.pull g g').symm
    refine ⟨s,g',a ∘ₘ d,?_,?_⟩
    · change a.map (d.map 1) = _
      rw [v]
      exact unit _
    · intro ρ ok
      rw [chain]
      exact Issue.use g g' (f ρ ok) e
  | @drop m b y z w e ih =>
    intro q r N h bn
    obtain ⟨s,g,d,v,f⟩ := ih h bn
    have g' : m+(q-b)+(1+s)=N := by omega
    let a := CPTPMap.ofEquiv (Retire.pull g g').symm
    refine ⟨1+s,g',a ∘ₘ d,?_,?_⟩
    · change a.map (d.map 1) = _
      rw [v]
      exact unit _
    · intro ρ ok
      rw [chain]
      exact Retire.discard g g' (f ρ ok) e

#print axioms extend
end Window
