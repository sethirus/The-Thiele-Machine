import SignDay

/- Choose the signs along a finite run. The ending pair of each step
   is used verbatim as the starting pair of the next one. -/
noncomputable section
open Matrix Real WireNoise SignalSize SignRecovery SignPort SignDay ReadBlock
open scoped MatrixOrder ComplexOrder
namespace SignChain
variable {n : ℕ}

def link (q p ε d e h h' c : ℝ) :=
  e ≤ d ∧ e*h' ≤ q^2*(d*h+d*c)+d ∧ h' ≤ q^2*cost q d e h c ∧
    charge ε p * exp (-last q p 0 * cost q d e h c) ≤ d-e

theorem chain {q p ε : ℝ} (lo : 0 < q) (hi : q < 1) (hp : 0 < p)
    (cap : p < 1-q^2) (ep : 0 < ε) {T : ℕ}
    {P : ℕ → Table n → Table n} {w : ℕ → ℕ} (D : ∀ i < T, port (w i) (P i))
    {X : ℕ → Table n} (path : ∀ i < T, X (i+1) = noise n q (P i (X i)))
    {d : ℕ → ℝ} (live : ∀ i ≤ T, ε ≤ d i) (value : ∀ i ≤ T, amt (X i) = 2*d i)
    {s : ℝ} (start : records (X 0) (d 0) s) :
    ∃ h : ℕ → ℝ, h 0 = s ∧ (∀ i ≤ T, records (X i) (d i) (h i)) ∧
      ∀ i < T, link q p ε (d i) (d (i+1)) (h i) (h (i+1)) (w i*log 2) := by
  induction T with
  | zero =>
    exact ⟨fun _ => s,rfl,fun i u => by simpa [show i = 0 by omega] using start,
      fun i u => by omega⟩
  | succ T ih =>
    obtain ⟨h,hs,r,t⟩ := ih (fun i l => D i (by omega)) (fun i l => path i (by omega))
      (fun i l => live i (by omega)) (fun i l => value i (by omega))
    have v := value (T+1) le_rfl
    rw [path T (Nat.lt_succ_self T)] at v
    obtain ⟨dec,u,a,b⟩ := advance lo hi hp cap ep (D T (Nat.lt_succ_self T)) (r T le_rfl)
      (ep.trans_le (live T (by omega))) (value T (by omega)) v (live _ le_rfl)
    refine ⟨fun i => if i ≤ T then h i else u, by simpa using hs,?_,?_⟩
    · intro i l
      dsimp only
      by_cases e : i ≤ T
      · simpa [e] using r i e
      · rw [if_neg e,show i = T+1 by omega,path _ (Nat.lt_succ_self T)]; exact a
    · intro i l
      dsimp only
      by_cases e : i < T
      · rw [if_pos e.le,if_pos (show i+1 ≤ T from e)]; exact t i e
      · rw [show i = T by omega,if_pos le_rfl,if_neg (by omega)]
        exact ⟨dec,b⟩

end SignChain
#print axioms SignChain.chain
