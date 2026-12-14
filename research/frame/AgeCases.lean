import AgeMatch

/- For a fixed number of rows the circuit realizes every lower
   exponent. For the reference row every higher exponent fails. -/
noncomputable section
open AgeLayout AgeMemory
namespace AgeCases
variable {q ε : ℝ}

theorem fixed (lo : 0 < q) (hi : q < 1) (_pos : 0 < ε) (cap : ε < 1)
    (d : ℕ) {z : ℝ} (hz : 0 ≤ z) (under : z < AgeVotes.rate q d) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ r pad L : ℕ, Odd r ∧ pad ≤ 1 ∧
      Fintype.card (Input r pad) = k ∧
      Fintype.card (Input r pad ⊕ Site r d) = k+(d+1)*r ∧
      0 < L ∧ z < Real.log ((L:ℝ)+1)/k ∧ succeeds q ε r d pad L := by
  obtain ⟨K,e⟩ := AgeDepth.achievable lo hi cap d hz under
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨odd,l,u,t,b,v,sep⟩ := e m hm
  let r := AgeDepth.length m
  let pad := m-(r+2)
  obtain ⟨f,g⟩ := AgeLayout.count r d pad
  have j : r+2+pad = m := Nat.add_sub_of_le l
  rw [j] at f g
  exact ⟨r,pad,t,odd,by unfold pad r; omega,f,g,b,v,success lo hi sep pad⟩

theorem upper (lo : 0 < q) (hi : q < 1) (pos : 0 < ε)
    {z : ℝ} (hz : AgeRate.alpha q < z) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ m pad n : ℕ, Fintype.card (Input (2*m+1) pad) ≤ k →
      k*z ≤ Real.log ((n:ℝ)+3) → AgeMatch.fades q ε m pad (n+2) := by
  obtain ⟨K,a⟩ := OldWidth.ceiling lo hi pos hz
  refine ⟨K,fun k hk m pad n room large c cs t len h j E ok => ?_⟩
  rw [(AgeLayout.count _ 0 _).1] at room
  simp only [OldEnd.seq,List.length_append,List.length_map,List.length_cons,List.length_nil] at len
  obtain ⟨u,v,b,d,e⟩ := OldEnd.ceiling lo hi c cs t h j ok
  rw [show cs.length=n by omega] at e
  exact ⟨u,v,b,d,e.trans (le_of_not_gt (fun p =>
    (not_lt_of_ge large) (a k hk m n (by omega) p)))⟩

#print axioms fixed
#print axioms upper
end AgeCases
