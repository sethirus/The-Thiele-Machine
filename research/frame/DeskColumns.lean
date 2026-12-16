import DeskClip

/- The first m columns propagate exactly. One extra column gives
   a strictly positive margin for every reachable destination. -/
noncomputable section
open Polynomial Filter Finset DeskRate DeskPolicy DeskDiscount DeskRational DeskClip
open scoped Topology
namespace DeskColumns
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

omit [Fintype S] in
theorem addRows (a L : ℝ) (u : S → ℝ[X]) (A : Finset S) (n : ℕ) :
    clip a L (∑ x ∈ A, u x) n = ∑ x ∈ A, clip a L (u x) n := by
  induction A using Finset.induction_on with
  | empty => simp [DeskClip.zero]
  | @insert x A hx ih => rw [sum_insert hx,sum_insert hx,plus,ih]

omit [Fintype I] in
theorem extractRow (a L : ℝ) (y : S) (i : Option I) (u : S → ℝ[X]) (n : ℕ) :
    clip a L (testRow f k y i u) n = pick f k y i (fun x => clip a L (u x) n) := by
  cases i with
  | none => rfl
  | some i => simp only [testRow,pick,row,times,addRows,div_eq_mul_inv]

structure Chain (a : ℝ) (p : S → Option I) (m : ℕ) (v : ℕ → S → ℝ) (margin : ℝ) : Prop where
  bound : m ≤ Fintype.card S
  strict : 0 < margin
  base : ∀ y, v 0 y = 0
  dead : ∀ y, seed D f k y = 0 → ∀ j, v j y = 0
  lower : ∀ j ≤ m+1, ∀ y, 0 ≤ v j y
  dominates : ∀ j ≤ m+1, ∀ y i, pick f k y i (v j) ≤ pick f k y (p y) (v j)
  advance : ∀ j < m, ∀ y, a * v (j+1) y + v j y = pick f k y (p y) (v (j+1))
  last : ∀ y, a * v (m+1) y + v m y =
    pick f k y (p y) (v (m+1)) + margin * seed D f k y

theorem extract {a d u p} (s : Sheet D f k p a d u) :
    ∃ m v r, Chain D f k a p m v r := by
  obtain ⟨m,md,z,strict⟩ := DeskClip.order a d s.positive
  have nn : ∀ᶠ L in atTop, ∀ j : Fin (m+2), ∀ y, 0 ≤ clip a L (u y) j := by
    exact eventually_all.mpr fun j => eventually_all.mpr fun y => preserve a j _ (s.nonneg y)
  have all : ∀ᶠ L in atTop, ∀ j : Fin (m+2), ∀ y i,
      0 ≤ clip a L (testRow f k y (p y) u - testRow f k y i u) j := by
    exact eventually_all.mpr fun j => eventually_all.mpr fun y =>
      eventually_all.mpr fun i => preserve a j _ (s.beats y i)
  obtain ⟨L,lo,win⟩ := (nn.and all).exists
  let v (j : ℕ) := fun y => clip a L (u y) j
  have recu (j) (y) : a * v (j+1) y + v j y =
      pick f k y (p y) (v (j+1)) + clip a L d (j+1) * seed D f k y := by
    unfold v
    rw [← shift, s.exactRow,plus,times,extractRow]
  refine ⟨m,v,_,md.trans s.monicBound,strict L,fun _ => rfl,?_,?_,?_,?_,recu m⟩
  · intro y dead j
    simp [v,s.support y dead,DeskClip.zero]
  · intro j hj
    exact lo ⟨j,by omega⟩
  · intro j hj y i
    have e := win ⟨j,by omega⟩ y i
    rw [minus,extractRow,extractRow] at e
    exact sub_nonneg.mp e
  · intro j hj y
    simpa [z L (j+1) hj] using recu j y

theorem columns (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) :
    ∃ p m v r, Chain D f k (Real.exp c) p m v r := by
  obtain ⟨p,_,_,s⟩ := stationary D f k pos start e
  exact ⟨p,extract D f k s⟩

theorem critical {p m v r} (h : Chain D f k 1 p m v r) (y : S) :
    r * seed D f k y ≤ v m y := by
  have l := h.dominates _ le_rfl y none
  change v (m+1) y ≤ _ at l
  linarith [h.last y]

end DeskColumns
#print axioms DeskColumns.addRows
#print axioms DeskColumns.extractRow
#print axioms DeskColumns.extract
#print axioms DeskColumns.columns
#print axioms DeskColumns.critical
