import Move

/- Storage for T - 1 notes. The last note stays on the active
   block until decoding. Any unused wires are part of the reserve. -/
noncomputable section
open scoped Matrix MatrixMap
open Vote Majority Bank Move
namespace Store
variable {l m u h : ℕ}

abbrev Layout (l m u h : ℕ) := Wire m ≃ ((Fin u → Note l) × Wire h)

def layout (odd : Odd l) (u h : ℕ) : Layout l (u*(l-1)+h) u h :=
  Fintype.equivOfCardEq (by
    have q : Fintype.card (Note l) = 2^(l-1) := by
      obtain ⟨k,rfl⟩ := odd
      rw [notes, Nat.add_sub_cancel]
    simp only [Wire, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      q, pow_add, ← pow_mul]
    rw [Nat.mul_comm u])

def swap (L : Layout l m u h) (i : Fin u) (x : Slot l m) : Slot l m :=
  ((L x.2).1 i, L.symm (Function.update (L x.2).1 i x.1, (L x.2).2))

theorem restore (L : Layout l m u h) (i : Fin u) : Function.Involutive (swap L i) := by
  rintro ⟨a,d⟩
  simp [swap]

def shift (L : Layout l m u h) (j : ℕ) : Equiv.Perm (Slot l m) :=
  if e : j < u then (restore L ⟨j,e⟩).toPerm else Equiv.refl _

def fresh (odd : Odd l) (L : Layout l m u h) (j : ℕ) (d : Wire m) :=
  ∀ i : Fin u, j ≤ i.val → (L d).1 i = blank odd

def start (odd : Odd l) (L : Layout l m u h) : Wire m :=
  L.symm (fun _ => blank odd, fun _ => false)

theorem initial (odd : Odd l) (L : Layout l m u h) : fresh odd L 0 (start odd L) := by
  simp [start, fresh]

theorem nextSlot {odd : Odd l} {L : Layout l m u h} {j : ℕ} {d : Wire m}
    (ready : fresh odd L j d) (more : j < u) (a : Note l) :
    ∃ d' : Wire m, shift L j (a,d) = (blank odd, d') ∧ fresh odd L (j+1) d' := by
  refine ⟨(swap L ⟨j,more⟩ (a,d)).2, ?_, ?_⟩
  · rw [shift, dif_pos more]
    exact Prod.ext (ready ⟨j,more⟩ le_rfl) rfl
  · intro i hi
    have ne : i ≠ ⟨j,more⟩ := by intro e; subst i; simp at hi
    simp [swap, Function.update_of_ne ne, ready i (by omega)]

def controls (odd : Odd l) (L : Layout l m u h) (j : ℕ) :=
  control odd (shift L j)

theorem last (odd : Odd l) (L : Layout l m u h) :
    controls odd L u = CPTPMap.id := by
  have p : pick (perm (shift L u)) = 1 := by
    ext i j
    simp [pick, Matrix.one_apply, shift, perm]
  have q : unit odd (shift L u) = 1 := by rw [unit, p, Matrix.mul_one, full]
  apply CPTPMap.ext
  change MatrixMap.conj (unit odd (shift L u)) = MatrixMap.id _ _
  rw [q, MatrixMap.congruence_one_eq_id]

#print axioms layout
#print axioms restore
#print axioms initial
#print axioms nextSlot
#print axioms last
end Store
