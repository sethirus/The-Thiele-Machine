import Std

/- A marker for each actual change, ordered by input, then by reverse stage.
   All tests in the construction inspect only finite prefixes. -/
namespace Revisions
abbrev Path := Nat → Bool
def Settles (p : Path) := ∃ t, ∀ n, t ≤ n → p n = p t
def update (p : Path) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n+1) = p n then update p n else n + 1

theorem last (p : Path) (n : Nat) :
    update p n ≤ n ∧ (update p n = 0 ∨ ∃ m, update p n = m+1 ∧ p (m+1) ≠ p m) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Or.inl rfl⟩
  | succ n ih =>
    rw [update]
    split
    · exact ⟨Nat.le.step ih.1, ih.2⟩
    · exact ⟨Nat.le_refl _, Or.inr ⟨n, rfl, by assumption⟩⟩

abbrev Marker (g : Nat → Path) :=
  {z : Nat × Nat // z.2 = 0 ∨ ∃ m, z.2 = m+1 ∧ g z.1 (m+1) ≠ g z.1 m}

variable {g : Nat → Path}
def earlier (a b : Marker g) :=
  a.val.1 < b.val.1 ∨ (a.val.1 = b.val.1 ∧ b.val.2 < a.val.2)

def atStep (g : Nat → Path) (x n : Nat) : Marker g :=
  ⟨(x, update (g x) n), (last (g x) n).2⟩

theorem falls (x n : Nat) :
    (g x (n+1) = g x n ∧ atStep g x (n+1) = atStep g x n) ∨
    (g x (n+1) ≠ g x n ∧ earlier (atStep g x (n+1)) (atStep g x n)) := by
  by_cases h : g x (n+1) = g x n
  · exact Or.inl ⟨h, Subtype.ext (by simp [atStep, update, h])⟩
  · refine Or.inr ⟨h, Or.inr ⟨rfl, ?_⟩⟩
    change update (g x) n < update (g x) (n+1)
    rw [update, if_neg h]
    exact Nat.lt_succ_of_le (last (g x) n).1

theorem bounded (t : Nat → Nat) (h : ∀ x n, t x ≤ n → g x n = g x (t x))
    (a : Marker g) : a.val.2 ≤ t a.val.1 := by
  rcases a.property with ha | ⟨m, ha, ne⟩
  · omega
  apply Classical.byContradiction
  intro bad
  exact ne ((h _ (m+1) (by omega)).trans (h _ m (by omega)).symm)

theorem wellFounded (hg : ∀ x, Settles (g x)) : WellFounded (@earlier g) := by
  let t x := Classical.choose (hg x)
  have ht : ∀ x n, t x ≤ n → g x n = g x (t x) := fun x => Classical.choose_spec (hg x)
  let rank (a : Marker g) := (a.val.1, t a.val.1 - a.val.2)
  apply Subrelation.wf (q := @earlier g) (r := InvImage (Prod.Lex (· < ·) (· < ·)) rank)
  · intro a b ab
    rcases ab with lo | ⟨eq, lt⟩
    · exact Prod.Lex.left _ _ lo
    · have le := bounded t ht a
      change Prod.Lex _ _ (a.val.1, t a.val.1 - a.val.2) (b.val.1, t b.val.1 - b.val.2)
      rw [← eq]
      exact Prod.Lex.right _ (by omega)
  · exact InvImage.wf rank ((Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem stable {α : Type} {r : α → α → Prop} (wf : WellFounded r) (p : Path)
    (c : Nat → α) (dec : ∀ n, (p (n+1) = p n ∧ c (n+1) = c n) ∨ r (c (n+1)) (c n)) :
    Settles p := by
  have find : ∀ a, (∃ n, c n = a) → ∃ n, ∀ j, ¬ r (c j) (c n) := by
    intro a
    induction a using wf.induction with
    | h a ih =>
      rintro ⟨i, rfl⟩
      by_cases h : ∃ j, r (c j) (c i)
      · obtain ⟨j, hj⟩ := h
        exact ih _ hj ⟨j, rfl⟩
      · exact ⟨i, fun j h' => h ⟨j, h'⟩⟩
  obtain ⟨n, low⟩ := find _ ⟨0, rfl⟩
  let m := c n
  refine ⟨n, fun j hj => ?_⟩
  suffices p j = p n ∧ c j = m from this.1
  induction hj with
  | refl => exact ⟨rfl, rfl⟩
  | @step k hk ih =>
    rcases dec k with ⟨eq, same⟩ | lt
    · exact ⟨eq.trans ih.1, same.trans ih.2⟩
    · exact False.elim (low (k+1) (by rw [ih.2] at lt; exact lt))

theorem total (a b : Marker g) : earlier a b ∨ a = b ∨ earlier b a := by
  by_cases h : a.val.1 = b.val.1 ∧ a.val.2 = b.val.2
  · exact Or.inr (Or.inl (Subtype.ext (Prod.ext h.1 h.2)))
  unfold earlier
  omega

theorem transitive (a b c : Marker g) (ab : earlier a b) (bc : earlier b c) :
    earlier a c := by
  unfold earlier at *
  omega

theorem iff_marker : (∀ x, Settles (g x)) ↔ WellFounded (@earlier g) := by
  refine ⟨wellFounded, fun wf x => stable wf (g x) (atStep g x) ?_⟩
  intro n
  exact (falls x n).imp id And.right

/- A guess which definitely changes once, and changes again exactly
   when a delayed event appears. Even the first change has no general
   finality detector if occurrence of the event is undecidable. -/
def signal (halt : Path) : Path
  | 0 => false
  | 1 => true
  | n + 2 => !(halt n)

theorem final_iff (halt : Path) :
    (∀ s, 1 ≤ s → signal halt s = signal halt 1) ↔ ¬ ∃ t, halt t = true := by
  constructor
  · rintro h ⟨t, ht⟩
    have := h (t+2) (by omega)
    simp [signal, ht] at this
  · intro h s hs
    match s with
    | 0 => omega
    | 1 => rfl
    | n + 2 =>
      have hn : halt n ≠ true := fun he => h ⟨n, he⟩
      simp [signal, hn]

theorem signal_settles (halt : Path)
    (persists : ∀ i j, i ≤ j → halt i = true → halt j = true) :
    Settles (signal halt) := by
  by_cases e : ∃ i, halt i = true
  · obtain ⟨i, hi⟩ := e
    refine ⟨i+2, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show i + 2 + j = i + j + 2 by omega, signal, signal, hi,
      persists i (i+j) (by omega) hi]
  · exact ⟨1, (final_iff halt).mpr e⟩

/- An adaptive halting-oracle computation need only agree with the real
   oracle along the actual finite query transcript. -/
theorem transcript {Q : Type} (yes : Q → Bool) (seen : Q → Path)
    (correct : ∀ q, ∃ t, ∀ n, t ≤ n → seen q n = yes q)
    (qs : List Q) : ∃ t, ∀ n, t ≤ n → ∀ q ∈ qs, seen q n = yes q := by
  induction qs with
  | nil => exact ⟨0, by simp⟩
  | cons q rest ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := correct q
    refine ⟨max t u, fun n hn a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hr
    · exact hu _ (by omega)
    · exact ht _ (by omega) _ hr

end Revisions
#print axioms Revisions.total
#print axioms Revisions.transitive
#print axioms Revisions.iff_marker
#print axioms Revisions.final_iff
#print axioms Revisions.signal_settles
#print axioms Revisions.transcript
