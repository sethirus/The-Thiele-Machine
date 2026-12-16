import QuantumDesk

/- A trial follows the unnormalized vector for one sequence of discarded
   Kraus indices. The zero vector is allowed. No subspace invariant is
   required from the implementation. -/
noncomputable section
open Finset QuantumDesk
namespace KrausDesk
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {W T : ℕ} {D : Finset S} {f : I → S → S} {k : I → ℕ}

def put (s : S) : E W →ₗ[ℂ] X S W where
  toFun u p := if p.1 = s then u p.2 else 0
  map_add' := by intros; ext p; simp [ite_add_ite]
  map_smul' := by intros; ext p; simp [mul_ite]

def OnLabel (s : S) (u : X S W) := ∀ p, u p ≠ 0 → p.1 = s

omit [Fintype S] in
lemma recover {s : S} {u : X S W} (h : OnLabel s u) :
    put s (fun j => u (s,j)) = u := by
  funext ⟨x,j⟩
  by_cases e : x = s
  · subst x; simp [put]
  · have z : u (x,j) = 0 := by by_contra ne; exact e (h _ ne)
    simp [put,e,z]

structure Channel (S : Type) [Fintype S] (k : I → ℕ) (W : ℕ) where
  K : ∀ a, Fin (k a) → X S W →ₗ[ℂ] X S W
  complete : ∀ a u v, ∑ i, dot (K a i u) (K a i v) = dot u v

inductive Trial (D : Finset S) (f : I → S → S) (c : Channel S k W) :
    ℕ → S → X S W → Prop where
  | start {s} : s ∈ D → Trial D f c 0 s (put s (blank W))
  | step {t s u} (a : I) (i : Fin (k a)) : Trial D f c t s u →
      Trial D f c (t+1) (f a s) (c.K a i u)

def Correct (D : Finset S) (f : I → S → S) (c : Channel S k W) (T : ℕ) :=
  ∀ t ≤ T, ∀ s u, Trial D f c t s u → OnLabel s u

variable (D f) (c : Channel S k W)
def reach (t : ℕ) (s : S) : Submodule ℂ (X S W) :=
  Submodule.span ℂ {u | ∃ n ≤ t, Trial D f c n s u}

omit [Fintype I] in
lemma forward (a : I) (i : Fin (k a)) (t : ℕ) (s : S) :
    reach D f c t s ≤ (reach D f c (t+1) (f a s)).comap (c.K a i) := by
  apply Submodule.span_le.mpr
  rintro u ⟨n,le,h⟩
  exact Submodule.subset_span (s := {v | ∃ m ≤ t+1, Trial D f c m (f a s) v})
    ⟨n+1,Nat.succ_le_succ le,.step a i h⟩

omit [Fintype I] in
lemma only (ok : Correct D f c T) (t : ℕ) (ht : t ≤ T) (s : S) (u : X S W)
    (hu : u ∈ reach D f c t s) : OnLabel s u := by
  intro p ne
  by_contra bad
  let atP : X S W →ₗ[ℂ] ℂ := LinearMap.proj p
  have sub : reach D f c t s ≤ LinearMap.ker atP := by
    apply Submodule.span_le.mpr
    rintro v ⟨n,le,h⟩
    apply LinearMap.mem_ker.mpr
    by_contra nz
    exact bad (ok n (le.trans ht) s v h p nz)
  exact ne (LinearMap.mem_ker.mp (sub hu))

omit [Fintype I] in
def envelope (room : 0 < W) (ok : Correct D f c T) : Model D f k W T where
  room := room
  V t s := (reach D f c t s).comap (put s)
  U a := {
    toFun u p := c.K a p.1 u p.2
    map_add' := by intros; funext; simp
    map_smul' := by intros; funext; simp }
  iso a u v := by
    simpa [dot,Fintype.sum_prod_type] using c.complete a u v
  init s hs := by
    change put s (blank W) ∈ reach D f c 0 s
    exact Submodule.subset_span ⟨0,le_rfl,.start hs⟩
  keep t _ s := by
    apply Submodule.comap_mono
    apply Submodule.span_mono
    rintro u ⟨n,le,h⟩
    exact ⟨n,le.trans (Nat.le_succ t),h⟩
  send t ht a y u parts dest i := by
    let v (s : S) := put s (fun j => u (s,j))
    have split : u = ∑ s, v s := by
      funext ⟨s,j⟩
      simp [v,put,Finset.sum_apply]
    have out : c.K a i u ∈ reach D f c (t+1) y := by
      rw [split,map_sum]
      apply Submodule.sum_mem
      intro s _
      by_cases eq : f a s = y
      · rw [← eq]
        exact forward D f c a i t s (show v s ∈ reach D f c t s from parts s)
      · have z : (fun j => u (s,j)) = (0 : E W) := by
          funext j
          by_contra ne
          exact eq (dest (s,j) ne)
        simp [v,z]
    have lab := only D f c ok _ ht y _ out
    refine ⟨lab, ?_⟩
    change put y (fun j => c.K a i u (y,j)) ∈ reach D f c (t+1) y
    rwa [recover lab]

variable {D f}
def unpack (m : Model D f k W T) : Channel S k W where
  K a i := {
    toFun u p := m.U a u (i,p)
    map_add' := by intros; funext; simp
    map_smul' := by intros; funext; simp }
  complete a u v := by simpa [dot,Fintype.sum_prod_type] using m.iso a u v

omit [Fintype I] in
lemma trials (m : Model D f k W T) (t : ℕ) (ht : t ≤ T) (s : S) (u : X S W)
    (h : Trial D f (unpack m) t s u) :
    OnLabel s u ∧ (fun j => u (s,j)) ∈ m.V t s := by
  induction h with
  | @start s hs =>
    refine ⟨?_,by simpa [put] using m.init s hs⟩
    intro p ne
    by_contra bad
    exact ne (by simp [put,bad])
  | @step t s u a i _ ih =>
    obtain ⟨lab,inside⟩ := ih (Nat.le_of_succ_le ht)
    refine m.send t ht a (f a s) u ?_ (fun p ne => congrArg (f a) (lab _ ne)) i
    intro y
    by_cases e : y = s
    · subst y; exact inside
    · have z : (fun j => u (y,j)) = (0 : E W) := by
        funext j
        by_contra ne
        exact e (lab (y,j) ne)
      rw [z]
      exact Submodule.zero_mem _

theorem exact (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (pos : ∀ a, 0 < k a) (starts : D.Nonempty) (W T : ℕ) :
    (0 < W ∧ ∃ c : Channel S k W, Correct D f c T) ↔
      ∀ s, OutsideRoom.need D f k T s ≤ W := by
  rw [← QuantumDesk.exact D f k pos starts]
  constructor
  · rintro ⟨room,c,ok⟩
    exact ⟨envelope D f c room ok⟩
  · rintro ⟨m⟩
    exact ⟨m.room,unpack m,fun t ht s u h => (trials m t ht s u h).1⟩

#print axioms envelope
#print axioms trials
#print axioms exact
end KrausDesk
end
