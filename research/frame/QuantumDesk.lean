import OutsideRoom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic

/- The coordinate space of the wheel is ℂ^W. V t s is a support envelope:
   it contains the components for every earlier trial at s. Restricting to
   the span of actual components gives such envelopes by linearity. -/
noncomputable section
open Finset Module OutsideRoom
namespace QuantumDesk
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
abbrev Box (S : Type) (W : ℕ) := S × Fin W
abbrev E (W : ℕ) := Fin W → ℂ
abbrev X (S : Type) (W : ℕ) := Box S W → ℂ

def dot {A : Type} [Fintype A] (x y : A → ℂ) :=
  ∑ i, (star (x i)) * y i

def blank (W : ℕ) : E W := fun j => if j.val = 0 then 1 else 0

variable (D : Finset S) (f : I → S → S) (k : I → ℕ)
structure Model (W T : ℕ) where
  room : 0 < W
  V : ℕ → S → Submodule ℂ (E W)
  U : ∀ a, X S W →ₗ[ℂ] (Fin (k a) × Box S W → ℂ)
  iso : ∀ a u v, dot (U a u) (U a v) = dot u v
  init : ∀ x ∈ D, blank W ∈ V 0 x
  keep : ∀ t, t < T → ∀ s, V t s ≤ V (t+1) s
  -- Superpose sources for a single destination. Each ticket component
  -- has the correct label and lies in the next wheel subspace.
  send : ∀ t, t < T → ∀ a y (u : X S W),
    (∀ s, (fun j => u (s,j)) ∈ V t s) →
    (∀ p, u p ≠ 0 → f a p.1 = y) →
    ∀ i, (∀ p, U a u (i,p) ≠ 0 → p.1 = y) ∧
      (fun j => U a u (i,y,j)) ∈ V (t+1) y

variable {D f k} {W T : ℕ}

lemma inject {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (U : (A → ℂ) →ₗ[ℂ] (B → ℂ)) (h : ∀ u v, dot (U u) (U v) = dot u v) :
    Function.Injective U := by
  intro u v e
  funext i
  let b : A → ℂ := fun j => if i = j then 1 else 0
  have a := h b u
  rw [e, h] at a
  simpa [dot,b,ite_mul] using a.symm

omit [Fintype I] in
lemma arrivals (m : Model D f k W T) (t : ℕ) (ht : t < T) (a : I) (y : S) :
    ∑ x ∈ univ.filter (fun x => f a x = y), finrank ℂ (m.V t x) ≤
      finrank ℂ (m.V (t+1) y) * k a := by
  let R := univ.filter fun x => f a x = y
  let A := (x : ↥R) → ↥(m.V t x.val)
  let push : A →ₗ[ℂ] X S W := {
    toFun := fun v p => if h : p.1 ∈ R then (v ⟨_,h⟩).val p.2 else 0
    map_add' := by
      intros; funext p; by_cases h : p.1 ∈ R <;> simp [A,h]
    map_smul' := by
      intros; funext p; by_cases h : p.1 ∈ R <;> simp [A,h] }
  have part (v : A) (i : Fin (k a)) := m.send t ht a y (push v)
    (by
      intro s
      by_cases h : s ∈ R
      · simp [push,h]; exact (v ⟨s,h⟩).property
      · simp [push,h]; exact (m.V t s).zero_mem)
    (by intro p ne; by_contra bad; exact ne (by simp [push,R,bad])) i
  let g : A →ₗ[ℂ] (Fin (k a) → ↥(m.V (t+1) y)) := {
    toFun := fun v i => ⟨_,(part v i).2⟩
    map_add' := by intros; funext i; apply Subtype.ext; funext j; simp
    map_smul' := by intros; funext i; apply Subtype.ext; funext j; simp }
  have inj : Function.Injective g := by
    intro u v e
    have eq : m.U a (push u) = m.U a (push v) := by
      funext ⟨i,s,j⟩
      by_cases h : s = y
      · subst s; exact congrFun (congrArg Subtype.val (congrFun e i)) j
      · have off (w : A) : m.U a (push w) (i,s,j) = 0 := by
          by_contra ne
          exact h ((part w i).1 (s,j) ne)
        rw [off,off]
    have same := inject _ (m.iso a) eq
    funext s
    apply Subtype.ext
    funext j
    simpa [push,s.property] using congrFun same (s.val,j)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  unfold A at h
  rw [finrank_pi_fintype,finrank_pi_fintype] at h
  rw [sum_coe_sort R (fun x => finrank ℂ (m.V t x))] at h
  simpa [R, Nat.mul_comm] using h

theorem lower (m : Model D f k W T) (pos : ∀ a, 0 < k a) (t : ℕ) (ht : t ≤ T) (s : S) :
    need D f k t s ≤ finrank ℂ (m.V t s) := by
  induction t generalizing s with
  | zero =>
    rw [need]; split
    · rename_i hs
      apply finrank_pos_iff.mpr
      refine ⟨⟨⟨_,m.init s hs⟩,0,?_⟩⟩
      intro e
      have h := congrFun (congrArg Subtype.val e) (⟨0,m.room⟩ : Fin W)
      simp [blank] at h
    · exact Nat.zero_le _
  | succ t ih =>
    rw [need]
    refine max_le ((ih (by omega) s).trans (Submodule.finrank_mono (m.keep t ht s)))
      (Finset.sup_le_iff.mpr fun a _ => (divide (pos a)).mpr ?_)
    exact (sum_le_sum (fun x _ => ih (by omega) x)).trans (arrivals m t ht a s)

section Lift
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

def liftWire (e : A → B) : (A → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun u j := ∑ i, if e i = j then u i else 0
  map_add' := by
    intros; funext j; simp [ite_add_ite, ← sum_add_distrib]
  map_smul' := by
    intros; funext j; simp [mul_sum, mul_ite]

omit [Fintype B] in
lemma wire_support (e : A → B) (u : A → ℂ) (j : B)
    (h : liftWire e u j ≠ 0) : ∃ i, e i = j ∧ u i ≠ 0 := by
  by_contra! bad
  apply h
  apply sum_eq_zero
  intro i _
  split
  · exact bad i (by assumption)
  · rfl

lemma wire_dot (e : A → B) (inj : Function.Injective e) (u v : A → ℂ) :
    dot (liftWire e u) (liftWire e v) = dot u v := by
  classical
  have hit (x : A → ℂ) (i : A) : liftWire e x (e i) = x i := by
    simp [liftWire, inj.eq_iff]
  symm
  apply Fintype.sum_of_injective e inj
  · intro j hj
    have z : liftWire e u j = 0 := by
      by_contra ne
      obtain ⟨i,rfl,_⟩ := wire_support e u j ne
      exact hj ⟨i,rfl⟩
    simp [z]
  · intro i; simp [hit]
end Lift

def slots (Z : Finset (Place S)) (s : S) (W : ℕ) : Submodule ℂ (E W) where
  carrier := {v | ∀ j : Fin W, (s,j.val) ∉ Z → v j = 0}
  add_mem' := by
    intro u v hu hv j hj
    simp [hu j hj,hv j hj]
  zero_mem' := by intros j _; rfl
  smul_mem' := by
    intro c v hv j hj
    simp [hv j hj]

def place (p : Box S W) : Place S := (p.1,p.2.val)

theorem lift_model {F : I → Wire S} (h : Works D f k W T F) :
    Nonempty (Model D f k W T) := by
  have ok (a) (p : Box S W) :=
    mem_product.mp (h.inside a ((on_board (p := place p) (W := W)).mpr p.2.isLt))
  let code (a : I) (p : Box S W) : Fin (k a) × Box S W :=
    (⟨(F a (place p)).2, mem_range.mp (ok a p).2⟩,
     (F a (place p)).1.1, ⟨_, on_board.mp (ok a p).1⟩)
  have inj (a) : Function.Injective (code a) := by
    intro p q e
    have eq : F a (place p) = F a (place q) := by
      exact Prod.ext (Prod.ext (congrArg (fun u => u.2.1) e)
        (congrArg (fun u => u.2.2.val) e)) (congrArg (fun u => u.1.val) e)
    have j := h.separate a ((on_board (p := place p) (W := W)).mpr p.2.isLt)
      ((on_board (p := place q) (W := W)).mpr q.2.isLt) eq
    have first : (place p).1 = (place q).1 := congrArg Prod.fst j
    have last : (place p).2 = (place q).2 := congrArg Prod.snd j
    exact Prod.ext first (Fin.ext last)
  refine ⟨⟨h.blank,fun t s => slots (seen D F t) s W,
    fun a => liftWire (code a), fun a => wire_dot _ (inj a),?_,?_,?_⟩⟩
  · intro x hx j hj
    simp [blank]
    intro eq
    apply hj; simp [seen,hx,eq]
  · intro t _ s v hv j hj
    exact hv j (fun h' => hj (by rw [seen]; exact mem_union_left _ h'))
  intro t ht a y u hv lab i
  have loc (p : Box S W) (ne : liftWire (code a) u (i,p) ≠ 0) :
      p.1 = y ∧ place p ∈ seen D F (t+1) := by
    obtain ⟨q,e,hq⟩ := wire_support _ _ _ ne
    have reach : place q ∈ seen D F t := by
      by_contra bad
      exact hq (hv q.1 q.2 bad)
    have dest : (F a (place q)).1 = place p :=
      Prod.ext (congrArg (fun z => z.2.1) e) (congrArg (fun z => z.2.2.val) e)
    constructor
    · exact (congrArg Prod.fst dest.symm).trans ((h.correct t ht _ reach a).trans (lab q hq))
    · rw [seen]; exact mem_union_right _ (mem_biUnion.mpr
        ⟨a,mem_univ _, mem_image.mpr ⟨_,reach,dest⟩⟩)
  refine ⟨fun p ne => (loc p ne).1, ?_⟩
  intro j hj
  by_contra ne
  exact hj (loc (y,j) ne).2

theorem exact (D : Finset S) (f : I → S → S) (k : I → ℕ)
    (pos : ∀ a, 0 < k a) (starts : D.Nonempty) (W T : ℕ) :
    Nonempty (Model D f k W T) ↔ ∀ x, need D f k T x ≤ W := by
  constructor
  · rintro ⟨m⟩ s
    refine (lower m pos T le_rfl s).trans ?_
    simpa [E,finrank_pi] using (m.V T s).finrank_le
  · intro fits
    obtain ⟨F,h⟩ := (exact_room D f k pos starts W T).mpr fits
    exact lift_model h

#print axioms arrivals
#print axioms lift_model
#print axioms exact
end QuantumDesk
end
