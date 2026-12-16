import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import OutsideRoom
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Real.Archimedean

/- An integer invariant gives one finite wiring for all deadlines.
   A second proof of real-to-integer feasibility uses two multiples
   whose fractional parts fall in the same narrow boxes. -/
noncomputable section
open Finset OutsideRoom
namespace DeskForever
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ)

def Reserve (u : S → ℕ) :=
  (∀ x ∈ D, 1 ≤ u x) ∧ ∀ a y, (∑ x ∈ univ.filter (fun x => f a x = y), u x) ≤ u y * k a

def RealReserve (v : S → ℝ) :=
  (∀ x, 0 ≤ v x) ∧ (∀ x ∈ D, 1 ≤ v x) ∧
    ∀ a y, (∑ x ∈ univ.filter (fun x => f a x = y), v x) ≤ v y * k a

omit [Fintype I] in
lemma asReal {u} (h : Reserve D f k u) : RealReserve D f k (fun x => ↑(u x)) := by
  refine ⟨fun _ => by positivity,fun s hs => ?_,fun a y => ?_⟩
  · dsimp; exact_mod_cast h.1 s hs
  · dsimp; rw [← Nat.cast_sum]; exact_mod_cast h.2 a y

lemma stable {W : ℕ} (bounded : ∀ t x, need D f k t x ≤ W) :
    ∃ t, ∀ x, need D f k (t+1) x = need D f k t x := by
  let sheet (t : ℕ) (x : S) : Fin (W+1) := ⟨_,Nat.lt_succ_of_le (bounded t x)⟩
  have step (i j : ℕ) (lt : i < j) (e : sheet i = sheet j) (s : S) :
      need D f k (i+1) s = need D f k i s := by
    have eq : need D f k i s = need D f k j s := congrArg Fin.val (congrFun e s)
    exact le_antisymm ((grow D f k s lt).trans eq.ge) (grow D f k s (Nat.le_succ i))
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite sheet
  rcases ne.lt_or_gt with lt|gt
  · exact ⟨_,step i j lt e⟩
  · exact ⟨_,step j i gt e.symm⟩

theorem criterion (pos : ∀ a, 0 < k a) (starts : D.Nonempty) :
    (∃ W F, ∀ t, Works D f k W t F) ↔ ∃ u, Reserve D f k u := by
  constructor
  · rintro ⟨W,F,h⟩
    obtain ⟨t,eq⟩ := stable D f k (W := W)
      (fun t => (exact_room D f k pos starts W t).mp ⟨F,h t⟩)
    refine ⟨need D f k t,fun x hx => ?_,fun a y => ?_⟩
    · simpa [need,hx] using grow D f k x (Nat.zero_le t)
    · apply (divide (pos a)).mp
      have h' := (eq y).le
      rw [need] at h'
      exact Finset.sup_le_iff.mp (max_le_iff.mp h').2 a (mem_univ a)
  rintro ⟨u,hu⟩
  let W := univ.sup u
  have fits (t) (x) : need D f k t x ≤ u x := by
    induction t generalizing x with
    | zero =>
      rw [need]; split
      · exact hu.1 _ (by assumption)
      · omega
    | succ t ih =>
      rw [need]
      exact max_le (ih _) (Finset.sup_le_iff.mpr fun a _ =>
        (divide (pos a)).mpr ((sum_le_sum fun i _ => ih i).trans (hu.2 a x)))
  have bd (t) (x) : need D f k t x ≤ W :=
    (fits t x).trans (le_sup (f := u) (mem_univ x))
  obtain ⟨t,eq⟩ := stable D f k bd
  choose F fi fm good using fun a => button D f k pos a W t (bd (t+1))
  have stay (i) (p : Place S) (hp : p ∈ seen D F i) :
      p.2 < need D f k t p.1 := by
    induction i generalizing p with
    | zero =>
      apply lt_of_lt_of_le _ (grow D f k p.1 (Nat.zero_le t))
      rw [seen] at hp
      simp [need,(mem_product.mp hp).1,mem_singleton.mp (mem_product.mp hp).2]
    | succ i ih =>
      rw [seen] at hp
      rcases mem_union.mp hp with old|new
      · exact ih _ old
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp new
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
      obtain ⟨label,row⟩ := good a t le_rfl q (ih _ hq)
      rw [label,← eq]; exact row
  obtain ⟨x,hx⟩ := starts
  have room : 0 < W := by simpa [need,hx] using bd 0 x
  exact ⟨W,F,fun _ => ⟨room,fi,fm,fun i _ p hp a => (good a t le_rfl p (stay i p hp)).1⟩⟩

lemma nearby (v : S → ℝ) (hv : ∀ x, 0 ≤ v x) (M : ℕ) (big : 1 < M) :
    ∃ (u : S → ℕ) (q : ℝ), 1 ≤ q ∧ ∀ x,
      (M:ℝ) * (q * v x - u x) < 1 ∧ (M:ℝ) * (u x - q * v x) < 1 := by
  have mp : (1:ℝ) < M := by exact_mod_cast big
  let b (i : ℕ) x := ⌊(i:ℝ)*v x⌋₊
  let r (i : ℕ) x := (M:ℝ) * (i*v x - (b i x:ℝ))
  have nonneg (i x) : 0 ≤ r i x := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hv x))))
  have small (i x) : ⌊r i x⌋₊ < M := by
    apply (Nat.floor_lt (nonneg i x)).mpr
    have h : (i:ℝ) * v x - b i x < 1 := by
      have := Nat.lt_floor_add_one ((i:ℝ)*v x)
      unfold b; linarith
    exact (mul_lt_mul_of_pos_left h (by linarith : (0:ℝ) < M)).trans_eq (mul_one _)
  let bucket (i : ℕ) (x : S) : Fin M := ⟨_,small i x⟩
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ bucket i = bucket j := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite bucket
    rcases ne.lt_or_gt with l|g
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,g,e.symm⟩
  refine ⟨fun x => b j x - b i x, (j:ℝ)-i, ?_, ?_⟩
  · have t : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from lt)
    linarith
  intro x
  have eq : ⌊r i x⌋₊ = ⌊r j x⌋₊ := congrArg Fin.val (congrFun e x)
  have le : b i x ≤ b j x := Nat.floor_mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr lt.le) (hv x))
  rw [Nat.cast_sub le]
  have a := Nat.lt_floor_add_one (r i x)
  have c := Nat.floor_le (nonneg i x)
  rw [eq] at a c
  have d := Nat.lt_floor_add_one (r j x)
  have g := Nat.floor_le (nonneg j x)
  have left : r j x - r i x < 1 := by linarith
  have right : r i x - r j x < 1 := by linarith
  unfold r at left right
  constructor <;> linarith only [left,right]

theorem integerize (v : S → ℝ) (h : RealReserve D f k v) : ∃ u, Reserve D f k u := by
  let M := Fintype.card S + univ.sup k + 2
  have big : 1 < M := by unfold M; omega
  have mp : (1:ℝ) < M := by exact_mod_cast big
  have p : (0:ℝ) < M := by linarith
  obtain ⟨u,q,hq,close⟩ := nearby v h.1 M big
  refine ⟨u,?_,?_⟩
  · intro x hx
    by_contra! bad
    have zero : u x = 0 := by omega
    have low := (close x).1
    rw [zero,Nat.cast_zero,sub_zero] at low
    have high : 1 ≤ q*v x := one_le_mul_of_one_le_of_one_le hq (h.2.1 x hx)
    nlinarith
  intro a y
  let s := univ.filter fun x => f a x = y
  have cost : s.card + k a < M := by
    have := card_le_univ s
    have hka : k a ≤ univ.sup k := le_sup (mem_univ a)
    unfold M; omega
  have ub : (s.card:ℝ) + k a < M := by exact_mod_cast cost
  have est := sum_le_sum (s := s) (fun x _ => (close x).2.le)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_const, nsmul_eq_mul,mul_one] at est
  have rel : (∑ x ∈ s, v x) ≤ v y * k a := h.2.2 a y
  have weighted := mul_le_mul_of_nonneg_left rel (mul_nonneg p.le (by linarith : 0 ≤ q))
  have tail := mul_le_mul_of_nonneg_right (close y).1.le (Nat.cast_nonneg (k a) (α := ℝ))
  by_contra! bad
  have diff : (u y:ℝ) * k a + 1 ≤ ↑(∑ x ∈ s, u x) := by
    rw [← Nat.cast_mul, ← Nat.cast_add_one]
    exact Nat.cast_le.mpr bad
  have top := mul_le_mul_of_nonneg_left diff p.le
  linarith only [top,est,weighted,tail,ub]

theorem real_test (pos : ∀ a, 0 < k a) (starts : D.Nonempty) :
    (∃ W F, ∀ t, Works D f k W t F) ↔ ∃ v, RealReserve D f k v := by
  rw [criterion D f k pos starts]
  exact ⟨fun ⟨_,h⟩ => ⟨_,asReal D f k h⟩,fun ⟨v,h⟩ => integerize D f k v h⟩

#print axioms criterion
#print axioms integerize
#print axioms real_test
end DeskForever
end
