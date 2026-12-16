import OutsideRoom
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/- A distribution is given by its positive support. Specify an output law and
   one conditional law per possible output. This is exactly the factorization
   of an input law through a deterministic button. -/
noncomputable section
open OutsideRoom Finset Real
namespace DeskLoss

structure Law {A : Type} (s : Finset A) where
  support : Finset A
  inside : support ⊆ s
  p : A → ℝ
  pos : ∀ x ∈ support, 0 < p x
  total : ∑ x ∈ support, p x = 1

variable {A : Type} {s : Finset A}

def entropy (d : Law s) := (∑ x ∈ d.support, -d.p x * log (d.p x)) / log 2
def bits (k : ℕ) := log k / log 2

lemma bound (d : Law s) {k : ℕ} (hk : 0 < k) (size : s.card ≤ k) :
    entropy d ≤ bits k := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have each (x) (hx : x ∈ d.support) :
      -d.p x * log (d.p x) ≤ d.p x * log k + (1 / k - d.p x) := by
    have hp := d.pos x hx
    have h := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (inv_pos.mpr (mul_pos kp hp))) hp.le
    rw [log_inv, log_mul kp.ne' hp.ne', sub_mul, mul_inv_rev, mul_comm (d.p x)⁻¹, mul_assoc,
        inv_mul_cancel₀ hp.ne', mul_one, one_mul, ← one_div] at h
    linarith
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, d.total]
  have le : (d.support.card : ℝ) ≤ k :=
    by exact_mod_cast (card_le_card d.inside).trans size
  rw [← mul_div_assoc, mul_one]
  linarith [(div_le_one kp).mpr le]

def uniform (s : Finset A) (h : 0 < s.card) : Law s where
  support := s
  inside := Subset.rfl
  p := fun _ => (s.card : ℝ)⁻¹
  pos := by intros; positivity
  total := by simp [mul_inv_cancel₀ (show (s.card : ℝ) ≠ 0 by positivity)]

lemma sharp (h : 0 < s.card) : entropy (uniform s h) = bits s.card := by
  have pos : 0 < (s.card : ℝ) := by positivity
  simp [entropy, uniform, bits, nsmul_eq_mul, log_inv, ← mul_assoc, mul_inv_cancel₀ pos.ne']

variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (T W : ℕ) (F : I → Wire S)

-- The unused .2 of the raw wiring is ignored. Only .1 ever feeds back.
structure Faithful : Prop where
  inside : ∀ a p, p ∈ board S W → (F a p).1 ∈ board S W
  correct : ∀ t < T, ∀ p ∈ seen D F t, ∀ a, (F a p).1.1 = f a p.1

def fiber (a : I) (z : Place S) :=
  (seen D F (T-1)).filter fun p => (F a p).1 = z

def Fits (k : ℕ) := 0 < k ∧ ∀ x, need D f (fun _ => k) T x ≤ W

def Hat (a : I) (v : ℝ) := 0 < T ∧ ∃ q : Law (board S W),
    ∃ h : Place S → ℝ, (∀ z ∈ q.support, ∃ p : Law (fiber D T F a z), h z = entropy p) ∧
    v = ∑ z ∈ q.support, q.p z * h z

variable {D f T W F}

lemma reachBoard (h : Faithful D f T W F) (room : 0 < W) (t : ℕ) :
    seen D F t ⊆ board S W := by
  induction t with
  | zero => intro p hp; simpa [on_board, mem_singleton.mp (mem_product.mp hp).2] using room
  | succ t ih =>
    intro p hp; rw [seen] at hp
    rcases mem_union.mp hp with a|b
    · exact ih a
    obtain ⟨i,_,u⟩ := mem_biUnion.mp b
    obtain ⟨q,qh,rfl⟩ := mem_image.mp u
    exact h.inside i q (ih qh)

omit [Fintype S] in
lemma later (D : Finset S) (F : I → Wire S) : Monotone (seen D F) := by
  apply monotone_nat_of_le_succ
  intro t; rw [seen]; exact subset_union_left

lemma cap (h : Faithful D f T W F) (room : 0 < W) (k : ℕ)
    (hk : 0 < k) (lim : ∀ a z, (fiber D T F a z).card ≤ k) : Fits D f T W k := by
  have aux (t : ℕ) (ht : t ≤ T) (y : S) :
      need D f (fun _ => k) t y ≤ (row (seen D F t) y).card := by
    induction t generalizing y with
    | zero =>
      rw [need]; split
      · rename_i hy
        exact card_pos.mpr ⟨0,(in_row (p := (y,0))).mpr (mem_product.mpr ⟨hy,mem_singleton_self _⟩)⟩
      · omega
    | succ t ih =>
      let U := row (seen D F t)
      let V := row (seen D F (t+1)) y
      rw [need]
      refine max_le ((ih (by omega) y).trans (card_le_card ?_))
        (Finset.sup_le_iff.mpr fun a _ => (divide hk).mpr ?_)
      · intro i hi
        exact (in_row (p := (y,i))).mpr (later D F (Nat.le_succ t)
          ((in_row (p := (y,i))).mp hi))
      let dest := ({y} : Finset S) ×ˢ V
      have part (p) (hp : p ∈ pile (f a) y U) : p ∈ seen D F t :=
        in_row.mp (in_pile.mp hp).2
      have maps : Set.MapsTo (fun p => (F a p).1) ↑(pile (f a) y U) ↑dest := by
        intro p hp
        have old := part p hp
        have eq := (h.correct t ht p old a).trans (in_pile.mp hp).1
        have new : (F a p).1 ∈ seen D F (t+1) := by
          rw [seen]
          exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_image_of_mem _ old⟩)
        refine mem_product.mpr ⟨mem_singleton.mpr eq, ?_⟩
        unfold V; rw [← eq]; exact in_row.mpr new
      calc
        _ ≤ ∑ x ∈ univ.filter (fun x => f a x = y), (U x).card :=
          sum_le_sum fun x _ => ih (by omega) x
        _ = _ := (count (f a) y U).symm
        _ = _ := card_eq_sum_card_fiberwise maps
        _ ≤ ∑ _z ∈ dest, k := by
          apply sum_le_sum; intro z _
          refine (card_le_card ?_).trans (lim a z)
          exact filter_subset_filter _ (fun p hp => later D F (by omega : t ≤ T-1) (part p hp))
        _ = _ := by simp [dest,V]
  refine ⟨hk,fun x => (aux T le_rfl x).trans ?_⟩
  rw [← card_range W]
  apply card_le_card
  intro i hi
  exact mem_range.mpr (on_board.mp (reachBoard h room T ((in_row (p := (x,i))).mp hi)))

lemma possible (D : Finset S) (f : I → S → S) (T W : ℕ) (room : 0 < W) :
    ∃ k, Fits D f T W k := by
  let k := Fintype.card S + 1
  have pos : 0 < k := Nat.succ_pos _
  have small (t : ℕ) (s : S) : need D f (fun _ => k) t s ≤ 1 := by
    induction t generalizing s with
    | zero => rw [need];split <;> omega
    | succ t ih =>
      rw [need]
      refine max_le (ih s) (Finset.sup_le_iff.mpr fun a _ => (divide pos).mpr ?_)
      refine (sum_le_sum (fun x _ => ih x)).trans ?_
      simp only [sum_const, smul_eq_mul, mul_one, one_mul]
      exact (card_le_univ _).trans (Nat.le_succ _)
  exact ⟨k,pos,fun x => (small T x).trans room⟩

lemma attainable (K : ℕ) (start : D.Nonempty) (fit : Fits D f T W K) :
    ∃ F, Faithful D f T W F ∧ ∀ a v, Hat D T W F a v → v ≤ bits K := by
  obtain ⟨F,h⟩ := (exact_room D f (fun _ => K) (fun _ => fit.1) start W T).mpr fit.2
  refine ⟨F,⟨fun a p hp => (mem_product.mp (h.inside a hp)).1,h.correct⟩,?_⟩
  rintro a v ⟨_,q,b,cond,rfl⟩
  have count (z) : (fiber D T F a z).card ≤ K := by
    rw [← card_range K]
    apply card_le_card_of_injOn (fun p => (F a p).2)
    · exact fun p hp => (mem_product.mp
        (h.inside a (stay D f _ h _ (mem_filter.mp hp).1))).2
    intro p hp u hu eq
    exact h.separate a (stay D f _ h _ (mem_filter.mp hp).1)
      (stay D f _ h _ (mem_filter.mp hu).1)
      (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hu).2.symm) eq)
  calc
    _ ≤ ∑ z ∈ q.support, q.p z * bits K := by
      apply sum_le_sum
      intro z hz
      obtain ⟨p,eq⟩ := cond z hz
      exact mul_le_mul_of_nonneg_left (eq ▸ bound p fit.1 (count z)) (q.pos z hz).le
    _ = _ := by rw [← sum_mul,q.total,one_mul]

theorem minimax [Nonempty I] (D : Finset S) (f : I → S → S) (T W : ℕ)
    (start : D.Nonempty) (press : 0 < T) (room : 0 < W) :
    ∃ K, IsLeast {k | Fits D f T W k} K ∧
      (∃ F, Faithful D f T W F ∧ ∀ a v, Hat D T W F a v → v ≤ bits K) ∧
      ∀ F, Faithful D f T W F → ∃ a v, Hat D T W F a v ∧ bits K ≤ v := by
  classical
  have ex := possible D f T W room
  let K := Nat.find ex
  have fits : Fits D f T W K := Nat.find_spec ex
  have least : ∀ k, Fits D f T W k → K ≤ k := fun _ ok => Nat.find_min' ex ok
  refine ⟨K,⟨fits,fun k => least k⟩,attainable K start fits,?_⟩
  intro F h
  have hit : ∃ a z, K ≤ (fiber D T F a z).card := by
    by_contra! all
    obtain ⟨a⟩ := ‹Nonempty I›
    obtain ⟨x,hx⟩ := start
    have old : (x,0) ∈ seen D F (T-1) :=
      later D F (Nat.zero_le _) (by simp [seen,hx])
    have p : 0 < (fiber D T F a (F a (x,0)).1).card :=
      card_pos.mpr ⟨_,mem_filter.mpr ⟨old,rfl⟩⟩
    have big : 1 < K := lt_of_le_of_lt p (all a _)
    have absurd := least (K-1) (cap h room (K-1) (by omega)
      (fun i z => Nat.le_sub_one_of_lt (all i z)))
    omega
  obtain ⟨a,z,count⟩ := hit
  have hp := fits.1.trans_le count
  obtain ⟨p,mem⟩ := card_pos.mp hp
  have hz : z ∈ board S W := (mem_filter.mp mem).2 ▸
    h.inside a p (reachBoard h room _ (mem_filter.mp mem).1)
  let q : Law (board S W) := {
    support := {z}, inside := singleton_subset_iff.mpr hz, p := fun _ => 1,
    pos := by simp, total := by simp }
  refine ⟨a,bits (fiber D T F a z).card,⟨press,q,fun _ => bits (fiber D T F a z).card,?_,?_⟩,?_⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact ⟨uniform _ hp,(sharp hp).symm⟩
  · simp [q]
  · exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast fits.1)
      (by exact_mod_cast count)) (log_pos (by norm_num : (1:ℝ) < 2)).le

#print axioms bound
#print axioms cap
#print axioms minimax
end DeskLoss
end
