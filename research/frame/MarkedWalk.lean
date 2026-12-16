import DeskRate

/- The degree of the exact minimum wheel, for all lossless desks. -/
open OutsideRoom DeskRate Finset
namespace MarkedWalk
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S)

inductive Path : S → S → Prop
  | nil (x) : Path x x
  | next {x y} (p : Path x y) (a : I) : Path x (f a y)

def Mark (a : I) (x : S) := ∃ z, z ≠ x ∧ f a z = f a x ∧ Path f (f a x) z

-- Earn records at least j marks. One can also traverse any edge without counting it.
inductive Earn : ℕ → S → Prop
  | start {x} (h : x ∈ D) : Earn 0 x
  | move {j x} (h : Earn j x) (a : I) : Earn j (f a x)
  | add {j x a} (h : Earn j x) (m : Mark f a x) : Earn (j+1) (f a x)

def Cycle := ∃ x a, Earn D f 0 x ∧ Mark f a x ∧ Path f (f a x) x

abbrev r := need D f (fun _ => 1)
abbrev W := width D f (fun _ => 1)
abbrev row (a : I) (y : S) := univ.filter (fun x => f a x = y)

lemma entry (t : ℕ) (a : I) (x : S) :
    r D f t x ≤ r D f (t+1) (f a x) := by
  have h := incoming D f (fun _ => 1) (by simp) t a (f a x)
  rw [Nat.mul_one] at h
  exact (single_le_sum (f := r D f t) (fun _ _ => Nat.zero_le _) (by simp : x ∈ row f a (f a x))).trans h

lemma pair (t : ℕ) (a : I) {x z : S} (ne : z ≠ x) (eq : f a z = f a x) :
    r D f t x + r D f t z ≤ r D f (t+1) (f a x) := by
  have h := incoming D f (fun _ => 1) (by simp) t a (f a x)
  rw [Nat.mul_one, ← sum_erase_add _ _ (by simp [eq] : z ∈ row f a (f a x))] at h
  exact le_trans (Nat.add_le_add_right (single_le_sum (f := r D f t)
    (fun _ _ => Nat.zero_le _) (by simp [ne.symm] : x ∈ (row f a (f a x)).erase z)) _) h

lemma transfer {x y} (p : Path f x y) : ∃ L, ∀ t, r D f t x ≤ r D f (t+L) y := by
  induction p with
  | nil => exact ⟨0, fun _ => le_rfl⟩
  | next p a ih =>
    obtain ⟨L,h⟩ := ih
    exact ⟨L+1, fun t => (h t).trans (entry D f (t+L) a _)⟩

lemma lap {a x} (m : Mark f a x) :
    ∃ L, ∀ t, r D f t x + r D f t (f a x) ≤ r D f (t+L) (f a x) := by
  obtain ⟨z,ne,eq,p⟩ := m
  obtain ⟨L,h⟩ := transfer D f p
  exact ⟨L+1, fun t => (Nat.add_le_add (grow D f _ x (Nat.le_add_right t L))
    (h t)).trans (pair D f _ a ne eq)⟩

lemma gains {j x} (e : Earn D f j x) :
    ∃ H : ℕ, 0 < H ∧ ∀ m : ℕ, 0 < m → m^j ≤ r D f (H*m) x := by
  induction e with
  | @start x hx =>
    refine ⟨1, by decide, fun m _ => ?_⟩
    simpa [r, need, hx] using grow D f (fun _ => 1) x (Nat.zero_le (1*m))
  | @move j x e a ih =>
    obtain ⟨H,pos,h⟩ := ih
    refine ⟨H+1, by omega, fun m hm => (h m hm).trans ((entry D f _ a x).trans ?_)⟩
    apply grow
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | @add j x a e mark ih =>
    obtain ⟨H,pos,h⟩ := ih
    obtain ⟨L,hl⟩ := lap D f mark
    refine ⟨H+L, by omega, fun m hm => ?_⟩
    have loop (i : ℕ) : m^j * i ≤ r D f (H*m + L*i) (f a x) := by
      induction i with
      | zero => simp
      | succ i hi =>
        rw [Nat.mul_succ, Nat.add_comm (_ * i), Nat.mul_succ, ← Nat.add_assoc]
        exact (Nat.add_le_add ((h m hm).trans (grow D f _ x (Nat.le_add_right _ _))) hi).trans (hl _)
    rw [pow_succ, Nat.add_mul]
    exact loop m


lemma doubles (cycle : Cycle D f) :
    ∃ H L : ℕ, 0 < L ∧ ∀ i : ℕ, 2^i ≤ W D f (H + L*i) := by
  obtain ⟨x,a,e,⟨z,ne,eq,p⟩,q⟩ := cycle
  obtain ⟨H,_,h⟩ := gains D f (e.move a)
  obtain ⟨J,hj⟩ := transfer D f p
  obtain ⟨K,hk⟩ := transfer D f q
  let L := J+K+1
  have loop (i : ℕ) : 2^i ≤ r D f (H + L*i) (f a x) := by
    induction i with
    | zero => simpa using h 1 (by decide)
    | succ i hi =>
      rw [pow_succ, Nat.mul_two, Nat.mul_succ, ← Nat.add_assoc]
      let t := H+L*i
      have hx := (hi.trans (hk t)).trans (grow D f _ x (show t+K ≤ t+(J+K) by omega))
      have hz := (hi.trans (hj t)).trans (grow D f _ z (show t+J ≤ t+(J+K) by omega))
      exact (Nat.add_le_add hx hz).trans (pair D f _ a ne eq)
  exact ⟨H,L,Nat.succ_pos _,fun i => (loop i).trans (leWidth D f _ _ _)⟩

open scoped Classical in
noncomputable def down (x : S) := univ.filter (Path f x)
noncomputable def score (x : S) := Fintype.card S - (down f x).card
open scoped Classical in
noncomputable def grade (x : S) :=
  Nat.findGreatest (fun j => Earn D f j x) (Fintype.card S)

omit [Fintype S] [DecidableEq S] [Fintype I] in
lemma follow {x y z} (p : Path f x y) (q : Path f y z) : Path f x z := by
  induction q with
  | nil => exact p
  | next _ a ih => exact ih.next a

omit [Fintype I] [DecidableEq S] in
lemma subset {x y} (p : Path f x y) : down f y ⊆ down f x := by
  intro z hz
  simp [down] at hz ⊢
  exact follow f p hz

omit [Fintype I] [DecidableEq S] in
lemma scores {x y} (p : Path f x y) : score f x ≤ score f y := by
  exact Nat.sub_le_sub_left (card_le_card (subset f p)) _

omit [Fintype I] [DecidableEq S] in
lemma strict {x y} (p : Path f x y) (q : ¬Path f y x) : score f x < score f y := by
  have ss : down f y ⊂ down f x := by
    refine ⟨subset f p, fun h => q ?_⟩
    have h' := h (show x ∈ down f x by simp [down, Path.nil])
    simpa [down] using h'
  have := card_lt_card ss
  have := card_le_univ (down f x)
  unfold score
  omega

omit [Fintype S] [DecidableEq S] [Fintype I] in
lemma reachable {j x} (e : Earn D f j x) : Earn D f 0 x := by
  induction e with
  | start h => exact .start h
  | move _ a ih => exact ih.move a
  | @add _ _ a _ _ ih => exact ih.move a

omit [Fintype I] [DecidableEq S] in
lemma limit (nc : ¬Cycle D f) {j x} (e : Earn D f j x) : j ≤ score f x := by
  induction e with
  | start => exact Nat.zero_le _
  | move _ a ih => exact ih.trans (scores f ((Path.nil _).next a))
  | @add j x a e m ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (strict f ((Path.nil _).next a)
      (fun q => nc ⟨x,a,reachable D f e,m,q⟩)))

omit [Fintype I] [DecidableEq S] in
lemma grade_le {x} (e : Earn D f 0 x) : Earn D f (grade D f x) x := by
  classical
  exact Nat.findGreatest_spec (P := fun j => Earn D f j x) (Nat.zero_le _) e

omit [Fintype I] [DecidableEq S] in
lemma le_grade (nc : ¬Cycle D f) {j x} (e : Earn D f j x) : j ≤ grade D f x := by
  classical
  exact Nat.le_findGreatest (P := fun j => Earn D f j x)
    ((limit D f nc e).trans (Nat.sub_le _ _)) e

lemma access (t : ℕ) (x : S) (h : 0 < r D f t x) : Earn D f 0 x := by
  classical
  induction t generalizing x with
  | zero =>
    by_cases hx : x ∈ D
    · exact .start hx
    · simp [r,need,hx] at h
  | succ t ih =>
    by_contra no
    apply Nat.not_le_of_lt h
    simp only [r, need, Nat.add_sub_cancel, Nat.div_one, max_le_iff]
    constructor
    · exact le_of_not_gt (fun h => no (ih x h))
    apply Finset.sup_le
    intro a _
    apply le_of_eq
    apply sum_eq_zero
    intro z hz
    have eq := (mem_filter.mp hz).2
    exact Nat.eq_zero_of_not_pos (fun hz' => no (eq ▸ (ih z hz').move a))


local notation "B" => Fintype.card S

lemma group_bound (pos : 0 < B) (t : ℕ)
    (ih : ∀ x, r D f t x ≤ B ^ score f x * (t+1) ^ grade D f x)
    (s : Finset S) (p d : ℕ)
    (below : ∀ x ∈ s, 0 < r D f t x → score f x < p ∧ grade D f x ≤ d) :
    ∑ x ∈ s, r D f t x ≤ B^p * (t+1)^d := by
  by_cases hp : p = 0
  · subst p
    rw [sum_eq_zero (fun x hx => Nat.eq_zero_of_not_pos (fun h => Nat.not_lt_zero _ (below x hx h).1))]
    exact Nat.zero_le _
  calc
    _ ≤ ∑ _x ∈ s, B^(p-1) * (t+1)^d := by
      apply sum_le_sum
      intro x hx
      by_cases h : 0 < r D f t x
      · obtain ⟨hs,hg⟩ := below x hx h
        exact (ih x).trans (Nat.mul_le_mul (Nat.pow_le_pow_right pos (by omega))
          (Nat.pow_le_pow_right (by omega) hg))
      · omega
    _ ≤ B * (B^(p-1) * (t+1)^d) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_univ s)
    _ ≤ B^p * (t+1)^d := by
      rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]

lemma step_pow (t g : ℕ) (hg : g ≠ 0) :
    (t+1)^g + (t+1)^(g-1) ≤ (t+2)^g := by
  cases g with
  | zero => contradiction
  | succ g =>
    rw [pow_succ, Nat.add_sub_cancel, ← Nat.mul_succ, pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

lemma upper (nc : ¬ Cycle D f) (pos : 0 < B) (t : ℕ) (y : S) :
    r D f t y ≤ B ^ score f y * (t+1) ^ grade D f y := by
  classical
  induction t generalizing y with
  | zero =>
    simp only [r,need,zero_add,one_pow,mul_one]
    split
    · exact Nat.one_le_pow _ _ pos
    · exact Nat.zero_le _
  | succ t ih =>
    have old := (ih y).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show t+1 ≤ t+2 by omega) (grade D f y)))
    simp only [r, need, Nat.add_sub_cancel, Nat.div_one, max_le_iff]
    refine ⟨old, Finset.sup_le ?_⟩
    intro a _
    by_cases internal : ∃ z ∈ row f a y, Path f y z
    · obtain ⟨z,hz,back⟩ := internal
      have eq := (mem_filter.mp hz).2
      subst y
      rw [← sum_erase_add _ _ hz]
      have keep : r D f t z ≤ B ^ score f (f a z) * (t+1) ^ grade D f (f a z) := by
        by_cases h : 0 < r D f t z
        · exact (ih z).trans (Nat.mul_le_mul
            (Nat.pow_le_pow_right pos (scores f ((Path.nil z).next a)))
            (Nat.pow_le_pow_right (by omega)
              (le_grade D f nc ((grade_le D f (access D f t z h)).move a))))
        · omega
      have other (x) (hx : x ∈ (row f a (f a z)).erase z) (h : 0 < r D f t x) :
          score f x < score f (f a z) ∧ grade D f x < grade D f (f a z) := by
        obtain ⟨ne,mem⟩ := mem_erase.mp hx
        have eq := (mem_filter.mp mem).2
        have m : Mark f a x := ⟨z,ne.symm,eq.symm,eq.symm ▸ back⟩
        have e := access D f t x h
        rw [← eq]
        exact ⟨strict f ((Path.nil _).next a) (fun q => nc ⟨x,a,e,m,q⟩),
          le_grade D f nc ((grade_le D f e).add m)⟩
      by_cases zero : grade D f (f a z) = 0
      · rw [sum_eq_zero (fun x hx => Nat.eq_zero_of_not_pos
            (fun h => by have := (other x hx h).2; omega)), zero_add]
        exact keep.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have rest := group_bound D f pos t ih ((row f a (f a z)).erase z) (score f (f a z))
        (grade D f (f a z)-1) (fun x hx h => by obtain ⟨u,v⟩ := other x hx h; exact ⟨u,by omega⟩)
      rw [Nat.add_comm]
      apply (Nat.add_le_add keep rest).trans
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (step_pow _ _ zero)
    · apply le_trans (group_bound D f pos t ih (row f a y) (score f y) (grade D f y) ?_)
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      intro x hx h
      have eq := (mem_filter.mp hx).2
      have no : ¬Path f y x := fun p => internal ⟨x,hx,p⟩
      subst y
      exact ⟨strict f ((Path.nil x).next a) no,
        le_grade D f nc ((grade_le D f (access D f t x h)).move a)⟩


lemma lower {j x} (e : Earn D f j x) :
    ∃ H : ℕ, 0 < H ∧ ∀ t ≥ H, (t+1)^j ≤ (2*H)^j * W D f t := by
  obtain ⟨H,pos,h⟩ := gains D f e
  refine ⟨H,pos,fun t ht => ?_⟩
  have hm : 0 < t/H := Nat.div_pos ht pos
  have b : t+1 ≤ (2*H)*(t/H) := by
    have l := Nat.lt_mul_div_succ t pos
    have u := Nat.mul_le_mul_left H (show t/H+1 ≤ 2*(t/H) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm H 2] at u
    exact l.trans_le u
  have v := (h _ hm).trans ((grow D f _ x (Nat.mul_div_le t H)).trans (leWidth D f _ _ _))
  apply (Nat.pow_le_pow_left b j).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ v

theorem polynomial (start : D.Nonempty) (nc : ¬Cycle D f) :
    ∃ d : ℕ, (∃ x, Earn D f d x) ∧ (∀ j x, Earn D f j x → j ≤ d) ∧
      (∀ t, W D f t ≤ B^B * (t+1)^d) ∧
      ∃ H : ℕ, 0 < H ∧ ∀ t ≥ H, (t+1)^d ≤ (2*H)^d * W D f t := by
  classical
  obtain ⟨x,hx⟩ := start
  have pos : 0 < B := Fintype.card_pos_iff.mpr ⟨x⟩
  let P (j : ℕ) := ∃ y, Earn D f j y
  let d := Nat.findGreatest P B
  have e : P d := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from ⟨x,.start hx⟩)
  have mx (j y) (h : Earn D f j y) : j ≤ d :=
    Nat.le_findGreatest ((limit D f nc h).trans (Nat.sub_le _ _)) (show P j from ⟨y,h⟩)
  obtain ⟨z,hz⟩ := e
  refine ⟨d,⟨z,hz⟩,mx,fun t => ?_,lower D f hz⟩
  apply Finset.sup_le
  intro y _
  by_cases hy : 0 < r D f t y
  · exact (upper D f nc pos t y).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right pos (Nat.sub_le _ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (mx _ _ (grade_le D f (access D f t y hy)))))
  · exact (le_of_not_gt hy).trans (Nat.zero_le _)

lemma ceiling (start : D.Nonempty) (t : ℕ) : W D f t ≤ B^t := by
  obtain ⟨x,_⟩ := start
  have pos : 0 < B := Fintype.card_pos_iff.mpr ⟨x⟩
  induction t with
  | zero =>
    apply Finset.sup_le
    intro y _
    simp [need]; split <;> decide
  | succ t ih =>
    apply Finset.sup_le
    intro y _
    rw [pow_succ',need]
    refine max_le ((leWidth D f _ _ y).trans (ih.trans (Nat.le_mul_of_pos_left _ pos))) ?_
    apply Finset.sup_le
    intro a _
    simp only [Nat.add_sub_cancel,Nat.div_one]
    apply (sum_le_sum (s := row f a y) (fun z _ => (leWidth D f _ t z).trans ih)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem classification (start : D.Nonempty) :
    (∀ w t, (∃ F, Works D f (fun _ => 1) w t F) ↔ W D f t ≤ w) ∧
    (∀ t, W D f t ≤ B^t) ∧
    ((Cycle D f ∧ ∃ H L : ℕ, 0 < L ∧ ∀ i : ℕ, 2^i ≤ W D f (H + L*i)) ∨
     (¬Cycle D f ∧ ∃ d : ℕ, (∃ x, Earn D f d x) ∧ (∀ j x, Earn D f j x → j ≤ d) ∧
        (∀ t, W D f t ≤ B^B * (t+1)^d) ∧
        ∃ H : ℕ, 0 < H ∧ ∀ t ≥ H, (t+1)^d ≤ (2*H)^d * W D f t)) := by
  refine ⟨fun w t => ?_,ceiling D f start,?_⟩
  · rw [exact_room D f _ (by simp) start]
    exact ⟨fun h => Finset.sup_le (fun x _ => h x), fun h x => (leWidth D f _ _ x).trans h⟩
  by_cases c : Cycle D f
  · exact Or.inl ⟨c,doubles D f c⟩
  exact Or.inr ⟨c,polynomial D f start c⟩

#print axioms MarkedWalk.doubles
#print axioms MarkedWalk.upper
#print axioms MarkedWalk.polynomial
#print axioms MarkedWalk.classification
end MarkedWalk
