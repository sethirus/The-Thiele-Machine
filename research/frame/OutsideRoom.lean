import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- Each instruction is fixed through the deadline. The ticket is forgotten
   after the press. Only the pair of pointer and setting persists. -/
open Finset
namespace OutsideRoom
noncomputable section

section Wiring
variable {A B : Type} [DecidableEq A] [DecidableEq B]

-- Preserve every old wire when a row grows.
lemma extend (s t : Finset A) (v : Finset B) (f : A → B)
    (h : s ⊆ t) (size : t.card ≤ v.card)
    (inj : Set.InjOn f ↑s) (fits : Set.MapsTo f ↑s ↑v) :
    ∃ g : A → B, Set.InjOn g ↑t ∧ Set.MapsTo g ↑t ↑v ∧ ∀ x ∈ s, g x = f x := by
  have sub : s.image f ⊆ v := image_subset_iff.mpr fits
  have cap : Fintype.card ↥(t \ s) ≤ Fintype.card ↥(v \ s.image f) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset h,
        card_sdiff_of_subset sub, card_image_of_injOn inj]
    exact Nat.sub_le_sub_right size _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  let g (x : A) := if h : x ∈ t \ s then (e ⟨x,h⟩).val else f x
  have same (x) (hx : x ∈ s) : g x = f x := by simp [g, hx]
  have away (x) (hx : x ∈ t \ s) : g x ∈ v \ s.image f := by
    simp only [g, dif_pos hx]
    exact (e ⟨x,hx⟩).property
  refine ⟨g, ?_, ?_, same⟩
  · intro x hx y hy eq
    by_cases a : x ∈ s
    · rw [same x a] at eq
      by_cases b : y ∈ s
      · rw [same y b] at eq
        exact inj a b eq
      exact False.elim ((mem_sdiff.mp (away y (mem_sdiff.mpr ⟨hy,b⟩))).2
        (eq ▸ mem_image_of_mem f a))
    · have x' := mem_sdiff.mpr (show x ∈ t ∧ x ∉ s from ⟨hx,a⟩)
      by_cases b : y ∈ s
      · rw [same y b] at eq
        exact False.elim ((mem_sdiff.mp (away x x')).2 (eq.symm ▸ mem_image_of_mem f b))
      have y' : y ∈ t \ s := mem_sdiff.mpr ⟨hy,b⟩
      simp only [g, dif_pos x', dif_pos y'] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  · intro x hx
    by_cases a : x ∈ s
    · rw [same x a]; exact fits a
    exact (mem_sdiff.mp (away x (mem_sdiff.mpr ⟨hx,a⟩))).1

lemma nested [Inhabited B] (d : ℕ → Finset A) (v : ℕ → Finset B)
    (hd : Monotone d) (hv : Monotone v) (sz : ∀ t, (d t).card ≤ (v t).card) (T : ℕ) :
    ∃ f : A → B, Set.InjOn f ↑(d T) ∧ ∀ t ≤ T, Set.MapsTo f ↑(d t) ↑(v t) := by
  induction T with
  | zero =>
    obtain ⟨g,i,m,_⟩ := extend ∅ (d 0) (v 0) (fun _ => default)
      (empty_subset _) (sz 0) (by simp) (by simp [Set.MapsTo])
    exact ⟨g,i,fun t ht => by obtain rfl := Nat.eq_zero_of_le_zero ht; exact m⟩
  | succ T ih =>
    obtain ⟨f,i,m⟩ := ih
    obtain ⟨g,j,n,k⟩ := extend (d T) (d (T+1)) (v (T+1)) f (hd (by omega))
      (sz _) i (fun _ hx => hv (Nat.le_succ T) (m T le_rfl hx))
    refine ⟨g,j,fun t ht => ?_⟩
    rcases Nat.eq_or_lt_of_le ht with rfl|lt
    · exact n
    · intro x hx
      have le : t ≤ T := by omega
      rw [k x (hd le hx)]
      exact m t le hx
end Wiring

variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
abbrev Place (S : Type) := S × ℕ
abbrev Wire (S : Type) := Place S → Place S × ℕ

def pile (f : S → S) (y : S) (U : S → Finset ℕ) : Finset (Place S) :=
  (univ.filter fun x => f x = y).biUnion fun x => ({x} : Finset S) ×ˢ U x

@[simp] lemma in_pile {f : S → S} {y : S} {U : S → Finset ℕ} {p : Place S} :
    p ∈ pile f y U ↔ f p.1 = y ∧ p.2 ∈ U p.1 := by
  rcases p with ⟨x,i⟩; simp [pile]

lemma count (f : S → S) (y : S) (U : S → Finset ℕ) :
    (pile f y U).card = ∑ x ∈ univ.filter (fun x => f x = y), (U x).card := by
  unfold pile
  rw [card_biUnion]
  · simp
  intro x _ z _ ne
  apply disjoint_left.mpr
  intro p a b
  exact ne ((mem_singleton.mp (mem_product.mp a).1).symm.trans
            (mem_singleton.mp (mem_product.mp b).1))

def sockets (y : S) (r k : ℕ) : Finset (Place S × ℕ) :=
  (({y} : Finset S) ×ˢ range r) ×ˢ range k
omit [Fintype S] [DecidableEq S] in
@[simp] lemma in_socket {y : S} {r k : ℕ} {q : Place S × ℕ} :
    q ∈ sockets y r k ↔ q.1.1 = y ∧ q.1.2 < r ∧ q.2 < k := by
  simp only [sockets, mem_product, mem_singleton, mem_range, and_assoc]

variable (D : Finset S) (f : I → S → S) (k : I → ℕ)
def need : ℕ → S → ℕ
  | 0, x => if x ∈ D then 1 else 0
  | t+1, y => max (need t y) (univ.sup fun a =>
      ((∑ x ∈ univ.filter (fun x => f a x = y), need t x) + k a - 1) / k a)

lemma grow (x : S) : Monotone (fun t => need D f k t x) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [need]
  exact le_max_left _ _

lemma divide {n d q : ℕ} (pos : 0 < d) :
    (n + d - 1) / d ≤ q ↔ n ≤ q*d := by
  rw [Nat.div_le_iff_le_mul pos]; omega

def seen (F : I → Wire S) : ℕ → Finset (Place S)
  | 0 => D ×ˢ {0}
  | t+1 => seen F t ∪ univ.biUnion (fun a => (seen F t).image fun p => (F a p).1)

def board (S : Type) [Fintype S] (W : ℕ) : Finset (Place S) := univ ×ˢ range W
omit [DecidableEq S] in
@[simp] lemma on_board {W : ℕ} {p : Place S} : p ∈ board S W ↔ p.2 < W := by
  simp [board]

structure Works (W T : ℕ) (F : I → Wire S) : Prop where
  blank : 0 < W
  separate : ∀ a, Set.InjOn (F a) ↑(board S W)
  inside : ∀ a, Set.MapsTo (F a) ↑(board S W) ↑(board S W ×ˢ range (k a))
  correct : ∀ t < T, ∀ p ∈ seen D F t, ∀ a, (F a p).1.1 = f a p.1

lemma stay {W T : ℕ} {F : I → Wire S} (h : Works D f k W T F) (t : ℕ) :
    seen D F t ⊆ board S W := by
  induction t with
  | zero => intro p hp; simpa [on_board, mem_singleton.mp (mem_product.mp hp).2] using h.blank
  | succ t ih =>
    intro p hp
    rw [seen] at hp
    rcases mem_union.mp hp with a|b
    · exact ih a
    obtain ⟨i,_,u⟩ := mem_biUnion.mp b
    obtain ⟨q,qh,rfl⟩ := mem_image.mp u
    exact (mem_product.mp (h.inside i (ih qh))).1

def row (s : Finset (Place S)) (x : S) := s.image Prod.snd |>.filter fun i => (x,i) ∈ s
omit [Fintype S] in
@[simp] lemma in_row {s : Finset (Place S)} {p : Place S} :
    p.2 ∈ row s p.1 ↔ p ∈ s := by
  simp only [row, mem_filter, Prod.mk.eta]
  exact and_iff_right_of_imp (fun hp => mem_image_of_mem _ hp)

theorem lower (pos : ∀ a, 0 < k a) {W T : ℕ} {F : I → Wire S}
    (h : Works D f k W T F) (t : ℕ) (ht : t ≤ T) (y : S) :
    need D f k t y ≤ (row (seen D F t) y).card := by
  induction t generalizing y with
  | zero =>
    rw [need]; split
    · rename_i hy
      apply card_pos.mpr
      exact ⟨0, (in_row (p := (y,0))).mpr (mem_product.mpr ⟨hy,mem_singleton_self _⟩)⟩
    · omega
  | succ t ih =>
    have le : t < T := ht
    rw [need]
    refine max_le ((ih le.le y).trans (card_le_card ?_)) (Finset.sup_le_iff.mpr fun a _ => ?_)
    · intro i hi
      apply (in_row (p := (y,i))).mpr
      rw [seen]
      exact mem_union_left _ ((in_row (p := (y,i))).mp hi)
    · apply (divide (pos a)).mpr
      let U := row (seen D F t)
      let V := row (seen D F (t+1)) y
      have part (p) (hp : p ∈ pile (f a) y U) : p ∈ seen D F t :=
        in_row.mp (in_pile.mp hp).2
      let dest := (({y} : Finset S) ×ˢ V) ×ˢ range (k a)
      have maps : Set.MapsTo (F a) ↑(pile (f a) y U) ↑dest := by
        intro p hp
        have old := part p hp
        have eq := (h.correct t le p old a).trans (in_pile.mp hp).1
        have new : (F a p).1 ∈ seen D F (t+1) := by
          rw [seen]
          exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_image_of_mem _ old⟩)
        refine mem_product.mpr ⟨mem_product.mpr ⟨mem_singleton.mpr eq, ?_⟩,
          (mem_product.mp (h.inside a (stay D f k h t old))).2⟩
        unfold V; rw [← eq]; exact in_row.mpr new
      have inj : Set.InjOn (F a) ↑(pile (f a) y U) :=
        (h.separate a).mono (fun p hp => stay D f k h t (part p hp))
      calc
        _ ≤ ∑ x ∈ univ.filter (fun x => f a x = y), (U x).card :=
          Finset.sum_le_sum fun x _ => ih le.le x
        _ = _ := (count (f a) y U).symm
        _ ≤ dest.card := card_le_card_of_injOn (F a) maps inj
        _ = _ := by simp [dest,V]

def reserved (t : ℕ) (x : S) := range (need D f k t x)
def inputs (a : I) (t : ℕ) (y : S) := pile (f a) y (reserved D f k t)

lemma wire_row (pos : ∀ a, 0 < k a) (a : I) (T : ℕ) (y : S) :
    ∃ g : Wire S, Set.InjOn g ↑(inputs D f k a T y) ∧
      ∀ t ≤ T, Set.MapsTo g ↑(inputs D f k a t y) ↑(sockets y (need D f k (t+1) y) (k a)) := by
  letI : Inhabited S := ⟨y⟩
  apply nested (fun t => inputs D f k a t y) (fun t => sockets y (need D f k (t+1) y) (k a))
  · intro i j ij p hp
    simp only [inputs,in_pile,reserved,mem_range] at hp ⊢
    exact ⟨hp.1, hp.2.trans_le (grow D f k _ ij)⟩
  · intro i j ij p hp
    rw [in_socket] at hp ⊢
    exact ⟨hp.1,hp.2.1.trans_le (grow D f k _ (Nat.succ_le_succ ij)),hp.2.2⟩
  · intro t
    simp only [inputs,count,reserved,sockets,card_product,card_singleton,one_mul,card_range]
    apply (divide (pos a)).mp
    rw [need]
    exact le_max_of_le_right (le_sup (f := fun b =>
      ((∑ x ∈ univ.filter (fun x => f b x = y), need D f k t x) + k b - 1) / k b)
      (mem_univ a))

-- Join disjoint destinations, then use spare sockets for unpromised inputs.
lemma button (pos : ∀ a, 0 < k a) (a : I) (W T : ℕ)
    (fits : ∀ x, need D f k (T+1) x ≤ W) :
    ∃ g : Wire S, Set.InjOn g ↑(board S W) ∧
      Set.MapsTo g ↑(board S W) ↑(board S W ×ˢ range (k a)) ∧
      ∀ t ≤ T, ∀ p : Place S, p.2 < need D f k t p.1 →
        (g p).1.1 = f a p.1 ∧ (g p).1.2 < need D f k (t+1) (f a p.1) := by
  choose g gi gm using wire_row D f k pos a T
  let b (p : Place S) := g (f a p.1) p
  let u := (board S W).filter fun p => p.2 < need D f k T p.1
  have entry (t) (p : Place S) (hp : p.2 < need D f k t p.1) :
      p ∈ inputs D f k a t (f a p.1) := by simp [inputs, reserved, hp]
  have sent (p) (hp : p ∈ u) :=
    in_socket.mp (gm (f a p.1) T le_rfl (entry T p (mem_filter.mp hp).2))
  have inj : Set.InjOn b ↑u := by
    intro p hp q hq eq
    have e : f a p.1 = f a q.1 :=
      (sent p hp).1.symm.trans ((congrArg (fun z => z.1.1) eq).trans (sent q hq).1)
    unfold b at eq; rw [e] at eq
    apply gi (f a q.1) _ (entry T q (mem_filter.mp hq).2) eq
    rw [← e]; exact entry T p (mem_filter.mp hp).2
  have maps : Set.MapsTo b ↑u ↑(board S W ×ˢ range (k a)) := by
    intro p hp
    exact mem_product.mpr ⟨on_board.mpr ((sent p hp).2.1.trans_le (fits _)),
        mem_range.mpr (sent p hp).2.2⟩
  have space : (board S W).card ≤ (board S W ×ˢ range (k a)).card := by
    rw [card_product,card_range]; exact Nat.le_mul_of_pos_right _ (pos a)
  obtain ⟨z,zi,zm,fixed⟩ := extend u _ _ b (filter_subset _ _) space inj maps
  refine ⟨z,zi,zm,?_⟩
  intro t le p hp
  have h := hp.trans_le (grow D f k _ le)
  have hw := h.trans_le ((grow D f k _ (Nat.le_succ T)).trans (fits _))
  rw [fixed p (mem_filter.mpr ⟨on_board.mpr hw,h⟩)]
  have ok := in_socket.mp (gm _ t le (entry t p hp))
  exact ⟨ok.1,ok.2.1⟩

theorem exact_room (pos : ∀ a, 0 < k a) (starts : D.Nonempty) (W T : ℕ) :
    (∃ F, Works D f k W T F) ↔ ∀ x, need D f k T x ≤ W := by
  constructor
  · rintro ⟨F,h⟩ x
    apply (lower D f k pos h T le_rfl x).trans
    rw [← card_range W]
    apply card_le_card
    intro i hi
    exact mem_range.mpr (on_board.mp (stay D f k h T ((in_row (p := (x,i))).mp hi)))
  intro fits
  have room : 0 < W := by
    obtain ⟨x,hx⟩ := starts
    have h := (grow D f k x (Nat.zero_le T)).trans (fits x)
    simpa [need,hx] using h
  cases T with
  | zero =>
    refine ⟨fun _ p => (p,0),room,?_,?_,?_⟩
    · intro a p _ q _ e; exact congrArg Prod.fst e
    · intro a p hp; exact mem_product.mpr ⟨hp,mem_range.mpr (pos a)⟩
    · intro t h; omega
  | succ T =>
    choose F fi fm correct using fun a => button D f k pos a W T fits
    have in_row' (t) (ht : t ≤ T+1) (p) (hp : p ∈ seen D F t) :
        p.2 < need D f k t p.1 := by
      induction t generalizing p with
      | zero =>
        rw [seen] at hp
        simp [need, (mem_product.mp hp).1,mem_singleton.mp (mem_product.mp hp).2]
      | succ t ih =>
        rw [seen] at hp
        rcases mem_union.mp hp with old|new
        · exact (ih (by omega) p old).trans_le (grow D f k _ (Nat.le_succ t))
        obtain ⟨a,_,u⟩ := mem_biUnion.mp new
        obtain ⟨q,hq,rfl⟩ := mem_image.mp u
        have ok := correct a t (by omega) q (ih (by omega) _ hq)
        rw [ok.1]; exact ok.2
    exact ⟨F,room,fi,fm,fun t ht p hp a =>
      (correct a t (by omega) p (in_row' t ht.le p hp)).1⟩

-- The four places are (lid down?, second letter?).
def desk (second a : Bool) (s : Bool × Bool) : Bool × Bool :=
  (true, if s.1 then (if second then a else s.2)
         else if second && s.2 then !a else a)

def profile (second : Bool) (k t : ℕ) (s : Bool × Bool) :=
  need univ (desk second) (fun _ => k) t s

def fitsDesk (second : Bool) (k t w : ℕ) :=
  ∀ s, profile second k t s = if s.1 then w else 1

lemma startDesk (second : Bool) (k : ℕ) : fitsDesk second k 0 1 := by
  intro s; simp [profile, need]

lemma stepDesk (second : Bool) (k t w : ℕ) (hk : k > 0) (hw : 0 < w)
    (ih : fitsDesk second k t w) :
    fitsDesk second k (t+1) (max w (((if second then 2*w+1 else w+2)+k-1)/k)) := by
  have btn : (univ : Finset Bool) = {false,true} := by decide
  have places : (univ : Finset (Bool × Bool)) =
      {(false,false),(false,true),(true,false),(true,true)} := by decide
  have none : (k-1)/k = 0 := Nat.div_eq_of_lt (by omega)
  unfold fitsDesk profile at *
  rw [places] at ih
  have thin : (w+k-1)/k ≤ w := (divide hk).mpr (Nat.le_mul_of_pos_right w hk)
  have single : k/k = 1 := Nat.div_self hk
  rintro ⟨c,p⟩
  cases second <;> cases c <;> cases p <;>
    simp [need, btn, places, Finset.filter_insert, Finset.filter_singleton, desk, ih, none,
      show 1+(1+w) = w+2 by omega, show 1+(w+w) = 2*w+1 by omega] <;> omega

theorem deskCounts (t : ℕ) :
    fitsDesk false 1 t (1+2*t) ∧ fitsDesk true 1 t (2^(t+1)-1) ∧
    fitsDesk false 2 t (min (t+1) 2) ∧ fitsDesk true 2 t (t+1) ∧
    fitsDesk false 3 t 1 ∧ fitsDesk true 3 t 1 := by
  induction t with
  | zero => exact ⟨startDesk _ _, startDesk _ _, startDesk _ _, startDesk _ _,
                   startDesk _ _, startDesk _ _⟩
  | succ t ih =>
    obtain ⟨a,b,c,d,e,f⟩ := ih
    have big : 1 < 2^(t+1) := Nat.one_lt_two_pow (by omega)
    have advance {s k w u} (old : fitsDesk s k t w) (hk : k > 0) (hw : w > 0)
        (eq : max w (((if s then 2*w+1 else w+2)+k-1)/k) = u) :
        fitsDesk s k (t+1) u := eq ▸ stepDesk s k t w hk hw old
    refine ⟨advance a (by decide) (by omega) ?_, advance b (by decide) (by omega) ?_,
            advance c (by decide) (by omega) ?_, advance d (by decide) (by omega) ?_,
            advance e (by decide) (by omega) ?_, advance f (by decide) (by omega) ?_⟩
    all_goals simp only [Bool.false_eq_true, if_false, if_true, pow_succ (2:ℕ) (t+1)]; omega

#print axioms lower
#print axioms button
#print axioms exact_room
#print axioms deskCounts
end
end OutsideRoom
