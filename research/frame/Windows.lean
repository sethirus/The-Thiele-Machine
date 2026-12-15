import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

/- A window may forget a state without forgetting an answer.
   All models here allow arbitrary sets of states. -/
namespace Windows
variable {S B A I : Type}

theorem clash {view : S → B} {ask : S → A} {x y : S}
    (same : view x = view y) (diff : ask x ≠ ask y) :
    ¬ ∃ read : B → A, ∀ s, read (view s) = ask s := by
  rintro ⟨r,h⟩
  exact diff ((h x).symm.trans ((congrArg r same).trans (h y)))

theorem transcript {possible : S → B → Prop} {claim : S → Prop} {x y : S} {b : B}
    (p : possible x b) (q : possible y b) (hx : claim x) (hy : ¬ claim y)
    (judge : B → Bool)
    (sound : ∀ s t, possible s t → judge t = true → claim s) :
    judge b = false ∧ ¬ (∀ s t, possible s t → claim s → judge t = true) := by
  have bad : judge b ≠ true := fun ok => hy (sound y b q ok)
  exact ⟨by cases e : judge b <;> simp_all,fun all => bad (all x b p hx)⟩

/-- One representative per actual picture is enough for existence. -/
theorem existence (view : S → B) (ask : S → A) (fallback : A)
    (constant : ∀ x y, view x = view y → ask x = ask y) :
    ∃ read : B → A, ∀ s, read (view s) = ask s := by
  classical
  refine ⟨fun b => if h : ∃ x, view x = b then ask h.choose else fallback, fun s => ?_⟩
  dsimp
  split
  · rename_i h; exact constant _ _ h.choose_spec
  · rename_i h; exact (h ⟨s,rfl⟩).elim

/-- Every *fixed* word acts identically on the two visible bits.
    Choosing which word to send by inspecting the hidden bit differs. -/
theorem adaptive :
    (∀ w : List Bool, (w.foldl (fun s i => (i,s.2)) (false,false)).1 =
                       (w.foldl (fun s i => (i,s.2)) (false,true)).1) ∧
    (∀ b : Bool, ([b].foldl (fun s i => (i,s.2)) (false,b)).1 = b) := by
  have aux (w : List Bool) (z : Bool) :
      (w.foldl (fun s i => (i,s.2)) (z,false)).1 =
      (w.foldl (fun s i => (i,s.2)) (z,true)).1 := by
    induction w generalizing z with
    | nil => rfl
    | cons i w ih => exact ih i
  exact ⟨fun w => aux w false, fun _ => rfl⟩

theorem parity (n : ℕ) (step : ℕ) (allowed : step ≤ 1) :
    ((n+step)%2 ≠ n%2 ↔ n < n+step) ∧ 0%2 = 2%2 ∧ (0:ℕ) ≠ 2 := by omega

theorem truthful (ask : S → Bool) (view : S → B) (report : S → Bool)
    (faithful : ∀ s, report s = ask s) :
    ∃ read : B × Bool → Bool, ∀ s, read (view s, report s) = ask s :=
  ⟨Prod.snd, faithful⟩

def order (x : List ℤ) := x.mergeSort (fun a b => decide (a ≤ b))
def comparisons (y : List ℤ) : List Bool :=
  (y.zip y.tail).map (fun p => decide (p.1 ≤ p.2))

theorem sorter (x : List ℤ) :
    (order x).Perm x ∧ (order x).Pairwise (· ≤ ·) ∧
    (comparisons (order x)).length = x.length - 1 := by
  have h : (order x).Perm x := List.mergeSort_perm _ _
  refine ⟨h, ?_, ?_⟩
  · have p := List.pairwise_mergeSort (le := fun a b : ℤ => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) x
    simpa [order] using p
  · simp [comparisons, h.length_eq]

def trial (x : List ℤ) (extra : Bool) : (List ℤ × List ℤ) × Option (List Bool) :=
  ((x,order x), if extra then some (comparisons (order x)) else none)

theorem same_answer (x : List ℤ) :
    (trial x true).1 = (trial x false).1 ∧
    ¬ ∃ r : List ℤ × List ℤ → Bool, ∀ b, r (trial x b).1 = b := by
  refine ⟨rfl,?_⟩
  rintro ⟨r,h⟩
  exact Bool.noConfusion ((h true).symm.trans (h false))

theorem seven : trial [7,2,4] true = (([7,2,4],[2,4,7]),some [true,true]) ∧
    trial [7,2,4] false = (([7,2,4],[2,4,7]),none) := by
  have h : order [7,2,4] = [2,4,7] := by
    have p : ([7,2,4] : List ℤ).Perm [2,4,7] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    exact List.Perm.eq_of_pairwise' (sorter _).2.1 (by decide) ((sorter _).1.trans p)
  unfold trial
  rw [h]
  decide

/-- A list is a witness for a reachable finish. No enumeration of all
    machine states and no decidability of reachability are needed. -/
def realize (f : S → I → S) (g : B → I → B) (s : S) (b : B) :=
  ∃ r : S → B, (∀ w : List I, r (w.foldl f s) = w.foldl g b) ∧
    ∀ w : List I, ∀ i, r (f (w.foldl f s) i) = g (r (w.foldl f s)) i

theorem realization (f : S → I → S) (g : B → I → B) (s : S) (b : B) :
    realize f g s b ↔
    ∀ u v : List I, u.foldl f s = v.foldl f s → u.foldl g b = v.foldl g b := by
  constructor
  · rintro ⟨r,h,_⟩ u v e
    exact (h u).symm.trans ((congrArg r e).trans (h v))
  · intro k
    obtain ⟨r,h⟩ := existence (fun w : List I => w.foldl f s) (fun w => w.foldl g b) b k
    refine ⟨r,h,fun w i => ?_⟩
    rw [h]
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using h (w ++ [i])

theorem orbits (G : Set (S → S)) (identity : id ∈ G)
    (undo : ∀ f ∈ G, ∃ g ∈ G, Function.LeftInverse g f)
    (follow : ∀ f ∈ G, ∀ g ∈ G, g ∘ f ∈ G) :
    Equivalence (fun x y => ∃ f ∈ G, f x = y) := by
  refine ⟨fun x => ⟨id,identity,rfl⟩,?_,?_⟩
  · rintro x _ ⟨f,hf,rfl⟩
    obtain ⟨g,hg,h⟩ := undo f hf
    exact ⟨g,hg,h x⟩
  · rintro x _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨g ∘ f,follow f hf g hg,rfl⟩

theorem diagonal (p q : ℕ) (hq : 0 < q) : p^2 ≠ 2*q^2 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    intro e
    have evenP : Even (p^2) := ⟨q^2,by omega⟩
    obtain ⟨r,hr⟩ := (Nat.even_pow.mp evenP).1
    have eq : q^2 = 2*r^2 := by rw [hr] at e; nlinarith
    have evenQ : Even (q^2) := ⟨r^2,by omega⟩
    obtain ⟨t,ht⟩ := (Nat.even_pow.mp evenQ).1
    exact ih t (by omega) r (by omega) (by rw [ht] at eq; nlinarith)
end Windows

namespace Windows
variable {S V C : Type}

/-- Collapse a partial successor to an absorbing stop *outside* the set
of reasons. Only a repeated real reason counts as a loop. -/
def stops (x : ℕ → Option S) := ∃ n, x n = none
def repeats (x : ℕ → Option S) := ∃ i j, i < j ∧ x i ≠ none ∧ x i = x j
def fresh (x : ℕ → Option S) := (∀ i, x i ≠ none) ∧ Function.Injective x

theorem chain (next : S → Option S) (x : ℕ → Option S)
    (rule : ∀ i, x (i+1) = (x i).bind next) :
    (stops x ∧ ¬ repeats x ∧ ¬ fresh x) ∨
    (¬ stops x ∧ repeats x ∧ ¬ fresh x) ∨
    (¬ stops x ∧ ¬ repeats x ∧ fresh x) := by
  classical
  have after {i j} (same : x i = x j) (k : ℕ) : x (i+k) = x (j+k) := by
    induction k with
    | zero => exact same
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc,rule,rule,ih]
  by_cases stop : stops x
  · refine Or.inl ⟨stop,?_,fun h => h.1 _ (Nat.find_spec stop)⟩
    rintro ⟨i,j,lt,some,same⟩
    let n := Nat.find stop
    have death : x n = none := Nat.find_spec stop
    have gone (k : ℕ) : x (n+k) = none := by
      induction k with
      | zero => exact death
      | succ k ih => rw [← Nat.add_assoc,rule,ih]; rfl
    have jlt : j < n := by
      by_contra! hj
      exact some (same.trans (by simpa [Nat.add_sub_of_le hj] using gone (j-n)))
    have early := after same (n-j)
    rw [Nat.add_sub_of_le jlt.le,death] at early
    exact Nat.find_min stop (show i + (n-j) < n by omega) early
  right
  by_cases again : repeats x
  · refine Or.inl ⟨stop,again,?_⟩
    obtain ⟨i,j,lt,_,e⟩ := again
    exact fun h => lt.ne (h.2 e)
  have live : ∀ i, x i ≠ none := fun i e => stop ⟨i,e⟩
  refine Or.inr ⟨stop,again,live,?_⟩
  intro i j same
  rcases lt_trichotomy i j with h|h|h
  · exact (again ⟨i,j,h,live i,same⟩).elim
  · exact h
  · exact (again ⟨j,i,h,live j,same.symm⟩).elim

theorem finite_page [Finite S] (x : ℕ → Option S) : ¬fresh x := by
  intro h
  exact not_injective_infinite_finite x h.2

/-- The check alphabet C may be infinite. Only checks that pass
    on this value index bits on its slip. -/
abbrev Slip (P : V → Finset C) := Σ v, Finset ↥(P v)

theorem count [Fintype V] (P : V → Finset C) :
    Fintype.card (Slip P) = ∑ v, 2 ^ (P v).card := by
  simp [Slip,Fintype.card_sigma,Fintype.card_finset]

theorem room (P : V → Finset C) (val : S → V) (tick : S → C → Prop)
    (all : ∀ v (X : Finset ↥(P v)), ∃ s, val s = v ∧
      ∀ c : ↥(P v), tick s c.val ↔ c ∈ X) : ∃ f : Slip P → S, Function.Injective f := by
  choose f hf using all
  refine ⟨fun p => f p.1 p.2,?_⟩
  rintro ⟨v,X⟩ ⟨w,Y⟩ same
  change f v X = f w Y at same
  have vw := (hf v X).1.symm.trans ((congrArg val same).trans (hf w Y).1)
  subst w
  have eq : X = Y := by
    ext c
    rw [← (hf v X).2 c, ← (hf v Y).2 c, same]
  rw [eq]

variable [DecidableEq C]
def mark (P : V → Finset C) (v : V) (X : Finset ↥(P v)) (c : C) : Finset ↥(P v) :=
  if h : c ∈ P v then insert ⟨c,h⟩ X else X

theorem attainable (P : V → Finset C) (v : V) (X : Finset ↥(P v)) :
    ∃ checks : List C, checks.foldl (mark P v) ∅ = X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨[],rfl⟩
  | insert a X _ ih =>
    obtain ⟨checks,h⟩ := ih
    exact ⟨checks ++ [a.val],by simp [List.foldl_append,h,mark,a.property]⟩

abbrev Word (n : ℕ) := Fin n → Bool
def record {n : ℕ} (s : Word n × Word n) : Word n × Word n :=
  (s.1,fun i => s.2 i ^^ s.1 i)

theorem copy (n : ℕ) :
    Function.Involutive (@record n) ∧ (∀ b : Word n, record (b,fun _ => false) = (b,b)) := by
  constructor
  · rintro ⟨b,x⟩
    simp [record]
  · intro b
    simp [record]

theorem wipe (n : ℕ) :
    Fintype.card (Word n) = 2^n ∧
    Function.Injective (fun b : Word n => (b,fun _ : Fin n => false)) ∧
    (∀ b c : Word n, (fun _ : Word n => fun _ : Fin n => false) b =
                       (fun _ : Word n => fun _ : Fin n => false) c) := by
  exact ⟨by simp [Word],fun _ _ h => congrArg Prod.fst h,fun _ _ => rfl⟩

inductive Status | failed | unchecked | checked
def check : Status → Status
  | .failed => .failed
  | _ => .checked

theorem three (price : ℕ) (rule : ¬Function.Injective check → 1 ≤ price) :
    check .failed = .failed ∧ check .unchecked = .checked ∧ check .checked = .checked ∧
    1 ≤ price :=
  ⟨rfl,rfl,rfl,rule (fun inj => Status.noConfusion (inj (a₁ := .unchecked) (a₂ := .checked) rfl))⟩

theorem ever (l : List Bool) :
    l.foldl (· || ·) false = true ↔ true ∈ l := by
  have up (xs : List Bool) : xs.foldl (· || ·) true = true := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih,up]

theorem append_bit (e b : Bool) :
    (e = true → (e || b) = true) ∧
    (e ≠ (e || b) → 1 ≤ b.toNat) ∧ (false || true) ≠ false := by
  cases b <;> cases e <;> decide
end Windows

namespace Windows
variable {S I R : Type}

/-- Non-return is exactly the event of making *some* yes/no question
    constant from now on. No decidability of reachability is assumed. -/
def kept (path : S → S → Prop) (x : S) (q : S → Prop) :=
  ∀ y, path x y → (q x ↔ q y)

theorem intrinsic (path : S → S → Prop) (stay : ∀ s, path s s)
    (join : ∀ a b c, path a b → path b c → path a c)
    (x y : S) (go : path x y) :
    (∃ q, ¬kept path x q ∧ kept path y q) ↔ ¬path y x := by
  constructor
  · rintro ⟨q,openAt,closed⟩ back
    exact openAt fun z p => (closed x back).symm.trans (closed z (join y x z back p))
  · intro no
    exact ⟨path y,fun h => no ((h y go).mpr (stay y)),fun z h => iff_of_true (stay y) h⟩

/-- Current configuration first, followed by earlier configurations. -/
def step (f : S → I → Option S) (a : S × List S) (i : I) :=
  match f a.1 i with
  | none => a
  | some b => (b,a.1 :: a.2)

theorem history (f : S → I → Option S) (x : S) (i : I) (y : S)
    (defined : f x i = some y) :
    step f (x,[]) i = (y,[x]) ∧
    (∀ a j, a.2.length ≤ (step f a j).2.length) ∧
    (∀ a j, ¬ (step f a j).2.length ≤ a.2.length → 1 ≤ (1:ℕ)) ∧
    ∀ (w : List I) a, (w.foldl (step f) a).1 =
        w.foldl (fun s j => (f s j).getD s) a.1 := by
  refine ⟨by simp [step,defined],?_,fun _ _ _ => le_rfl,?_⟩
  · intro a j
    unfold step
    split <;> simp
  · intro w a
    induction w generalizing a with
    | nil => rfl
    | cons j w ih =>
      simp only [List.foldl_cons,ih]
      cases h : f a.1 j <;> simp [step,h]

theorem ambiguous :
    let f := fun (_ _ : Bool) => some false
    (step f (false,[]) true).1 = (step f (true,[]) true).1 ∧
    step f (false,[]) true ≠ step f (true,[]) true := by decide

theorem entering (f : S → S) (Y : Finset S) (x : S)
    (out : x ∉ Y) (inside : f x ∈ Y) (closed : ∀ y ∈ Y, f y ∈ Y) :
    ∃ a b, (a = x ∨ a ∈ Y) ∧ (b = x ∨ b ∈ Y) ∧ a ≠ b ∧ f a = f b := by
  classical
  have mem (z : ↥(insert x Y : Finset S)) : z.val = x ∨ z.val ∈ Y :=
    Finset.mem_insert.mp z.property
  let land : ↥(insert x Y : Finset S) → ↥Y := fun z =>
    ⟨f z, (mem z).elim (fun h => h.symm ▸ inside) (closed z)⟩
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt land
    (by simp [Finset.card_insert_of_notMem out])
  exact ⟨a,b,mem a,mem b,fun h => ne (Subtype.ext h),congrArg Subtype.val e⟩

theorem outside {E : Type} (f : S → S) (g : S → E)
    (lossless : Function.Injective (fun a => (f a,g a))) {a b : S}
    (ne : a ≠ b) (e : f a = f b) : g a ≠ g b :=
  fun h => ne (lossless (Prod.ext e h))

theorem refill {E : Type} (n : ℕ) (f : Word n → S) (g : Word n → E)
    (lossless : Function.Injective (fun a => (f a,g a))) (fixed : ∀ a b, f a = f b) :
    Function.Injective g ∧
    (∀ b : Word n, Prod.swap (b,fun _ : Fin n => false) = (fun _ => false,b)) ∧
    Function.Involutive (@Prod.swap (Word n) (Word n)) :=
  ⟨fun a b h => lossless (Prod.ext (fixed a b) h),fun _ => rfl,fun _ => rfl⟩

theorem restricted (f : S → S) (a b : S) (e : f a = f b) (ne : a ≠ b) :
    ¬ Function.Injective f ∧ Function.Injective (fun x => (f x,x)) ∧
    Function.Injective (fun x : {x // x = a} => f x) :=
  ⟨fun inj => ne (inj e),fun _ _ h => congrArg Prod.snd h,
    fun u v _ => Subtype.ext (u.property.trans v.property.symm)⟩

theorem smallest [Preorder R] (a b : R) (rise : ¬b ≤ a) :
    a ≠ b ∧ (∃ r : Bool → Bool, Monotone r ∧ ¬ r true ≤ r false) :=
  ⟨fun eq => rise (le_of_eq eq.symm),id,monotone_id,by decide⟩

theorem free (f : S → I → S) :
    (∀ s i, (fun _ : S => false) s ≤ (fun _ : S => false) (f s i)) ∧
    (∀ s i, ¬ (fun _ : S => false) (f s i) ≤ false → 1 ≤ (0:ℕ)) ∧
    ∀ (w : List I) s, (fun _ : S => false) (w.foldl f s) ≤ false :=
  ⟨fun _ _ => le_rfl,fun _ _ no => (no le_rfl).elim,fun _ _ => le_rfl⟩

theorem no_refund (a b : List ℕ) : a.sum ≤ (a ++ b).sum := by simp

theorem checklist (k : ℕ) (a b : Word k) :
    a ≤ b ↔ ∀ i, a i ≤ b i := Iff.rfl
end Windows

namespace Windows
variable {S I R : Type}

theorem full (step : S → I → S) (reading : S → R) [Preorder R] :
    ∃ exactPrice : S × I → Bool, ∀ s i, exactPrice (s,i) = true ↔
      ¬ reading (step s i) ≤ reading s := by
  classical
  exact ⟨fun p => decide (¬ reading (step p.1 p.2) ≤ reading p.1),by simp⟩

/-- Waiting at zero and adding two have identical photographs.
    The same extra message cannot repair the ambiguity. -/
theorem two {B : Type} (msg : Bool → B) (same : msg false = msg true) :
    ¬ ∃ read : (ℕ × ℕ × B) → Bool, ∀ jump : Bool,
      read (0,(if jump then 2 else 0)%2,msg jump) = jump := by
  rintro ⟨read,h⟩
  have e := h false
  rw [same] at e
  exact Bool.noConfusion (e.symm.trans (h true))

/-- The old end can be recovered when the flag itself controls whether
    to turn the new bit. Dropping the old end before a reset changes the domain. -/
theorem posted (price : ℕ) (toll : ∀ b x : Bool,
    ¬ (record ((fun _ : Fin 1 => b),fun _ => x)).2 0 ≤ x → 1 ≤ price) :
    1 ≤ price := toll true false (by decide)

theorem file_box (file : List Bool) (b : Bool) :
    (file ++ [b]).foldl (· || ·) false =
    (file.foldl (· || ·) false || b) := by simp [List.foldl_append]

theorem undefined (f : S → I → Option S) (s : S) (l : List S) (i : I)
    (halt : f s i = none) : step f (s,l) i = (s,l) := by simp [step,halt]

theorem rise (f : S → I → Option S) (start : S → Prop) (x : S) (hx : start x)
    (i : I) (y : S) (go : f x i = some y) :
    ∃ s, start s ∧ ∃ w : List I,
      ¬ (w.foldl (step f) (s,[])).2.length ≤ ([] : List S).length := by
  exact ⟨x,hx,[i],by simp [step,go]⟩

theorem arrival (n : ℕ) (f : Word n → S) (read : S → Word n)
    (recovers : ∀ h, read (f h) = h) :
    Function.Injective f := Function.LeftInverse.injective recovers

theorem never_finite
    (works : ∀ n, ∃ f : Word n → S, Function.Injective f) : ¬Finite S := by
  intro finite
  letI := Fintype.ofFinite S
  let k := Fintype.card S
  obtain ⟨f,hf⟩ := works k
  have le := Fintype.card_le_of_injective f hf
  rw [(wipe k).1] at le
  exact (Nat.lt_two_pow_self (n := k)).not_ge le
end Windows

namespace Windows
variable {V C S : Type}

theorem all_pairs (x : List ℤ) :
    comparisons (order x) = List.replicate (x.length-1) true := by
  have ok (y : List ℤ) (sorted : y.Pairwise (· ≤ ·)) :
      comparisons y = List.replicate (y.length-1) true := by
    induction y with
    | nil => rfl
    | cons a y ih =>
      cases y with
      | nil => rfl
      | cons b ys =>
        obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
        have ab : a ≤ b := first b (by simp)
        change decide (a ≤ b) :: comparisons (b :: ys) = _
        rw [ih tail, decide_eq_true ab]
        rfl
  simpa [(sorter x).1.length_eq] using ok _ (sorter x).2.1

theorem lower [Fintype V] [Fintype S] (P : V → Finset C)
    (val : S → V) (tick : S → C → Prop)
    (all : ∀ v (X : Finset ↥(P v)), ∃ s, val s = v ∧
      ∀ c : ↥(P v), tick s c.val ↔ c ∈ X) :
    (∑ v, 2 ^ (P v).card) ≤ Fintype.card S := by
  obtain ⟨f,hf⟩ := room P val tick all
  rw [← count P]
  exact Fintype.card_le_of_injective f hf

theorem false_check [DecidableEq C] (P : V → Finset C) (v : V)
    (X : Finset ↥(P v)) (c : C) (no : c ∉ P v) :
    mark P v X c = X := by simp [mark,no]

/-- If the only report is a pass bit, the observer cannot
    distinguish a failed check from an omitted check. -/
theorem failure :
    let passed := fun ran : Bool => ran && false
    ¬ ∃ read : Bool → Bool, ∀ ran, read (passed ran) = ran := by
  exact clash (view := fun ran => ran && false) (ask := id)
    (x := true) (y := false) rfl (by decide)

theorem distinct_words (k : ℕ) (f : Word k → S) (read : S → Word k)
    (exactly : ∀ b, read (f b) = b) [Fintype S] :
    2^k ≤ Fintype.card S := by
  rw [← (wipe k).1]
  exact Fintype.card_le_of_injective f (arrival k f read exactly)
end Windows

namespace Windows
/-- None means no answer. No effective enumeration of the hidden
    states is asserted. The list of programs may have repeats. -/
def back (program : ℕ → ℕ → Option Bool) (n : ℕ) : Bool :=
  !(program n n == some true)

theorem unprintable (program : ℕ → ℕ → Option Bool) :
    (∀ n, ∃! card : ℕ × Bool, card.1 = n ∧ card.2 = back program card.1) ∧
    ¬ ∃ i, ∀ n, program i n = some (back program n) := by
  constructor
  · intro n
    refine ⟨(n,back program n),⟨rfl,rfl⟩,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    simp only at ha hb
    exact Prod.ext ha (hb.trans (congrArg (back program) ha))
  · rintro ⟨i,answers⟩
    have own := answers i
    unfold back at own
    cases h : program i i with
    | none => simp [h] at own
    | some b => cases b <;> simp [h] at own

/-- A lossless extension may preserve distinctions on a larger state.
    On any domain, injectivity fails precisely for a pair in that domain. -/
theorem domain {S : Type} (f : S → S) (D : Set S) :
    ¬ Set.InjOn f D ↔ ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ f x = f y := by
  simp only [Set.InjOn]
  constructor
  · intro h
    by_contra! pair
    exact h (fun x hx y hy eq => by
      by_contra ne
      exact pair x hx y hy ne eq)
  · rintro ⟨x,hx,y,hy,ne,eq⟩ h
    exact ne (h hx hy eq)

theorem write_toll (f : Bool → Bool) (press : ∀ b, f b = true) :
    (∀ b, b ≤ f b) ∧ ¬f false ≤ false ∧
    (∀ b, ¬f b ≤ b → 1 ≤ (1:ℕ)) := by
  refine ⟨fun b => ?_, ?_, fun _ _ => le_rfl⟩
  · rw [press]; cases b <;> decide
  · rw [press]; decide
end Windows
#print axioms Windows.clash
#print axioms Windows.transcript
#print axioms Windows.existence
#print axioms Windows.adaptive
#print axioms Windows.parity
#print axioms Windows.truthful
#print axioms Windows.sorter
#print axioms Windows.same_answer
#print axioms Windows.seven
#print axioms Windows.realization
#print axioms Windows.orbits
#print axioms Windows.diagonal
#print axioms Windows.chain
#print axioms Windows.finite_page
#print axioms Windows.count
#print axioms Windows.room
#print axioms Windows.attainable
#print axioms Windows.copy
#print axioms Windows.wipe
#print axioms Windows.three
#print axioms Windows.ever
#print axioms Windows.append_bit
#print axioms Windows.intrinsic
#print axioms Windows.history
#print axioms Windows.ambiguous
#print axioms Windows.entering
#print axioms Windows.outside
#print axioms Windows.refill
#print axioms Windows.restricted
#print axioms Windows.smallest
#print axioms Windows.free
#print axioms Windows.no_refund
#print axioms Windows.checklist
#print axioms Windows.full
#print axioms Windows.two
#print axioms Windows.posted
#print axioms Windows.file_box
#print axioms Windows.undefined
#print axioms Windows.rise
#print axioms Windows.arrival
#print axioms Windows.never_finite
#print axioms Windows.all_pairs
#print axioms Windows.lower
#print axioms Windows.false_check
#print axioms Windows.failure
#print axioms Windows.distinct_words
#print axioms Windows.unprintable
#print axioms Windows.domain
#print axioms Windows.write_toll
