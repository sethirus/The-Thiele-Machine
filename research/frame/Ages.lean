/- The two-row reservoir. This file checks the basis permutation, the
   first-error comparison for arbitrary noise paths, and the integer
   sums in the 17-wire input example. -/
namespace Ages

section Wire
variable {C X : Type} (write : C → X → X → Bool) (toggle : Bool → X → X)
  (undo : ∀ b x, toggle b (toggle b x) = x)
def gate (s : C × X × X × X) : C × X × X × X :=
  let (c,z,x,y) := s
  (c,y,toggle (write c x y) z,x)

def back (s : C × X × X × X) : C × X × X × X :=
  let (c,y,v,x) := s
  (c,toggle (write c x y) v,x,y)

include undo in
theorem permutation :
    (∀ s, back write toggle (gate write toggle s) = s) ∧
    (∀ s, gate write toggle (back write toggle s) = s) := by
  constructor <;> rintro ⟨c,z,x,y⟩ <;> simp [gate,back,undo]
end Wire

section Votes
variable {X : Type} (bit : Bool) (young : Nat → Bool → X)
  (age : Nat → X → X) (start : X → Bool) (vote : X → X → Bool)

/- Row i was written at time i. Its two observations share the first
   noise step. An extra vote on the final rows is the readout. -/
def actual : Nat → Bool
  | 0 => bit
  | 1 => start (young 0 bit)
  | i+2 => vote (young (i+1) (actual (i+1))) (age i (young i (actual i)))

def paper : Nat → Bool
  | 0 => bit
  | 1 => start (young 0 bit)
  | i+2 => vote (young (i+1) bit) (age i (young i bit))

theorem first_error (n : Nat)
    (h : actual bit young age start vote n ≠ bit) :
    ∃ j, 0 < j ∧ j ≤ n ∧ paper bit young age start vote j ≠ bit := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n =>
      cases n with
      | zero => exact ⟨1, by decide, by decide, h⟩
      | succ i =>
        by_cases a : actual bit young age start vote i = bit
        · by_cases b : actual bit young age start vote (i+1) = bit
          · rw [actual,a,b] at h
            exact ⟨i+2, by omega, Nat.le_refl _, h⟩
          · obtain ⟨j,pos,le,fail⟩ := ih (i+1) (by omega) b
            exact ⟨j,pos,by omega,fail⟩
        · obtain ⟨j,pos,le,fail⟩ := ih i (by omega) a
          exact ⟨j,pos,by omega,fail⟩
end Votes

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => choose n i * (n-i) / (i+1)

def mass (i j : Nat) :=
  choose 15 i * choose 15 j * 19^(15-i) * 181^(15-j) * 19^j

def badFirst := total (fun i =>
  if 15 < 2*i then choose 15 i * 19^(15-i) else 0) 16

def badLater := total (fun i => total (fun j =>
  if mass i j ≤ mass (15-i) (15-j) then mass i j else 0) 16) 16

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
theorem seven_billion :
    2000 * (badFirst * 200^15 + 7000000000 * badLater) < 981 * (20*200)^15 := by
  decide +kernel

def partialSum (n : Nat) := total (fun i =>
  choose n i * (2 * badFirst)^i * (20^15)^(9-i)) 10

theorem thirteen_million :
    1000 * (20^15)^9 < 9 * partialSum (13000000-2) := by
  decide +kernel

#print axioms permutation
#print axioms first_error
#print axioms seven_billion
#print axioms thirteen_million

/- Extra finite certificate. A score in [-D,D] with one-step expectation
   within four units of lambda * score even in the worst of the 32 states.
   Store D+score to keep all arithmetic in naturals. -/
def D : Nat := 10^18
def decay : Nat := 140128867
def card : Nat → Nat
  | 0 => 814282820021221671
  | 1 => 952913805437230524
  | 2 => 990010343657730443
  | 3 => 997856462879191282
  | 4 => 999097010917976925
  | 5 => 999758946093201059
  | 6 => 999952885136654599
  | 7 => 999992317145223282
  | 8 => 999998724714619339
  | 9 => 999999768433445035
  | 10 => 999999957215821863
  | 11 => 999999992156388021
  | 12 => 999999998192836353
  | 13 => 999999999141037201
  | 14 => 999999999277978352
  | _ => 999999999296573941

def score (h b : Nat) := if b = 1 then D + card h else D - card (15-h)
def nextCount (h j : Nat) := total (fun t =>
  if t ≤ j then choose h t * choose (15-h) (j-t) * 19^(t + (15-h-(j-t))) else 0) 16

def newScore (i j : Nat) :=
  score i (if mass i j < mass (15-i) (15-j) then 1 else 0)

def expectation (h b : Nat) := total (fun j =>
  nextCount h j * total (fun i =>
    choose 15 i * 19^(if b = 1 then i else 15-i) * newScore i j) 16) 16

def verify (h b : Nat) : Bool :=
  let a := expectation h b * D
  let c := ((D-decay)*score h b + decay*D) * 20^30
  let e := 4*D*20^30
  decide (a ≤ c+e ∧ c ≤ a+e ∧ card h ≤ D ∧ (8 ≤ h → 999998*D ≤ 1000000*card h))

set_option maxHeartbeats 8000000
theorem all_rows : (List.range 16).all (fun h => verify h 0 && verify h 1) = true := by
  decide +kernel

theorem blocks :
    111 * D^1000 < 10000 * (D - 32000000 * decay)^1000 := by
  decide +kernel

#print axioms all_rows
#print axioms blocks
end Ages
