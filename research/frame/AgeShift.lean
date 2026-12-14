import AgeFlips

/- Retain d+1 rows. Each new bit is written by xor under the control
   of the old rows. The last row goes out with the command. -/
noncomputable section
open AgeRisk AgeFlips AgeRead Finset
namespace AgeShift

variable {d r L : ℕ} {q : ℝ}

abbrev Board (r d : ℕ) := Fin (d+1) → Word r
abbrev World (r d : ℕ) := (Bool × Bool) × Word r × Board r d

def costs (q : ℝ) (x : Board r d) (b : Bool) :=
  ∏ i, price (q^(i.val+1)) (x i) b
def vote (q : ℝ) (x : Board r d) := select (costs q x)
def command (q : ℝ) (c : Bool × Bool) (x : Board r d) :=
  if c.1 then c.2 else if c.2 then first q (x 0) else vote q x
def toggle (b : Bool) (z : Word r) : Word r := fun i => xor (z i) b

def push (z : Word r) (x : Board r d) : Board r d :=
  Fin.cons (α := fun _ => Word r) z (Fin.init x)
def recover (x : Board r d) (last : Word r) : Board r d :=
  Fin.snoc (α := fun _ => Word r) (Fin.tail x) last
def gate (q : ℝ) (s : World r d) : World r d :=
  let (c,z,x) := s
  (c,x (Fin.last d),push (toggle (command q c x) z) x)
def undo (q : ℝ) (s : World r d) : World r d :=
  let (c,y,w) := s
  let x := recover w y
  (c,toggle (command q c x) (w 0),x)

theorem reversible (q : ℝ) (r d : ℕ) :
    (∀ s : World r d, undo q (gate q s) = s) ∧
    (∀ s : World r d, gate q (undo q s) = s) := by
  have t (b : Bool) (z : Word r) : toggle b (toggle b z) = z := by
    funext i
    simp [toggle]
  constructor <;> rintro ⟨c,z,x⟩ <;>
    simp [gate,undo,recover,push,t,Fin.cons_self_tail,Fin.snoc_init_self]

abbrev Tape (r d L : ℕ) := Fin (d+1+L) → Life r (d+1)
def born (d L t : ℕ) (j : Fin (d+1)) : Fin (d+1+L) :=
  ⟨(t-1-j.val) % (d+1+L),Nat.mod_lt _ (by omega)⟩
def batch (w : Tape r d L) (t : ℕ) (j : Fin (d+1)) := w (born d L t j)
def paper (w : Tape r d L) (b : Bool) (t : ℕ) : Board r d :=
  fun j => aged (batch w t j) (j.val+1) b
def hits (ignored : ℕ → Board r d) (w : Tape r d L) (t : ℕ) : Board r d :=
  fun j i => if j.val < t then atBit (batch w t j i) j.val else ignored t j i
def advance (ignored : ℕ → Board r d) (q : ℝ) (w : Tape r d L) (t : ℕ) (c : Bool × Bool)
    (x : Board r d) : Board r d :=
  let y := (gate q (c, fun _ => false, x)).2.2
  fun j i => xor (y j i) (hits ignored w (t+1) j i)
def run (ignored : ℕ → Board r d) (q : ℝ) (w : Tape r d L) (b : Bool) (x : Board r d) : ℕ → Board r d
  | 0 => x
  | t+1 => advance ignored q w t (if t < d+1 then (true,b) else (false,false)) (run ignored q w b x t)

theorem next_batch (w : Tape r d L) (t : ℕ) (j : Fin d) :
    batch w (t+1) j.succ = batch w t j.castSucc := by
  unfold batch
  congr 1
  apply Fin.ext
  simp only [born,Fin.val_succ,Fin.val_castSucc]
  rw [show t+1-1-(j.val+1) = t-1-j.val by omega]

theorem agree (q : ℝ) (ignored : ℕ → Board r d) (w : Tape r d L) (b : Bool)
    (x : Board r d) (t : ℕ)
    (ok : ∀ s, d+1 ≤ s → s < t → vote q (paper w b s) = b) :
    ∀ j : Fin (d+1), j.val < t → run ignored q w b x t j = paper w b t j := by
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
    have prev := ih (fun s h l => ok s h (by omega))
    have issued : command q (if t < d+1 then (true,b) else (false,false))
        (run ignored q w b x t) = b := by
      by_cases h : t < d+1
      · simp [command,h]
      have eq : run ignored q w b x t = paper w b t := funext (fun j => prev j (by omega))
      simpa [command,h,eq] using ok t (by omega) (by omega)
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · intro _
      funext k
      simp only [Nat.lt_succ_iff] at issued
      simp [run,advance,gate,push,toggle,issued,hits,paper,aged,parity]
    · intro h
      have a : i.castSucc.val < t := by simp at h ⊢; omega
      funext k
      simp only [run,advance,gate,push,Fin.cons_succ,Fin.init,hits,if_pos (show i.val+1 < t+1 from h),
        prev i.castSucc a,paper,aged,Fin.val_succ,Fin.val_castSucc,next_batch]
      rw [Bool.xor_assoc]
      rfl

theorem first_bad (q : ℝ) (ignored : ℕ → Board r d) (w : Tape r d L) (b : Bool)
    (x : Board r d) (bad : vote q (run ignored q w b x (d+1+L)) ≠ b) :
    ∃ i ∈ range (L+1), vote q (paper w b (d+1+i)) ≠ b := by
  by_contra! ok
  have all (s : ℕ) (h : d+1 ≤ s) (u : s ≤ d+1+L) : vote q (paper w b s) = b := by
    simpa only [Nat.add_sub_of_le h] using ok (s-(d+1)) (mem_range.mpr (by omega))
  have e := agree q ignored w b x (d+1+L) (fun s h u => all s h u.le)
  have whole : run ignored q w b x (d+1+L) = paper w b (d+1+L) :=
    funext fun j => e j (by omega)
  exact bad (whole ▸ all _ (by omega) le_rfl)

#print axioms reversible
#print axioms agree
#print axioms first_bad
end AgeShift
