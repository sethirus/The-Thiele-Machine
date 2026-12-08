import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
noncomputable section
open Set
namespace DomeArea
abbrev Plane := ℝ × ℝ
def chart (g : ℝ → ℝ → ℝ) (z : Plane) : Plane := (z.1, g z.1 z.2)
def potential (x : ℝ) := (2/3:ℝ)*|x| * Real.sqrt |x|
def vpos (x E : ℝ) := Real.sqrt (2*(E+potential x))
def arg (u E : ℝ) := (3/2:ℝ)*(u^2/2-E)
def vneg (u E : ℝ) := (arg u E) ^ (1/3:ℝ)

theorem potential_nonneg (x : ℝ) : 0 ≤ potential x := by
  unfold potential
  positivity

theorem pos_speed (x : ℝ) {E : ℝ} (h : 0 < E) : 0 < vpos x E := by
  apply Real.sqrt_pos.2
  linarith [potential_nonneg x]

theorem neg_arg (u : ℝ) {E : ℝ} (h : E < 0) : 0 < arg u E := by
  unfold arg
  nlinarith [sq_nonneg u]

def upper : Set Plane := {z | 0 < z.2}
def lower : Set Plane := {z | z.2 < 0}
def plusChart (sgn : ℝ) := chart (fun u e => sgn * vpos u e)
def minusChart (sgn : ℝ) (z : Plane) := (chart (fun u e => sgn * (arg u e)^(2/3:ℝ)) z).swap

def energy (z : Plane) := z.2^2/2 - potential z.1

def orientation (b : Bool) : ℝ := if b then 1 else -1

theorem abs_orientation (b : Bool) : |orientation b| = 1 := by
  cases b <;> norm_num [orientation]

theorem square_orientation (b : Bool) : orientation b ^ 2 = 1 := by
  cases b <;> norm_num [orientation]

theorem potential_power (q : ℝ) : potential q = (2/3:ℝ)*|q|^(3/2:ℝ) := by
  rw [show (3/2:ℝ)=1+(1/2) by norm_num,
    Real.rpow_add' (abs_nonneg q) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  unfold potential
  ring

theorem plus_energy (b : Bool) (q E : ℝ) (he : 0<E) :
    energy (plusChart (orientation b) (q,E)) = E := by
  change (orientation b * vpos q E)^2/2 - potential q = E
  have ae := Real.sq_sqrt (show 0≤2*(E+potential q) by linarith [potential_nonneg q])
  rw [mul_pow,square_orientation,one_mul]
  unfold vpos
  linarith

theorem minus_energy (b : Bool) (p E : ℝ) (he : E<0) :
    energy (minusChart (orientation b) (p,E)) = E := by
  change p^2/2 - potential (orientation b * arg p E ^ (2/3:ℝ)) = E
  rw [potential_power,abs_mul,abs_orientation,one_mul,
    abs_of_pos (Real.rpow_pos_of_pos (neg_arg p he) _), ← Real.rpow_mul (neg_arg p he).le,
    show (2/3:ℝ)*(3/2)=1 by norm_num, Real.rpow_one]
  unfold arg
  ring

theorem minus_root (q p : ℝ) :
    arg p (energy (q,p)) ^ (2/3:ℝ) = |q| := by
  have e : arg p (energy (q,p)) = |q| ^ (3/2:ℝ) := by
    unfold arg energy
    dsimp only
    rw [potential_power]
    ring
  rw [e, ← Real.rpow_mul (abs_nonneg q),show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]

theorem plus_root (q p : ℝ) : vpos q (energy (q,p)) = |p| := by
  unfold vpos energy
  dsimp only
  rw [show 2*(p^2/2 - potential q + potential q) = p^2 by ring, Real.sqrt_sq_eq_abs]

def face (i j : Bool) : Set Plane :=
  if i then plusChart (orientation j) '' upper else minusChart (orientation j) '' lower

theorem covered (z : Plane) (hn : energy z ≠ 0) :
    z ∈ (face true true ∪ face true false) ∪ (face false true ∪ face false false) := by
  obtain ⟨q,p⟩ := z
  rcases lt_or_gt_of_ne hn with he|he
  · right
    by_cases h : 0 ≤ q
    · left
      exact ⟨(p,energy (q,p)),he,Prod.ext (by
        change 1*(arg p (energy (q,p)))^(2/3:ℝ)=q; rw [one_mul,minus_root,abs_of_nonneg h]) rfl⟩
    · right
      exact ⟨(p,energy (q,p)),he,Prod.ext (by
        change (-1)*(arg p (energy (q,p)))^(2/3:ℝ)=q; rw [minus_root,abs_of_neg (lt_of_not_ge h)]; ring) rfl⟩
  · left
    by_cases h : 0 ≤ p
    · left
      exact ⟨(q,energy (q,p)),he,Prod.ext rfl (by
        change 1*vpos q (energy (q,p))=p; rw [one_mul,plus_root,abs_of_nonneg h])⟩
    · right
      exact ⟨(q,energy (q,p)),he,Prod.ext rfl (by
        change (-1)*vpos q (energy (q,p))=p; rw [plus_root,abs_of_neg (lt_of_not_ge h)]; ring)⟩

theorem cross_separation : Disjoint (face true true ∪ face true false)
    (face false true ∪ face false false) := by
  apply Set.disjoint_left.mpr
  intro z h k
  have pos (b : Bool) : z ∈ face true b → 0 < energy z := by
    rintro ⟨⟨u,e⟩,he,rfl⟩
    rwa [plus_energy b u e he]
  have neg (b : Bool) : z ∈ face false b → energy z < 0 := by
    rintro ⟨⟨u,e⟩,he,rfl⟩
    rwa [minus_energy b u e he]
  exact (not_lt_of_ge (h.elim (pos true) (pos false)).le) (k.elim (neg true) (neg false))

theorem inside_separation (i : Bool) : Disjoint (face i true) (face i false) := by
  apply Set.disjoint_left.mpr
  cases i <;> rintro z ⟨⟨u,e⟩,he,hz⟩ ⟨⟨v,d⟩,hd,eq⟩ <;> have both := hz.trans eq.symm
  · have h : (1:ℝ) * arg u e ^ (2/3:ℝ) = -1 * arg v d ^ (2/3:ℝ) := congrArg Prod.fst both
    linarith [Real.rpow_pos_of_pos (neg_arg u he) (2/3:ℝ), Real.rpow_pos_of_pos (neg_arg v hd) (2/3:ℝ)]
  · have h : (1:ℝ) * vpos u e = -1 * vpos v d := congrArg Prod.snd both
    linarith [pos_speed u he, pos_speed v hd]


end DomeArea

/-- info: 'DomeArea.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.covered
/-- info: 'DomeArea.cross_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.cross_separation
/-- info: 'DomeArea.inside_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DomeArea.inside_separation
