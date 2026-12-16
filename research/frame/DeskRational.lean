import DeskDiscount
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
open Matrix Polynomial Filter Real DeskRate DeskPolicy DeskDiscount
open scoped Topology
namespace DeskRational

theorem sign (a : ℝ) (p : ℝ[X]) (nz : p ≠ 0) :
    (∀ᶠ b in 𝓝[>] a, 0 < p.eval b) ∨ (∀ᶠ b in 𝓝[>] a, p.eval b < 0) := by
  obtain ⟨g,h,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz a
  have ge : g.eval a ≠ 0 := fun he => nd (dvd_iff_isRoot.mpr he)
  have t : Tendsto (fun x => g.eval x) (𝓝[>] a) (𝓝 (g.eval a)) :=
    g.continuousAt.mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne ge with neg|pos
  · right
    filter_upwards [t.eventually (gt_mem_nhds neg), self_mem_nhdsWithin] with b hb ha
    rw [h,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr ha) _) hb
  · left
    filter_upwards [t.eventually (lt_mem_nhds pos), self_mem_nhdsWithin] with b hb ha
    rw [h,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_pos (pow_pos (sub_pos.mpr ha) _) hb

theorem localLaw (a : ℝ) (p : ℝ[X]) (ok : ∃ᶠ b in 𝓝[>] a, 0 ≤ p.eval b) :
    ∀ᶠ b in 𝓝[>] a, 0 ≤ p.eval b := by
  by_cases hz : p = 0
  · simp [hz]
  rcases sign a p hz with up|down
  · exact up.mono fun _ h => h.le
  obtain ⟨b,v,x⟩ := (ok.and_eventually down).exists
  exact (not_lt_of_ge v x).elim

variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable (D : Finset S) (f : I → S → S) (k : I → ℕ) (p : S → Option I)

def table : Matrix S S ℝ := Matrix.of fun y x =>
  match p y with
  | none => if x = y then 1 else 0
  | some i => if f i x = y then 1 / (k i : ℝ) else 0

omit [Fintype I] in
theorem readRow (w : S → ℝ) (y : S) :
    (table f k p *ᵥ w) y = pick f k y (p y) w := by
  simp only [mulVec, dotProduct, table, of_apply]
  cases p y with
  | none => simp [pick]
  | some i =>
    simp [pick,DeskPolicy.row,Finset.mul_sum,Finset.sum_filter,mul_comm,div_eq_mul_inv]

def num : S → ℝ[X] :=
  (table f k p).charmatrix.adjugate *ᵥ (fun y => C (seed D f k y))

theorem cramer {b : ℝ} {w : S → ℝ} (sol : Solves D f k b p w) (y : S) :
    (num D f k p y).eval b = (table f k p).charpoly.eval b * w y := by
  let M := table f k p
  have eq : (Matrix.scalar S b - M) *ᵥ w = seed D f k := by
    rw [sub_mulVec,scalar_apply,← smul_one_eq_diagonal,smul_mulVec,one_mulVec]
    funext s
    change b * w s - (table f k p *ᵥ w) s = _
    rw [readRow,(sol.2.2 s).1,add_sub_cancel_left]
  have aux : M.charmatrix.map (evalRingHom b) = Matrix.scalar S b - M := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [*]
  change evalRingHom b ((M.charmatrix.adjugate *ᵥ _) y) = M.charpoly.eval b * w y
  rw [RingHom.map_mulVec,← RingHom.mapMatrix_apply,RingHom.map_adjugate,RingHom.mapMatrix_apply,aux,
    show evalRingHom b ∘ (fun y => C (seed D f k y)) = seed D f k by ext; simp,
    ← eq,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,eval_charpoly]
  rfl

def testRow (y : S) (i : Option I) (u : S → ℝ[X]) : ℝ[X] :=
  match i with
  | none => u y
  | some a => (∑ x ∈ Finset.univ.filter (fun x => f a x = y), u x) * C (k a : ℝ)⁻¹

omit [Fintype I] in
theorem readPoly (y : S) (i : Option I) (u : S → ℝ[X]) (b : ℝ) :
    (testRow f k y i u).eval b = pick f k y i (fun x => (u x).eval b) := by
  cases i with
  | none => rfl
  | some a => simp [testRow, pick, DeskPolicy.row, eval_finset_sum, div_eq_mul_inv]

omit [Fintype I] in
theorem multiply (y : S) (i : Option I) (w : S → ℝ) (d : ℝ) :
    pick f k y i (fun x => d * w x) = d * pick f k y i w := by
  cases i with
  | none => rfl
  | some a => simp [pick,DeskPolicy.row,← Finset.mul_sum,mul_div_assoc]

theorem vanish (a : ℝ) (p : ℝ[X]) (ok : ∃ᶠ b in 𝓝[>] a, p.eval b = 0) :
    p = 0 := by
  by_contra h
  rcases sign a p h with up|down
  · obtain ⟨_,v,x⟩ := (ok.and_eventually up).exists
    exact x.ne v.symm
  · obtain ⟨_,v,x⟩ := (ok.and_eventually down).exists
    exact x.ne v

structure Sheet (a : ℝ) (d : ℝ[X]) (u : S → ℝ[X]) : Prop where
  monicBound : d.natDegree ≤ Fintype.card S
  positive : ∀ᶠ b in 𝓝[>] a, 0 < d.eval b
  support : ∀ y, seed D f k y = 0 → u y = 0
  nonneg : ∀ y, ∀ᶠ b in 𝓝[>] a, 0 ≤ (u y).eval b
  exactRow : ∀ y, X * u y = testRow f k y (p y) u + d * C (seed D f k y)
  beats : ∀ y i, ∀ᶠ b in 𝓝[>] a,
    0 ≤ (testRow f k y (p y) u - testRow f k y i u).eval b

theorem convertSheet (a : ℝ) (d : ℝ[X]) (u : S → ℝ[X])
    (deg : d.natDegree ≤ Fintype.card S)
    (pd : ∀ᶠ b in 𝓝[>] a, 0 < d.eval b)
    (ok : ∃ᶠ b in 𝓝[>] a, ∃ w, Solves D f k b p w ∧
      ∀ y, (u y).eval b = d.eval b * w y) :
    Sheet D f k p a d u := by
  refine ⟨deg,pd,?_,?_,?_,?_⟩
  · intro y dead
    apply vanish a
    exact ok.mono fun b ⟨w,h,e⟩ => by rw [e,h.2.1 y dead,mul_zero]
  · intro y
    apply localLaw
    exact (ok.and_eventually pd).mono fun b ⟨⟨w,h,e⟩,hb⟩ => by
      rw [e]; exact mul_nonneg hb.le (h.1 y)
  · intro y
    apply sub_eq_zero.mp
    apply vanish a
    apply ok.mono
    rintro b ⟨w,h,e⟩
    rw [eval_sub,eval_mul,eval_X,eval_add,readPoly,eval_mul,eval_C,e,
      show (fun x => (u x).eval b) = fun x => d.eval b * w x from funext e, multiply]
    rw [mul_left_comm, (h.2.2 y).1]
    ring
  · intro y i
    apply localLaw
    apply (ok.and_eventually pd).mono
    rintro b ⟨⟨w,h,e⟩,hb⟩
    rw [eval_sub,readPoly,readPoly,
      show (fun x => (u x).eval b) = fun x => d.eval b * w x from funext e, multiply,multiply]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ((h.2.2 y).2 i) hb.le)

theorem stationary (pos : ∀ a, 0 < k a) (start : D.Nonempty)
    {c : ℝ} (e : Rate D f k c) :
    ∃ p d u, Sheet D f k p (exp c) d u := by
  obtain ⟨q,freq⟩ := recurring D f k pos start e
  let M := table f k q
  have deg : M.charpoly.natDegree ≤ Fintype.card S := M.charpoly_natDegree_eq_dim.le
  rcases sign (exp c) M.charpoly M.charpoly_monic.ne_zero with up|down
  · exact ⟨q,_,_, convertSheet D f k q _ _ (num D f k q) deg up
      (freq.mono fun b ⟨w,h⟩ => ⟨w,h,cramer D f k q h⟩)⟩
  · refine ⟨q,-M.charpoly,fun y => -num D f k q y,convertSheet D f k q _ _ _
      (by simp) (down.mono fun b h => by simpa using h) ?_⟩
    apply freq.mono
    rintro b ⟨w,h⟩
    exact ⟨w,h,fun y => by simp [cramer D f k q h,M]⟩

end DeskRational
#print axioms DeskRational.sign
#print axioms DeskRational.localLaw
#print axioms DeskRational.readRow
#print axioms DeskRational.cramer
#print axioms DeskRational.readPoly
#print axioms DeskRational.multiply
#print axioms DeskRational.vanish
#print axioms DeskRational.convertSheet
#print axioms DeskRational.stationary
