import DeskSeries

/- For each table compare its resolvent applied to the column of ones.
   The largest pole order is exactly one plus the rounded degree. -/
noncomputable section
open DeskPolicy DeskRate DeskDiscount DeskGrowth DeskWave DeskShape DeskSeries
open DeskResolvent DeskRational OutsideRoom Finset Real Filter
open scoped Topology
namespace DeskPole
variable {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
variable {D : Finset S} {f : I → S → S} {k : I → ℕ}
  {p : S → Option I} {d : ℕ} {C : ℕ → S → ℝ} {R : S → ℝ} {c : ℝ}

theorem upper (pos : ∀ i, 0 < k i) (start : D.Nonempty) (e : Rate D f k c)
    (h : Shape D f k (exp c) p d C R) (q : S → Option I) :
    ∀ᶠ b in 𝓝[>] (exp c), ∀ y, 0 ≤ response D f k q b y ∧
      (b-exp c)^(d+1) * response D f k q b y ≤
        col (exp c) (b-exp c) d C y + (b-exp c)^(d+1) * R y := by
  let a := exp c
  have pa := exp_pos c
  have lo := Real.one_le_exp_iff.mpr (DeskRate.nn D f k e)
  filter_upwards [source D f k (exp c) lo q,self_mem_nhdsWithin] with b eq lt
  obtain ⟨dead,step⟩ := eq
  have positive (y) : 0 ≤ response D f k q b y := by
    refine comparison D f k pos start e lt (trim D f k q) (fun _ => 0)
      (response D f k q b) (fun s z => le_of_eq (dead s z).symm) ?_ y
    intro s z
    rw [step]
    cases trim D f k q s <;> simp [DeskResolvent.unit,z,pick,DeskPolicy.row]
  let x := b-a
  have px : 0 < x := sub_pos.mpr lt
  let T := x^(d+1)
  have pt : 0 < T := pow_pos px _
  have bx : b = a+x := by unfold x; ring
  intro y
  refine ⟨positive y, comparison D f k pos start e lt (trim D f k q)
    (fun s => T * response D f k q b s) (fun s => col a x d C s + T * R s) ?_ ?_ y⟩
  · intro s z
    dsimp only
    rw [dead s z,mul_zero]
    exact add_nonneg (sum_nonneg fun j _ => mul_nonneg
      (by unfold weight a; positivity) (h.lo _ _)) (mul_nonneg pt.le (h.base _))
  · intro s z
    have unit : (1:ℝ) ≤ seed D f k s := by
      unfold seed at z ⊢
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (show need D f k _ s ≠ 0 by exact_mod_cast z)
    rw [multiply,combine,multiply,mul_left_comm,step,DeskResolvent.unit,if_neg z]
    have row := DeskSeries.best h pa px s (trim D f k q s)
    have sum : b * col a x d C s =
        pick f k s (p s) (col a x d C) + T * C 0 s := by
      rw [bx]; exact weighted h x s
    have margin := mul_le_mul_of_nonneg_left (h.spare s (trim D f k q s)) pt.le
    have extra := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_of_lt (show a < b from lt)) (h.base s)) pt.le
    have help := mul_le_mul_of_nonneg_left unit pt.le
    change pick f k s _ (col a x d C) ≤ pick f k s _ (col a x d C) at row
    linarith only [row,sum,margin,extra,help]

theorem lower (pos : ∀ i, 0 < k i) (start : D.Nonempty) (e : Rate D f k c)
    (h : Shape D f k (exp c) p d C R) (K : ℝ) (limit : ∀ y, C 0 y ≤ K) :
    ∀ᶠ b in 𝓝[>] (exp c), ∀ y, col (exp c) (b-exp c) d C y ≤
      K * ((b-exp c)^(d+1) * response D f k p b y) := by
  have lo := Real.one_le_exp_iff.mpr (DeskRate.nn D f k e)
  filter_upwards [source D f k (exp c) lo p,self_mem_nhdsWithin] with b eq lt
  obtain ⟨dead,step⟩ := eq
  let x := b-exp c
  have px : 0 < x := sub_pos.mpr lt
  let T := x^(d+1)
  have pt : 0 < T := pow_pos px _
  have bx : b = exp c+x := by unfold x; ring
  apply comparison D f k pos start e lt p (col (exp c) x d C)
    (fun s => K * (T * response D f k p b s))
  · intro y z
    rw [dead y z,mul_zero,mul_zero]
    exact le_of_eq (sum_eq_zero fun j hj => by
      rw [h.support y z j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_zero])
  · intro y z
    have sum : b * col (exp c) x d C y =
        pick f k y (p y) (col (exp c) x d C) + T * C 0 y := by
      rw [bx]; exact weighted h x y
    have hit := step y
    rw [trim,if_neg z,DeskResolvent.unit,if_neg z] at hit
    rw [sum,multiply,multiply,mul_left_comm b K,mul_left_comm b T,hit]
    linarith only [mul_le_mul_of_nonneg_left (limit y) pt.le]

/-- Pole order on the right. Each coordinate is a quotient of polynomials
by construction. The lower bound applies to one fixed policy and place. -/
def Order (D : Finset S) (f : I → S → S) (k : I → ℕ) (a : ℝ) (n : ℕ) :=
  (∃ K > (0:ℝ), ∀ q y, ∀ᶠ b in 𝓝[>] a,
      (b-a)^n * |response D f k q b y| ≤ K) ∧
  (∃ p y, ∃ l > (0:ℝ), ∀ᶠ b in 𝓝[>] a,
      l ≤ (b-a)^n * response D f k p b y)

theorem order (pos : ∀ i, 0 < k i) (start : D.Nonempty) (e : Rate D f k c)
    (h : Shape D f k (exp c) p d C R) :
    Order D f k (exp c) (d+1) := by
  have pa := exp_pos c
  obtain ⟨K,kp,limits⟩ := DeskSeries.constant h pa
  have l : ∀ y, C 0 y ≤ K := fun y => (limits 1 one_pos le_rfl y).2.2
  have small : ∀ᶠ b in 𝓝[>] (exp c), 0 < b-exp c ∧ b-exp c ≤ 1 := by
    apply (nhdsGT_basis (exp c)).eventually_iff.mpr
    exact ⟨exp c+1,by linarith,fun b ⟨u,v⟩ => ⟨sub_pos.mpr u,by linarith⟩⟩
  constructor
  · refine ⟨K,kp,fun q y => ?_⟩
    filter_upwards [upper pos start e h q,small] with b hb hx
    rw [abs_of_nonneg (hb y).1]
    exact (hb y).2.trans (limits _ hx.1 hx.2 y).2.1
  · obtain ⟨y,hy⟩ := h.top
    refine ⟨p,y,(exp c)^d * C d y / K,by positivity,?_⟩
    filter_upwards [lower pos start e h K l,small] with b hb hx
    exact (div_le_iff₀' kp).mpr ((limits _ hx.1 hx.2 y).1.trans (hb y))

theorem unique {a : ℝ} {m n : ℕ} (h : Order D f k a m) (g : Order D f k a n) :
    m = n := by
  have le {i j : ℕ} (u : Order D f k a i) (v : Order D f k a j) : j ≤ i := by
    obtain ⟨K,kp,hi⟩ := u.1
    obtain ⟨q,y,l,lp,lo⟩ := v.2
    by_contra! lt
    obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
    have sm : ∀ᶠ b in 𝓝[>] a, 0 < b-a ∧ b-a < l/K ∧ b-a ≤ 1 := by
      apply (nhdsGT_basis a).eventually_iff.mpr
      refine ⟨a+min (l/K) 1,lt_add_of_pos_right _ (lt_min (by positivity) one_pos),?_⟩
      intro b hb
      have z := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hb.2)
      exact ⟨sub_pos.mpr hb.1,z.1,z.2.le⟩
    obtain ⟨b,hb,lb,pb,gap,near⟩ := ((hi q y).and (lo.and sm)).exists
    have t := (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg pb.le i)).trans hb
    rw [eq,pow_add,pow_succ] at lb
    have e := mul_le_mul_of_nonneg_left t (show 0 ≤ (b-a)*(b-a)^r by positivity)
    have less := (lt_div_iff₀ kp).mp gap
    have rem := mul_le_of_le_one_right (show 0 ≤ (b-a)*K by positivity) (pow_le_one₀ (n := r) pb.le near)
    linarith only [e,lb,less,rem]
  exact le_antisymm (le g h) (le h g)

theorem rule (pos : ∀ i, 0 < k i) (start : D.Nonempty) :
    ∃ (a : ℝ) (d : ℕ) (A B : ℝ),
      IsGreatest {b : ℝ | ∃ μ : ℂ, DeskSpectrum.Root D f k μ ∧ b = ‖μ‖} a ∧
      Order D f k a (d+1) ∧ d < Fintype.card S ∧ 0 < A ∧ 0 < B ∧
      ∀ t ≥ d + Fintype.card S,
        (width D f k t : ℝ) ≤ DeskGrowth.scale a d t * A ∧
        DeskGrowth.scale a d t ≤ B * (width D f k t : ℝ) := by
  obtain ⟨c,e⟩ := exists_rate D f k pos start
  obtain ⟨p,d,C,R,h⟩ := shape D f k pos start e
  obtain ⟨A,B,pa,pb,bounds⟩ := h.scale
  exact ⟨exp c,d,A,B,DeskSpectrum.maximum D f k pos start e,order pos start e h,
    h.dim,pa,pb,bounds⟩

end DeskPole
#print axioms DeskPole.upper
#print axioms DeskPole.lower
#print axioms DeskPole.order
#print axioms DeskPole.unique
#print axioms DeskPole.rule
