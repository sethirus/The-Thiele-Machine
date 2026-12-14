import ReadLoss

/- The whole multi-step channel has the three properties used to choose
   a final test. No intermediate reader or return message is allowed. -/
noncomputable section
open Matrix Real Finset WireNoise SignalSize SignalChain SignalDelivery ReadPair ReadAllowance
open scoped MatrixOrder ComplexOrder
namespace ReadBlock
variable {n : ℕ}

theorem channel {q : ℝ} (lo : 0 < q) (hi : q < 1)
    (P : ℕ → Table n → Table n) (L : ℕ)
    (d : ∀ i < L, ∃ b, Delivery (P i) b) :
    let N := fun X => trajectory n q P X L
    (∀ {Y}, Matrix.PosSemidef Y → (N Y).PosSemidef) ∧
    (∀ Y, avg (N Y) = avg Y) ∧ (∀ A B, N (A-B) = N A - N B) := by
  induction L with
  | zero => exact ⟨fun h => h,fun _ => rfl, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ih fun j l => d j (by omega)
    obtain ⟨_,m⟩ := d i (by omega)
    refine ⟨fun y => WashLimits.positive (actual n) (m.pos (a y)) lo.le hi.le, ?_, ?_⟩
    · intro Y
      exact (SignalSigns.same (actual n) q _).trans ((m.trace _).trans (b Y))
    · intro A B
      have law := (WashProduct.laws (actual n)).2 q
      have neg (Z : Table n) : noise n q (-Z) = -noise n q Z := by
        simpa using law.scale (-1) Z
      change trajectory n q P (A-B) (i+1) = trajectory n q P A (i+1) - trajectory n q P B (i+1)
      simp only [trajectory, c, m.sub]
      rw [sub_eq_add_neg,law.sum,neg,sub_eq_add_neg]

def charge (ε p : ℝ) := ε * 2 ^ (-1/p)
def extra (ε w : ℝ) := w - 2*log (ε/2)
def last (q p : ℝ) (t : ℕ) := (1-exponent q p t)/exponent q p t

theorem factor {ε : ℝ} (a : 0 < ε) (p w c B : ℝ) :
    SignalStep.charge ε p B * exp (-B*w) * exp (-c) =
      charge ε p * exp (-(c + B * extra ε w)) := by
  rw [SignalStep.charge,charge,extra,rpow_def_of_pos (by positivity : 0 < ε/2)]
  simp only [mul_assoc,← exp_add]
  apply congrArg (fun x => ε * (2 ^ (-1/p) * exp x))
  ring

theorem loss {q ε p w : ℝ} (lo : 0 < q) (hi : q < 1)
    (hp : 0 < p) (cap : p < 1-q^2) (ep : 0 < ε)
    (P : ℕ → Table n → Table n) (c : ℕ → ℝ) (t : ℕ)
    (d : ∀ i ≤ t, ∃ b, Delivery (P i) b)
    (f : ∀ i ≤ t, Pays (P i) (exponent q p (t-i)) (c i))
    {X : Table n} (x : X.IsHermitian) (tr : avg X = 0)
    (live : ε ≤ amt X) (size : sqr X ≤ exp w) :
    charge ε p * exp (-((∑ i ∈ range (t+1), c i) + last q p t * extra ε w)) ≤
      amt X - amt (trajectory n q P X (t+1)) := by
  obtain ⟨pos,same,sub⟩ := channel lo hi P (t+1) (fun i l => d i (by omega))
  have r := rangePower lo hi hp cap t
  rw [← factor ep]
  exact ReadLoss.error _ pos same sub x tr ep live size hp (by nlinarith) r.1 r.2.1
    (fun h g => reading lo hi hp cap P h g c t d f)

end ReadBlock
#print axioms ReadBlock.channel
#print axioms ReadBlock.factor
#print axioms ReadBlock.loss
