import AgeBallot

/- Start with actual qubit matrices and end with the probabilities
   of a single legal test. Both histories finish with the same L
   deliveries. The older inputs and the horizons can be arbitrary. -/
noncomputable section
open Filter Matrix AgeNoise AgeChannel AgeState AgeStart AgeLayout AgeShift AgeBallot AgeTest
open scoped Topology
namespace AgeMemory
abbrev Device (r d pad : ℕ) := Box (Port r pad) (Board r d)
variable {q ε : ℝ} {r d pad L k : ℕ}

theorem prepared (r d pad : ℕ) : ∃ M : Device r d pad, density M := by
  let s := (bits r d pad).symm (fun _ => false)
  let p (a : Whole r d pad) : ℝ := if a = s then 1 else 0
  have h : coin p := fun i => by by_cases e : i = s <;> simp [p,e,Set.mem_Icc]
  exact ⟨classical p, (realize h).1, by simp [classical,trace,Matrix.diag,p,apply_ite Complex.ofReal]⟩

def result (q : ℝ) (h : ℕ → Port r pad) (b : Bool) (L n : ℕ) (M : Device r d pad) :=
  let g := circuit q r d pad
  let u := bits r d pad
  let initial := history u g q n h M
  let final := (inputs r d pad b L).foldl (fun X z => tick q u g z X) initial
  AgeTest.yes (reader q r d pad) final

def reads (q : ℝ) (h : ℕ → Port r pad) (d L : ℕ) (b : Bool) (a : ℝ) :=
  ∀ M : ℕ → Device r d pad, (∀ n, density (M n)) →
    Tendsto (fun n => result q h b L n (M n)) atTop (𝓝 a)

theorem from_past (lo : 0 < q) (hi : q < 1) (h : ℕ → Port r pad) (d : ℕ) :
    ∃ p : Whole r d pad → ℝ, AgeEcho.Law p ∧ ∀ L b, reads q h d L b (signal q p L b) := by
  obtain ⟨p,a,t⟩ := AgeEnd.continuations (bits r d pad) (circuit q r d pad) lo hi h
  exact ⟨p,a,fun L b M ok => t M ok (inputs r d pad b L) (reader q r d pad)⟩

def succeeds (q ε : ℝ) (r d pad L : ℕ) :=
  (let U := AgeNoise.unit (circuit q r d pad)
   Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
  (∃ M : Device r d pad, density M) ∧
  AgeTest.effect (reader q r d pad) ∧
  (∀ b, inputs r d pad b L =
    List.replicate (d+1) (letter r pad (true,b)) ++
    List.replicate L (letter r pad (false,false))) ∧
  ∀ h v : ℕ → Port r pad, ∃ x y : ℝ, reads q h d L true x ∧ reads q v d L false y ∧ ε < x-y

theorem success (lo : 0 < q) (hi : q < 1) (sep : AgeDepth.separates q ε d k L) (pad : ℕ) :
    succeeds q ε (AgeDepth.length k) d pad L := by
  refine ⟨AgeNoise.unitary _,prepared _ _ _,legal _ _ _ _,fun b => suffix _ _ _ b _,?_⟩
  intro h v
  obtain ⟨p,a,t⟩ := from_past lo hi h d
  obtain ⟨s,c,u⟩ := from_past lo hi v d
  exact ⟨_,_,t L true,u L false,separate sep a c⟩

theorem rate (lo : 0 < q) (hi : q < 1) (_pos : 0 < ε) (cap : ε < 1)
    {z : ℝ} (hz : 0 ≤ z) (under : z < ∑' i, AgeSeries.gain q i) :
    ∃ d K : ℕ, ∀ k ≥ K, ∃ r pad L : ℕ, Odd r ∧ pad ≤ 1 ∧
      Fintype.card (Input r pad) = k ∧
      Fintype.card (Input r pad ⊕ Site r d) = k+(d+1)*r ∧
      0 < L ∧ z < Real.log ((L:ℝ)+1)/k ∧ succeeds q ε r d pad L := by
  obtain ⟨a,K,e⟩ := AgeSeries.achieve lo hi cap hz under
  refine ⟨a,K,fun m hm => ?_⟩
  obtain ⟨odd,l,u,t,b,v,sep⟩ := e m hm
  let r := AgeDepth.length m
  let pad := m-(r+2)
  obtain ⟨f,g⟩ := AgeLayout.count r a pad
  have j : r+2+pad = m := Nat.add_sub_of_le l
  rw [j] at f g
  exact ⟨r,pad,t,odd,by unfold pad r; omega,f,g,b,v,success lo hi sep pad⟩

#print axioms prepared
#print axioms from_past
#print axioms success
#print axioms rate
end AgeMemory
