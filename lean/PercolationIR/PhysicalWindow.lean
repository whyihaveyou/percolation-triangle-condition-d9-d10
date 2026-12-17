import PercolationIR.OrbitPhase7
import PercolationIR.PrefixWindow

/-!
# Physical columns and a single neighbouring displacement

At fixed parameter the two families of columns are chosen before the frequency.
The three spatial powers are needed at just one neighbour. We transfer the
resulting integral inequalities using the symmetry of the actual Bernoulli
kernel, without any assumption of symmetry on the envelope or on the columns.
The spatial improvement remains a separate hypothesis: the frequency argument
alone does not bound the positive second moment needed for differentiation.
-/
noncomputable section
open Set
namespace PercolationIR.PhysicalWindow
open BoxExhaustion KernelLimit LatticeApplication SpatialWindow SpatialContinuity
open PairedGain OrbitPhase7 FourierWindow FourierDiagram PrefixPower
variable {d : ℕ} {ι : Type*} {b : Test} {x : ι → Site d} {cap : ι → ℝ}
    {a m₁ m₂ m₃ u : ℝ} {p : unitInterval} {i : Fin d} {e : Site d}

theorem move_axis (i : Fin d) (he : e ∈ directions d) :
    ∃ o : Orbit d, signedSite o (axis i) = e := by
  rcases (mem_directions e).mp he with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · refine ⟨(Equiv.swap i j, fun _ => false), ?_⟩
    simp [signed_axis]
  · refine ⟨(Equiv.swap i j, fun _ => true), ?_⟩
    simp [signed_axis]

theorem conv_signed (o : Orbit d) {f g : Site d → ℝ}
    (hf : ∀ z, f (signedSite o z) = f z) (hg : ∀ z, g (signedSite o z) = g z)
    (z : Site d) : conv f g (signedSite o z) = conv f g z := by
  unfold conv
  rw [← (signedSite o).toEquiv.tsum_eq (fun y => f y * g (signedSite o z - y))]
  refine tsum_congr fun y => ?_
  change f (signedSite o y) * g (signedSite o z - signedSite o y) = _
  rw [← map_sub, hf, hg]

/-- The two Fourier coefficients are full spatial convolution powers.
Only the true subcritical two-point function is transformed. -/
theorem integral_transport (hc : (p : ℝ) < (critical d : ℝ)) (o : Orbit d) (v : Site d) :
    moment d p 2 (signedSite o v) - 2 * realKernel d p (signedSite o v) =
      moment d p 2 v - 2 * realKernel d p v ∧
    moment d p 3 (signedSite o v) = moment d p 3 v := by
  have hs := good_kernel hc
  have hs₂ (z : Site d) : moment d p 2 z = conv (realKernel d p) (realKernel d p) z :=
    (hasSum_pair hs.summable (realKernel_even d p) z).tsum_eq.symm
  have hs₃ (z : Site d) : moment d p 3 z = cube (realKernel d p) z :=
    (hasSum_shifted hs.summable (realKernel_even d p) z).unique (shifted_hasSum hs z)
  have h := realKernel_signed o p
  have hh := conv_signed o h h
  constructor
  · rw [hs₂, hs₂ v, hh, h]
  · rw [hs₃, hs₃ v]
    exact conv_signed o hh h v

/-- The input bounds can be checked at one fixed lattice neighbour. -/
theorem one_neighbour (hp : (p : ℝ) ≤ b.P) (hP : b.P ≤ 1)
    (hc : (p : ℝ) < (critical d : ℝ))
    (hcost : 3 * (b.P + (1-b.P) * (m₁-b.P)) + 3 * m₂ + m₃ ≤ u)
    (h : let R := envelope d p b.P 16
         R (axis i) ≤ m₁ ∧ conv R R (axis i) ≤ m₂ ∧ cube R (axis i) ≤ m₃)
    (he : e ∈ directions d) :
    moment d p 2 e - 2 * realKernel d p e ≤ m₂ ∧ moment d p 3 e ≤ u := by
  obtain ⟨o,rfl⟩ := move_axis i he
  obtain ⟨h₂,h₃⟩ := integral_transport hc o (axis i)
  rw [h₂,h₃]
  have hi : axis i ∈ directions d := (mem_directions _).mpr (.inl ⟨i,rfl⟩)
  exact PrefixWindow.integrals_of_prefix (k := 16) (by norm_num) hp hP hc hi hcost h

/-- The unaveraged columns include the factor μ in their exit entries. -/
structure Inputs (b : Test) (x : ι → Site d) (cap : ι → ℝ) (i : Fin d)
    (a m₁ m₂ m₃ : ℝ) : Prop where
  initial : ∀ j, W d a (x j) ≤ cap j
  columns : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ j, W d q (x j) ≤ cap j) →
    (q = a ∨ infrared d q 1.30) → ∃ μ : ℝ, ∃ I J : Type,
      ∃ v : Columns d I q, ∃ w : Columns d J q, Columns.Physical b μ v w
  spatial : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ j, W d q (x j) ≤ cap j) →
    (q = a ∨ infrared d q 1.30) → infrared d q b.cap →
    ∃ η : ℝ, 0 < η ∧ ∀ j, W d q (x j) ≤ cap j - η
  powers : ∀ q : unitInterval, (q : ℝ) ∈ Icc a b.P → (q : ℝ) < (critical d : ℝ) →
    infrared d q 1.30 → let R := envelope d q b.P 16
    R (axis i) ≤ m₁ ∧ conv R R (axis i) ≤ m₂ ∧ cube R (axis i) ≤ m₃

theorem toPaired (ha : 0 ≤ a) (hd : 1 < (d:ℝ)) (hn : b.n = 2*d)
    (hvar : b.c = 2*d/((d:ℝ)-1)) (hb : b.Checked)
    (hcost : 3 * (b.P + (1-b.P) * (m₁-b.P)) + 3 * m₂ + m₃ ≤ u)
    (h : Inputs b x cap i a m₁ m₂ m₃) : PairedWindow.Inputs b x cap a m₂ u := by
  refine ⟨h.initial,?_,h.spatial,?_⟩
  · intro q hq hc hw hir
    obtain ⟨μ,I,J,v,w,H⟩ := h.columns q hq hc hw hir
    exact Columns.physical_representation hd hn hvar hb hq.2 H
  · intro q hq hc hir e he
    let p' : unitInterval := ⟨q, ha.trans hq.1, hq.2.trans hb.hp.le⟩
    exact one_neighbour (p := p') (b := b) (i := i) hq.2 hb.hp.le hc hcost
      (h.powers p' hq hc hir) he

theorem nine (h : Inputs row9 (id : Site 9 → Site 9) cap9 0 (1/17)
    0.06541305 0.02838761 0.08476043) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 := by
  apply PairedWindow.nine
  exact toPaired (by norm_num) (by norm_num) (by norm_num [Test.n,row9,pairedNine])
    (by norm_num [row9]) checked_nine (by norm_num [Test.P,row9,pairedNine]) h

theorem ten (h : Inputs row10 (fun z : Outside10 => z.val) (fun _ => 0.046) 0 (1/19)
    0.05818372 0.02092135 0.04640206) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 := by
  apply PairedWindow.ten
  exact toPaired (by norm_num) (by norm_num) (by norm_num [Test.n,row10,pairedTen])
    (by norm_num [row10]) checked_ten (by norm_num [Test.P,row10,pairedTen]) h

end PercolationIR.PhysicalWindow
