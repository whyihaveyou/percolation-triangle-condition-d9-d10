import PercolationIR.PrefixPower
import PercolationIR.PairedWindow

/-! # Passing from the three spatial prefix powers to the paired window

The estimates on the actual length-16 majorant are still analytic inputs.
The two Fourier moment inequalities, including the subtraction of the two
endpoints, follow for the true lattice law. No ordering of Fourier symbols
is used. -/
noncomputable section
open Set
namespace PercolationIR.PrefixWindow
open BoxExhaustion KernelLimit LatticeApplication SpatialWindow SpatialContinuity
open FourierWindow FourierDiagram PrefixPower PairedGain

variable {d k : ℕ} {p : unitInterval} {e : Site d}
    {a P m₁ m₂ m₃ u : ℝ} {ι : Type*} {b : Test} {x : ι → Site d} {cap : ι → ℝ}

theorem square_split {G : Type*} [AddCommGroup G] [DecidableEq G]
    {t : G → ℝ} (ht : Good t) (h0 : t 0 = 1) {v : G} (hv : v ≠ 0) :
    conv t t v - 2 * t v = conv (off t) (off t) v := by
  have ha := ht.off_good h0
  have hd := good_delta (G := G)
  have heq : delta + off t = t := by
    funext z
    simp only [Pi.add_apply, off]
    abel
  have hh : conv (delta + off t) (delta + off t) =
      delta + off t + (off t + conv (off t) (off t)) := by
    rw [conv_add_left hd ha (hd.add ha), delta_conv, conv_add_right ha hd ha, conv_delta]
  rw [heq] at hh
  rw [hh]
  simp only [Pi.add_apply, show off t v = t v by simp [off, delta, hv]]
  ring

/-- The endpoints each contribute the value at the selected neighbour. -/
theorem pair_eq (hc : (p : ℝ) < (critical d : ℝ)) (he : e ∈ directions d) :
    moment d p 2 e - 2 * realKernel d p e =
      conv (off (realKernel d p)) (off (realKernel d p)) e := by
  have hadj : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  have h0 : realKernel d p 0 = 1 := by rw [realKernel_eq, BoxExhaustion.kernel, fullTau_self]
  have hf := good_kernel hc
  have h : conv (realKernel d p) (realKernel d p) e = moment d p 2 e :=
    (hasSum_pair hf.summable (realKernel_even d p) e).tsum_eq
  rw [← h]
  exact square_split hf h0 hadj.ne.symm

theorem cubic_eq (hc : (p : ℝ) < (critical d : ℝ)) (he : e ∈ directions d) :
    let r := off (realKernel d p)
    moment d p 3 e = 3 * realKernel d p e + 3 * conv r r e + cube r e := by
  exact (hasSum_shifted (good_kernel hc).summable (realKernel_even d p) e).unique
    (lattice_split hc he)

/-- The powers of the single nonnegative spatial envelope are sufficient. -/
theorem integrals_of_prefix (hk : 0 < k) (hp : (p : ℝ) ≤ P) (hP : P ≤ 1)
    (hc : (p : ℝ) < (critical d : ℝ)) (he : e ∈ directions d)
    (hcost : 3 * (P + (1-P) * (m₁-P)) + 3 * m₂ + m₃ ≤ u)
    (h : let R := envelope d p P k
         R e ≤ m₁ ∧ conv R R e ≤ m₂ ∧ cube R e ≤ m₃) :
    moment d p 2 e - 2 * realKernel d p e ≤ m₂ ∧ moment d p 3 e ≤ u := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨hB,hU⟩ := powers_le hk hp hc
  have hv := WalkAvoid.neighbour_le hk hp hP he (M := m₁) h₁
  have hq := (hB e).trans h₂
  have hcub := (hU e).trans h₃
  rw [pair_eq hc he, cubic_eq hc he]
  exact ⟨hq, (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 3))) hcub).trans hcost⟩

/-- The first three fields agree with `PairedWindow.Inputs`. The last
uses the majorant from `WalkAvoid`, at each parameter with a closed
infrared bound, for each of the signed directions. -/
structure Inputs (b : Test) (x : ι → Site d) (cap : ι → ℝ) (a m₁ m₂ m₃ : ℝ) : Prop where
  initial : ∀ i, W d a (x i) ≤ cap i
  paired : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
    (q = a ∨ infrared d q 1.30) → Representation b d q
  spatial : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
    (q = a ∨ infrared d q 1.30) → infrared d q b.cap →
    ∃ η : ℝ, 0 < η ∧ ∀ i, W d q (x i) ≤ cap i - η
  powers : ∀ q : unitInterval, (q : ℝ) ∈ Icc a b.P → (q : ℝ) < (critical d : ℝ) →
    infrared d q 1.30 → ∀ e ∈ directions d, let R := envelope d q b.P 16
    R e ≤ m₁ ∧ conv R R e ≤ m₂ ∧ cube R e ≤ m₃

theorem toPaired (ha : 0 ≤ a) (hP : b.P ≤ 1)
    (hcost : 3 * (b.P + (1-b.P) * (m₁-b.P)) + 3 * m₂ + m₃ ≤ u)
    (h : Inputs b x cap a m₁ m₂ m₃) : PairedWindow.Inputs b x cap a m₂ u := by
  refine ⟨h.initial,h.paired,h.spatial,?_⟩
  intro q hq hc hir e he
  let p' : unitInterval := ⟨q, ha.trans hq.1, hq.2.trans hP⟩
  exact integrals_of_prefix (p := p') (k := 16) (by norm_num) hq.2 hP hc he hcost
    (h.powers p' hq hc hir e he)

theorem nine (h : Inputs row9 (id : Site 9 → Site 9) cap9 (1/17)
    0.06541305 0.02838761 0.08476043) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 := by
  apply PairedWindow.nine
  exact toPaired (by norm_num) checked_nine.hp.le (by norm_num [Test.P, row9, pairedNine]) h

theorem ten (h : Inputs row10 (fun z : Outside10 => z.val) (fun _ => 0.046) (1/19)
    0.05818372 0.02092135 0.04640206) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 := by
  apply PairedWindow.ten
  exact toPaired (by norm_num) checked_ten.hp.le (by norm_num [Test.P, row10, pairedTen]) h

end PercolationIR.PrefixWindow
