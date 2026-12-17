import PercolationIR.PairedGain
import PercolationIR.FourierWindow

/-! The paired representation, spatial estimates and two Fourier integrals
are the outstanding inputs. The estimates act on the actual lattice law. -/
noncomputable section
open Set
namespace PercolationIR.PairedWindow
open BoxExhaustion KernelLimit LatticeApplication FourierContinuity SpatialContinuity
open SpatialWindow PairedGain

variable {d : ℕ} {ι : Type*} {b : Test} {a m u : ℝ}
    {x : ι → Site d} {cap : ι → ℝ}

/-- Each hypothesis is local in the parameter. At the starting point `a`
the paired representation must hold without an a priori infrared bound. -/
structure Inputs (b : Test) (x : ι → Site d) (cap : ι → ℝ) (a m u : ℝ) : Prop where
  initial : ∀ i, W d a (x i) ≤ cap i
  paired : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
    (q = a ∨ infrared d q 1.30) → Representation b d q
  spatial : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
    (q = a ∨ infrared d q 1.30) → infrared d q b.cap →
    ∃ η : ℝ, 0 < η ∧ ∀ i, W d q (x i) ≤ cap i - η
  integrals : ∀ q ∈ Icc a b.P, q < (critical d : ℝ) → infrared d q 1.30 →
    ∀ e ∈ directions d, FourierWindow.moment d q 2 e - 2 * realKernel d q e ≤ m ∧
      FourierWindow.moment d q 3 e ≤ u

/-- The uniform strict frequency improvement is supplied by the paired test. -/
theorem bounds (hb : b.Checked) (hL : b.cap < 1.30) (h : Inputs b x cap a m u) :
    FourierWindow.Bounds x cap a b.P m u :=
  ⟨h.initial, PairedGain.window_gain hb hL h.paired h.spatial, h.integrals⟩

/-- Nine-dimensional conditional application, with the sharper triangle constant. -/
theorem nine (h : Inputs row9 (id : Site 9 → Site 9) cap9 (1/17) 0.02838761 0.365189) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 := by
  apply FourierWindow.nine
  have h' := bounds checked_nine (cap_nine.trans (by norm_num)) h
  rw [show row9.P = 3/50 by norm_num [Test.P, row9, pairedNine]] at h'
  exact h'

/-- The bound on ten-dimensional W excludes both zero and the nearest neighbours. -/
theorem ten (h : Inputs row10 (fun z : Outside10 => z.val) (fun _ => 0.046)
    (1/19) 0.02092135 0.283037) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 := by
  apply FourierWindow.ten
  exact bounds checked_ten (cap_ten.trans (by norm_num)) h

end PercolationIR.PairedWindow
