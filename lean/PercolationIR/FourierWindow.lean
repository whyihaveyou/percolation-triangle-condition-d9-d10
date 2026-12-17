import PercolationIR.FourierDiagram
import PercolationIR.SpatialWindow
import PercolationIR.ShiftWindow

/-! # Integral forms of the conditional lattice applications

The integration variable is in cycles per step. No assertion of subcritical
summability is needed from the user of either criterion. The uniform cubic
bound is equivalent to the finite shifted tests, including the endpoints.
-/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace PercolationIR.FourierWindow
open BoxExhaustion KernelLimit LatticeApplication FourierDiagram FourierContinuity
open SpatialWindow SpatialContinuity

variable {d : ℕ} {p a P m u : ℝ} {ι : Type*} {x : ι → Site d} {cap : ι → ℝ}

def moment (d : ℕ) (p : ℝ) (j : ℕ) (e : Site d) : ℝ :=
  ∫ v in zone d, f d p (freq v) ^ j * wave e v

def Cubic (d : ℕ) (a P u : ℝ) : Prop :=
  ∀ p ∈ Icc a P, p < (critical d : ℝ) → ∀ e ∈ directions d, moment d p 3 e ≤ u

theorem cubic_iff (ha : 0 ≤ a) : Cubic d a P u ↔ ShiftWindow.Shifted d a P u := by
  constructor
  · intro h p hp hc e he F
    exact (kernel_shifted_le (LatticeSharp.real_summable (ha.trans hp.1) hc) e F).trans
      (h p hp hc e he)
  · intro h p hp hc e he
    have ht := LatticeSharp.real_summable (ha.trans hp.1) hc
    have hlim : Tendsto (fun F : Finset (Site d × Site d) =>
        ∑ xy ∈ F, shiftedTriangleTerm (realKernel d p) e xy) atTop (𝓝 (moment d p 3 e)) :=
      hasSum_shifted ht (realKernel_even d p) e
    exact le_of_tendsto hlim (Eventually.of_forall (h p hp hc e he))

theorem nine_cubic (h : Cubic 9 (1/17) (3/50) 0.36520) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.428313 :=
  ShiftWindow.nine_full ((cubic_iff (by norm_num)).mp h)

theorem ten_cubic (h : Cubic 10 (1/19) 0.053978375397 0.285) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.326184 :=
  ShiftWindow.ten_full ((cubic_iff (by norm_num)).mp h)

/-- The improved triangle constants also use the quadratic coefficient
with the two exact endpoint terms removed. The gain at the initial value
is required without a closed Fourier hypothesis. -/
structure Bounds (x : ι → Site d) (cap : ι → ℝ) (a P m u : ℝ) : Prop where
  initial : ∀ i, W d a (x i) ≤ cap i
  gain : ∀ p ∈ Icc a P, p < (critical d : ℝ) → (∀ i, W d p (x i) ≤ cap i) →
    (p = a ∨ infrared d p 1.30) → ∃ ε : ℝ, 0 < ε ∧ infrared d p (1.30 - ε) ∧
      ∀ i, W d p (x i) ≤ cap i - ε
  integrals : ∀ p ∈ Icc a P, p < (critical d : ℝ) → infrared d p 1.30 →
    ∀ e ∈ directions d, moment d p 2 e - 2 * realKernel d p e ≤ m ∧ moment d p 3 e ≤ u

theorem spatial (ha : 0 ≤ a) (h : Bounds x cap a P m u) : Estimates x cap a P m u := by
  refine ⟨h.initial, h.gain, ?_, ?_⟩
  · intro p hp hc hir e he S h0 hE
    let q : unitInterval := ⟨p, ha.trans hp.1, hc.le.trans (critical d).property.2⟩
    have ht : Summable (realKernel d q) := LatticeSharp.real_summable (ha.trans hp.1) hc
    have hadj : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
    exact (kernel_pair_le ht hadj.ne.symm S h0 hE).trans (h.integrals p hp hc hir e he).1
  · intro p hp hc hir e he F
    exact (kernel_shifted_le (LatticeSharp.real_summable (ha.trans hp.1) hc) e F).trans
      (h.integrals p hp hc hir e he).2

theorem nine (h : Bounds (id : Site 9 → Site 9) cap9 (1/17) (3/50) 0.02838761 0.365189) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 :=
  SpatialWindow.nine (spatial (by norm_num) h)

theorem ten (h : Bounds (fun z : Outside10 => z.val) (fun _ => 0.046)
    (1/19) 0.053978375397 0.02092135 0.283037) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 :=
  SpatialWindow.ten (spatial (by norm_num) h)

end PercolationIR.FourierWindow
