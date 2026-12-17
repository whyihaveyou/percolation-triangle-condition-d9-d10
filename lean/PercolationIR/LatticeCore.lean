import PercolationIR.BernoulliCluster
import PercolationIR.KernelLimit
import PercolationIR.StarLimit
import PercolationIR.WindowComparison

/-! Concrete model for Section 7. All observable functions refer to the same
nearest-neighbour lattice and the product probability of open bonds.
This module contains the observables, sharpness input and divergence. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical ENNReal
namespace PercolationIR.LatticeApplication
open BoxExhaustion BernoulliCluster KernelLimit

/-- Infimum in the complete lattice [0,1]. -/
def critical (d : ℕ) : unitInterval := sInf {p : unitInterval | 0 < theta d p}

/-- The expected number of sites in the cluster, allowing infinity. -/
def expectedVolume (d : ℕ) (p : unitInterval) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' x : Site d, ({ω | x ∈ cluster d ω 0} : Set (Ω d)).indicator (1 : Ω d → ℝ≥0∞) ω ∂μ d p

/-- The real-valued susceptibility is used only where the two-point series
converges. At an infinite expectation its real projection equals zero. -/
def susceptibility (d : ℕ) (p : ℝ) := ∑' x, realKernel d p x

theorem expectedVolume_eq (d : ℕ) (p : unitInterval) :
    expectedVolume d p = ∑' x : Site d, (μ d p) {ω | x ∈ cluster d ω 0} := by
  unfold expectedVolume
  rw [lintegral_tsum (f := fun x : Site d =>
    ({ω | x ∈ cluster d ω 0} : Set (Ω d)).indicator (1 : Ω d → ℝ≥0∞))
    (fun x => (measurable_const.indicator (measurable_mem d 0 x)).aemeasurable)]
  exact tsum_congr fun x => lintegral_indicator_one (measurable_mem d 0 x)

theorem susceptibility_eq (d : ℕ) (p : unitInterval) :
    susceptibility d p = (expectedVolume d p).toReal := by
  rw [expectedVolume_eq, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),
      susceptibility, realKernel_eq d p]
  rfl

variable {d : ℕ} {s : ℝ}

/-- The usual sharpness input is only needed from the starting point upwards. -/
structure Sharpness (d : ℕ) (s : ℝ) : Prop where
  subcritical : s < (critical d : ℝ)
  finite : ∀ p ∈ Ico s (critical d : ℝ), Summable (realKernel d p)
  infinite : ¬ Summable (realKernel d (critical d))

theorem realKernel_nonneg (d : ℕ) (p : ℝ) (x : Site d) : 0 ≤ realKernel d p x := by
  unfold realKernel
  split
  · exact measureReal_nonneg
  · exact le_rfl

theorem divergence (h : Sharpness d s) (hs : 0 ≤ s) :
    Tendsto (susceptibility d) (𝓝[<] (critical d : ℝ)) atTop := by
  have hc := hs.trans_lt h.subcritical
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨S,hS⟩ : ∃ S : Finset (Site d), b < ∑ x ∈ S, realKernel d (critical d) x := by
    by_contra! bad
    exact h.infinite (summable_of_sum_le (realKernel_nonneg d (critical d)) bad)
  have lim := tendsto_finsetSum S fun x _ => leftLimit hc (critical d).property.2 x
  filter_upwards [lim.eventually_const_lt hS, Ioo_mem_nhdsLT h.subcritical] with p hp hi
  exact hp.le.trans ((h.finite p ⟨hi.1.le,hi.2⟩).sum_le_tsum S
    (fun x _ => realKernel_nonneg d p x))

end PercolationIR.LatticeApplication
