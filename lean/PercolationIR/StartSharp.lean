import PercolationIR.InfiniteRusso

/-! # Locating a summable starting parameter

The infimum defining `critical` is taken in `unitInterval`. Summability at
`p` rules out percolation at every `q ≤ p`. Strictness follows separately
from divergence at criticality or summability at a higher parameter.
-/

open MeasureTheory
namespace PercolationIR.StartSharp
open BoxExhaustion BernoulliCluster KernelLimit KernelContinuity LatticeApplication

variable {d : ℕ} {p q : unitInterval}

/-- At each lower parameter, almost surely every lattice cluster is finite. -/
theorem ae_all_finite_of_le_of_summable (hqp : q ≤ p) (hp : Summable (realKernel d p)) :
    ∀ᵐ ω ∂μ d q, ∀ x : Site d, (cluster d ω x).Finite := by
  have hq := finiteRoot_of_summable (InfiniteRusso.below hqp hp)
  exact ae_all_iff.mpr hq.at_site

/-- In particular the origin has zero probability of belonging to an infinite cluster. -/
theorem theta_eq_zero_of_le_of_summable (hqp : q ≤ p) (hp : Summable (realKernel d p)) :
    theta d q = 0 := by
  have hq : FiniteRoot d q :=
    (ae_all_finite_of_le_of_summable hqp hp).mono fun _ hω => hω 0
  rw [theta, thetaAt, measureReal_eq_zero_iff]
  exact ae_iff.mp hq

/-- Every parameter with positive percolation probability is at least `p`. -/
theorem le_critical_of_summable (hp : Summable (realKernel d p)) :
    (p : ℝ) ≤ (critical d : ℝ) := by
  change p ≤ critical d
  unfold critical
  refine le_sInf ?_
  intro q hq
  change 0 < theta d q at hq
  exact le_of_not_gt fun hqp => (ne_of_gt hq) (theta_eq_zero_of_le_of_summable hqp.le hp)

/-- Critical nonsummability excludes equality in the starting bound. -/
theorem lt_critical_of_summable (hp : Summable (realKernel d p))
    (hc : ¬ Summable (realKernel d (critical d))) :
    (p : ℝ) < (critical d : ℝ) := by
  refine lt_of_le_of_ne (le_critical_of_summable hp) ?_
  intro heq
  rw [heq] at hp
  exact hc hp

/-- A summable parameter strictly above `p` also certifies strict subcriticality. -/
theorem lt_critical_of_summable_larger (hpq : p < q) (hq : Summable (realKernel d q)) :
    (p : ℝ) < (critical d : ℝ) :=
  lt_of_lt_of_le (show (p : ℝ) < (q : ℝ) from hpq) (le_critical_of_summable hq)

/-- Existential form for a starting estimate with an unspecified margin. -/
theorem lt_critical_of_exists_summable (h : ∃ q : unitInterval, p < q ∧ Summable (realKernel d q)) :
    (p : ℝ) < (critical d : ℝ) := by
  obtain ⟨q, hpq, hq⟩ := h
  exact lt_critical_of_summable_larger hpq hq

end PercolationIR.StartSharp
