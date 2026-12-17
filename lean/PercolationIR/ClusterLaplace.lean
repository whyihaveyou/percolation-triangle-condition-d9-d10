import PercolationIR.TailLaplace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From a random cluster to its magnetic response

The event `j+1 ≤ |K|` includes infinite clusters. On the infinite-volume
atom the geometric series sums to one after multiplication by `1 - exp (-h)`.
Only measurability of the finite-threshold events is needed.
-/
open Set MeasureTheory Filter Topology
noncomputable section
namespace PercolationIR
variable {Ω G : Type*} [Zero G] {K : Ω → G → Set G}

/-- Pointwise layer cake, including the possible infinite cluster. -/
theorem root_loss_tail_series (K : Ω → G → Set G) {h : ℝ} (hh : 0 < h) (ω : Ω) :
    rootClusterLaplaceLoss K h ω = (1 - Real.exp (-h)) *
      ∑' j : ℕ, {v | ↑(j + 1 : ℕ) ≤ (K v 0).encard}.indicator
        (fun _ => Real.exp (-h) ^ j) ω := by
  classical
  let q := Real.exp (-h)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  by_cases hi : (K ω 0).Infinite
  · have ht (j : ℕ) : ω ∈ {v | ↑(j + 1 : ℕ) ≤ (K v 0).encard} := by
      simp [hi.encard_eq]
    simp only [rootClusterLaplaceLoss, ite_eq_left hi, Set.indicator_of_mem (ht _)]
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hq, mul_inv_cancel₀ (sub_ne_zero.mpr hq.ne')]
  · let n := (K ω 0).encard.toNat
    let f (j : ℕ) := {v | ↑(j + 1 : ℕ) ≤ (K v 0).encard}.indicator
      (fun _ => q ^ j) ω
    have hf (j : ℕ) : ω ∈ {v | ↑(j + 1 : ℕ) ≤ (K v 0).encard} ↔ j < n := by
      change ↑(j + 1 : ℕ) ≤ (K ω 0).encard ↔ j < n
      rw [(Set.not_infinite.mp hi).encard_eq_coe, ENat.natCast_le_natCast]
      exact Nat.succ_le_iff
    have hs : HasSum f (∑ j ∈ Finset.range n, f j) := by
      apply hasSum_sum_of_ne_finset_zero
      intro j hj
      exact Set.indicator_of_notMem (mt (hf j).mp (mt Finset.mem_range.mpr hj)) _
    have he : (∑ j ∈ Finset.range n, f j) =
        ∑ j ∈ Finset.range n, Real.exp (-(h * (j : ℝ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [f, q]
      rw [Set.indicator_of_mem ((hf j).mpr (Finset.mem_range.mp hj)),
        show -(h * (j : ℝ)) = (j : ℝ) * (-h) by ring, Real.exp_nat_mul]
    simp only [rootClusterLaplaceLoss, ite_eq_right hi, neg_mul]
    change 1 - Real.exp (-(h * (n : ℝ))) = (1 - q) * ∑' j, f j
    rw [hs.tsum_eq, he]
    exact (finite_laplace_geometric_identity h n).symm

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θc : ℝ} {F : ℕ → ℝ}

/-- The cluster law gives a genuine nonincreasing probability tail. -/
theorem cluster_tail_properties (law : CriticalClusterLaw μ K θc F) :
    (∀ k, 0 ≤ F k) ∧ (∀ k, F k ≤ 1) ∧ Antitone F := by
  refine ⟨fun k => ?_, fun k => ?_, fun i j hij => ?_⟩
  · rw [← law.tail k]
    exact measureReal_nonneg
  · rw [← law.tail k]
    simp
  · rw [← law.tail i, ← law.tail j]
    exact measureReal_mono fun _ h => le_trans (ENat.natCast_le_natCast.mpr hij) h

/-- Integrate the pointwise expansion. There is no need to assume that
critical clusters are finite or to postulate an identity of observables. -/
theorem root_magnetization_tail_series (law : CriticalClusterLaw μ K θc F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard})
    {h : ℝ} (hh : 0 < h) :
    rootClusterMagnetization μ K h = (1 - Real.exp (-h)) *
      ∑' j : ℕ, Real.exp (-h) ^ j * F (j + 1) := by
  let q := Real.exp (-h)
  let f (j : ℕ) := {ω | ↑(j + 1 : ℕ) ≤ (K ω 0).encard}.indicator (fun _ => q ^ j)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hi (j : ℕ) : Integrable (f j) μ := (integrable_const _).indicator (hmeas (j+1))
  have hsum : Summable fun j => ∫ ω, ‖f j ω‖ ∂μ := by
    apply (summable_geometric_of_lt_one hq0 hq).of_nonneg_of_le
    · exact fun _ => integral_nonneg (fun _ => norm_nonneg _)
    · intro j
      have hle : (fun ω => ‖f j ω‖) ≤ fun _ => q ^ j := by
        intro ω
        dsimp [f, Set.indicator]
        split <;> simp [abs_of_nonneg (pow_nonneg hq0 j), pow_nonneg hq0 j]
      simpa using integral_mono (hi j).norm (integrable_const _) hle
  have he (j : ℕ) : (∫ ω, f j ω ∂μ) = q ^ j * F (j + 1) := by
    dsimp only [f]
    rw [integral_indicator_const _ (hmeas (j+1)), law.tail, smul_eq_mul, mul_comm]
  unfold rootClusterMagnetization
  simp_rw [root_loss_tail_series K hh]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hi hsum]
  exact congrArg ((1 - q) * ·) (tsum_congr he)

end PercolationIR
