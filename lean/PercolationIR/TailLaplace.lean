import PercolationIR.PublishedTriangleBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discrete tail-sum identity for the magnetic Laplace transform

The distribution of the cluster volume and any two-sided tail estimate are
model inputs.  The geometric identity and the passage between mass and tail
series below are proved in Lean.
-/
set_option maxHeartbeats 0

open Filter Topology
noncomputable section
namespace PercolationIR

/-- Finite geometric identity for the Laplace loss of a cluster of size `n`. -/
theorem finite_laplace_geometric_identity (h : ℝ) (n : ℕ) :
    (1 - Real.exp (-h)) *
      (∑ j ∈ Finset.range n, Real.exp (-(h * (j : ℝ)))) =
        1 - Real.exp (-(h * (n : ℝ))) := by
  have hpow (j : ℕ) : Real.exp (-(h * (j : ℝ))) = (Real.exp (-h)) ^ j := by
    rw [show -(h * (j : ℝ)) = (j : ℝ) * (-h) by ring, Real.exp_nat_mul]
  calc
    (1 - Real.exp (-h)) *
        (∑ j ∈ Finset.range n, Real.exp (-(h * (j : ℝ)))) =
        (1 - Real.exp (-h)) * (∑ j ∈ Finset.range n, (Real.exp (-h)) ^ j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          exact hpow j
    _ = 1 - (Real.exp (-h)) ^ n := mul_neg_geom_sum _ _
    _ = 1 - Real.exp (-(h * (n : ℝ))) := by rw [hpow n]

/-- Strict tail of a nonnegative mass function on finite cluster volumes. -/
noncomputable def discreteStrictTail (mass : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, if j < n then mass n else 0

/-- Laplace loss averaged against a discrete cluster-volume distribution. -/
noncomputable def discreteLaplaceMean (mass : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑' n : ℕ, mass n * (1 - Real.exp (-(h * (n : ℝ))))

/-- The nonnegative double series used in the layer-cake rearrangement is
summable whenever the mass is summable and `0 ≤ q < 1`. Thus the Fubini
hypothesis in `discrete_tail_sum_identity` is not an additional model input. -/
theorem discrete_double_summable
    {mass : ℕ → ℝ} (hmass : ∀ n, 0 ≤ mass n)
    (hmassSummable : Summable mass) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun x : ℕ × ℕ =>
      if x.2 < x.1 then mass x.1 * q ^ x.2 else 0) := by
  have hgeom : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq0 hq1
  have hproduct : Summable (fun x : ℕ × ℕ => mass x.1 * q ^ x.2) :=
    hmassSummable.mul_of_nonneg hgeom hmass (fun j => pow_nonneg hq0 j)
  apply hproduct.of_nonneg_of_le
  · intro x
    by_cases hx : x.2 < x.1
    · simp [hx]
      exact mul_nonneg (hmass x.1) (pow_nonneg hq0 x.2)
    · simp [hx]
  · intro x
    by_cases hx : x.2 < x.1
    · simp [hx]
    · simp [hx]
      exact mul_nonneg (hmass x.1) (pow_nonneg hq0 x.2)

/-- The layer-cake identity for the finite-valued part of a countable
cluster-volume law. The mass may be a sub-probability law. For a random volume
that can be infinite, its infinite-volume atom contributes an additional term
to the full Laplace loss and is not represented here. -/
theorem discrete_tail_sum_identity
    {mass : ℕ → ℝ} (hmass : ∀ n, 0 ≤ mass n)
    (hmassSummable : Summable mass)
    (h : ℝ) (hh : 0 < h) :
    discreteLaplaceMean mass h =
      (1 - Real.exp (-h)) *
        ∑' j : ℕ, (Real.exp (-h)) ^ j * discreteStrictTail mass j := by
  let q : ℝ := Real.exp (-h)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hqpow : ∀ j : ℕ, Real.exp (-(h * (j : ℝ))) = q ^ j := by
    intro j
    dsimp [q]
    rw [show -(h * (j : ℝ)) = (j : ℝ) * (-h) by ring, Real.exp_nat_mul]
  have hgeom := summable_geometric_of_lt_one hq0 hq1
  have doubleSummable := discrete_double_summable hmass hmassSummable hq0 hq1
  have hrow (n : ℕ) : Summable (fun j : ℕ =>
      if j < n then mass n * q ^ j else 0) := by
    apply (hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range n) ?_).summable
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [hj]
  have hcol (j : ℕ) : Summable (fun n : ℕ =>
      if j < n then mass n * q ^ j else 0) := by
    apply (hmassSummable.mul_right (q ^ j)).of_nonneg_of_le
    · intro n
      by_cases hn : j < n
      · simpa [hn] using mul_nonneg (hmass n) (pow_nonneg hq0 j)
      · simp [hn]
    · intro n
      by_cases hn : j < n
      · simp [hn]
      · simp [hn]
        exact mul_nonneg (hmass n) (pow_nonneg hq0 j)
  have hswap := doubleSummable.tsum_comm' hrow hcol
  have hrowTsum (n : ℕ) :
      (∑' j : ℕ, if j < n then mass n * q ^ j else 0) =
        mass n * ∑ j ∈ Finset.range n, q ^ j := by
    have hs := (hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range n) (f :=
      fun j : ℕ => if j < n then mass n * q ^ j else 0) (by
        intro j hj
        simp only [Finset.mem_range, not_lt] at hj
        simp [hj])).tsum_eq
    rw [hs]
    have hfinite : (∑ j ∈ Finset.range n, if j < n then mass n * q ^ j else 0) =
        mass n * ∑ j ∈ Finset.range n, q ^ j := by
      calc
        (∑ j ∈ Finset.range n, if j < n then mass n * q ^ j else 0) =
            ∑ j ∈ Finset.range n, mass n * q ^ j := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [Finset.mem_range.mp hj]
        _ = mass n * ∑ j ∈ Finset.range n, q ^ j := by rw [Finset.mul_sum]
    rw [hfinite]
  have hgeomPoint (n : ℕ) :
      mass n * (1 - Real.exp (-(h * (n : ℝ)))) =
        (1 - q) * (∑' j : ℕ, if j < n then mass n * q ^ j else 0) := by
    rw [hrowTsum n]
    have hg := finite_laplace_geometric_identity h n
    simp only [hqpow] at hg
    rw [hqpow n]
    calc
      mass n * (1 - q ^ n) =
          mass n * ((1 - q) * ∑ j ∈ Finset.range n, q ^ j) := by rw [← hg]
      _ = (1 - q) * (mass n * ∑ j ∈ Finset.range n, q ^ j) := by ring
  have hsumRows : discreteLaplaceMean mass h =
      (1 - q) * ∑' n : ℕ, ∑' j : ℕ,
        (if j < n then mass n * q ^ j else 0) := by
    unfold discreteLaplaceMean
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    exact hgeomPoint n
  rw [hsumRows, ← hswap]
  rw [show (1 - Real.exp (-h)) = (1 - q) by rfl]
  rw [show Real.exp (-h) = q by rfl]
  apply congrArg (fun z : ℝ => (1 - q) * z)
  apply tsum_congr
  intro j
  change (∑' n : ℕ, if j < n then mass n * q ^ j else 0) = _
  unfold discreteStrictTail
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : j < n <;> simp [hn, mul_comm]


/-- A square-root comparison for the geometric tail transform gives the
magnetic exponent for the finite-volume mass contribution. The comparison is
an explicit hypothesis: this theorem does not prove any cluster-tail bound.
The conclusion concerns `discreteLaplaceMean`; identifying it with a model
magnetization additionally requires a finite-cluster law and an a.s.-finiteness
input. -/
theorem magnetic_delta_two_of_discrete_tail_comparison
    {mass : ℕ → ℝ} (hmass : ∀ n, 0 ≤ mass n)
    (hmassSummable : Summable mass) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hcmp : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      a * Real.sqrt h ≤
        (1 - Real.exp (-h)) *
          ∑' j : ℕ, (Real.exp (-h)) ^ j * discreteStrictTail mass j ∧
      (1 - Real.exp (-h)) *
          ∑' j : ℕ, (Real.exp (-h)) ^ j * discreteStrictTail mass j ≤
        c * Real.sqrt h) :
    MagneticDeltaTwo (discreteLaplaceMean mass) := by
  have hcmp' : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      a * Real.sqrt h ≤ discreteLaplaceMean mass h ∧
      discreteLaplaceMean mass h ≤ c * Real.sqrt h := by
    filter_upwards [hcmp, self_mem_nhdsWithin] with h hh hhpos
    rw [discrete_tail_sum_identity hmass hmassSummable h hhpos]
    exact hh
  exact magnetic_delta_two_of_sqrt_comparison ha hc hcmp'

end PercolationIR
