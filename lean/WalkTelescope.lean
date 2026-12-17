import PercolationIR.WalkReturn

open Filter Topology
namespace PercolationIR.WalkTelescope

/-- A nonnegative remainder bounding the cost of each step from `K` onward
bounds every partial sum and gives summability. -/
theorem upper {a f : ℕ → ℝ} {K : ℕ} (ha : ∀ k, 0 ≤ a k) (hf : ∀ k ≥ K, 0 ≤ f k)
    (hd : ∀ k ≥ K, a k + f (k+1) ≤ f k) :
    Summable a ∧ ∑' k, a k ≤ (∑ k ∈ Finset.range K, a k) + f K := by
  have tail (n : ℕ) (hn : K ≤ n) :
      (∑ k ∈ Finset.range n, a k) + f n ≤ (∑ k ∈ Finset.range K, a k) + f K := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (hd n hn) _).trans ih
  have bound (n : ℕ) : ∑ k ∈ Finset.range n, a k ≤ (∑ k ∈ Finset.range K, a k) + f K := by
    rcases le_total K n with hn | hn
    · exact (le_add_of_nonneg_right (hf n hn)).trans (tail n hn)
    · have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun k _ _ => ha k)
      exact h.trans (le_add_of_nonneg_right (hf K le_rfl))
  exact ⟨summable_of_sum_range_le ha bound, Real.tsum_le_of_sum_range_le ha bound⟩

/-- A lower remainder bound passes to the limit when the remainder tends to zero. -/
theorem lower {a f : ℕ → ℝ} {K : ℕ} (ha : Summable a) (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ k ≥ K, f k ≤ a k + f (k+1)) :
    (∑ k ∈ Finset.range K, a k) + f K ≤ ∑' k, a k := by
  have hlim := ha.hasSum.tendsto_sum_nat.add hf
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop K] with n hn
  change (∑ k ∈ Finset.range K, a k) + f K ≤ (∑ k ∈ Finset.range n, a k) + f n
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact ih.trans (add_le_add_right (hd n hn) _)

end PercolationIR.WalkTelescope
