import PercolationIR.WalkTelescope

open Filter Topology
namespace PercolationIR.WalkSandwich

/-- The weighted upper remainder controls the decay of the lower remainder.
All three recurrences are needed only from the cutoff `K` onward. -/
theorem sandwich {a l u v : ℕ → ℝ} {K : ℕ} {C : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n ≥ K, 0 ≤ l n ∧ 0 ≤ u n ∧ 0 ≤ v n ∧ (n : ℝ) * l n ≤ C * v n)
    (hC : 0 ≤ C)
    (hl : ∀ n ≥ K, l n ≤ a n + l (n+1))
    (hu : ∀ n ≥ K, a n + u (n+1) ≤ u n)
    (hv : ∀ n ≥ K, ((n : ℝ)+1) * a n + v (n+1) ≤ v n) :
    Summable (fun n : ℕ => ((n : ℝ)+1) * a n) ∧
    (∑ n ∈ Finset.range K, a n) + l K ≤ ∑' n, a n ∧
    (∑' n, a n) ≤ (∑ n ∈ Finset.range K, a n) + u K ∧
    (∑' n : ℕ, ((n : ℝ)+1) * a n) ≤ (∑ n ∈ Finset.range K, ((n : ℝ)+1) * a n) + v K := by
  have hw (n : ℕ) : 0 ≤ ((n : ℝ)+1) * a n := mul_nonneg (by positivity) (ha n)
  have vmax (n : ℕ) (hn : K ≤ n) : v n ≤ v K := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      exact (le_add_of_nonneg_left (hw n)).trans ((hv n hn).trans ih)
  have hlim : Tendsto l atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (C * v K)) ?_ ?_
    · filter_upwards [eventually_ge_atTop K] with n hn
      exact (hb n hn).1
    · filter_upwards [eventually_ge_atTop K, eventually_gt_atTop (0 : ℕ)] with n hn hn0
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n), mul_comm (l n)]
      exact (hb n hn).2.2.2.trans (mul_le_mul_of_nonneg_left (vmax n hn) hC)
  obtain ⟨hs, hupper⟩ := WalkTelescope.upper ha (fun n hn => (hb n hn).2.1) hu
  obtain ⟨hsw, hweighted⟩ := WalkTelescope.upper hw (fun n hn => (hb n hn).2.2.1) hv
  exact ⟨hsw, WalkTelescope.lower hs hlim hl, hupper, hweighted⟩

end PercolationIR.WalkSandwich
