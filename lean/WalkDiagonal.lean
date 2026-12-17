import PercolationIR.SeedHarmonic

namespace PercolationIR.WalkDiagonal

/-- Group pairs of walk lengths by their total length. The antidiagonal of
length `k` contributes `k + 1` copies of `r k`. -/
theorem double {r : ℕ → ℝ} (hn : ∀ k, 0 ≤ r k)
    (hs : Summable (fun k : ℕ => ((k : ℝ)+1)*r k)) :
    HasSum (fun kl : ℕ × ℕ => r (kl.1 + kl.2)) (∑' k : ℕ, ((k : ℝ)+1)*r k) := by
  let f : (Σ k : ℕ, ↥(Finset.antidiagonal k)) → ℝ := fun x => r x.1
  have row (k : ℕ) : HasSum (fun y => f ⟨k, y⟩) (((k : ℝ)+1)*r k) := by
    simpa only [f, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      using hasSum_fintype (fun _ : ↥(Finset.antidiagonal k) => r k)
  -- Establish summability on the whole disjoint union before regrouping.
  have hsum : Summable f := by
    refine (summable_sigma_of_nonneg (f := f) (fun x => hn x.1)).mpr
      ⟨fun k => (row k).summable, ?_⟩
    exact (hs.hasSum.congr_fun (fun k => (row k).tsum_eq)).summable
  apply Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mp
  refine (hs.hasSum.sigma_of_hasSum row hsum).congr_fun fun x => ?_
  exact congrArg r (Finset.mem_antidiagonal.mp x.2.property)

end PercolationIR.WalkDiagonal
