import PercolationIR.WalkCore

/-! # Adjoint of the two nearest-level shifts on `0, …, d` -/

noncomputable section
namespace PercolationIR.WalkAdjoint

/-- Incoming contributions at level `j`, omitting the missing source at each endpoint. -/
def adj (d : ℕ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 0 else ((d : ℝ) - j + 1) * b (j - 1)) +
  (if j = d then 0 else ((j : ℝ) + 1) * b (j + 1))

/-- Reindex each outgoing term by its destination level. -/
theorem dual (d : ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ Finset.range (d + 1),
      b i * (((d : ℝ) - i) * a (i + 1) + (i : ℝ) * a (i - 1))) =
    ∑ j ∈ Finset.range (d + 1), a j * adj d b j := by
  simp only [adj, mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · -- The upward shift takes sources 0,…,d-1 to destinations 1,…,d.
    rw [Finset.sum_range_succ _ d, Finset.sum_range_succ' _ d]
    simp only [sub_self, zero_mul, mul_zero, ite_true, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  · -- The downward shift takes sources 1,…,d to destinations 0,…,d-1.
    rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ _ d]
    simp only [Nat.cast_zero, zero_mul, mul_zero, ite_true, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.mem_range.mp hj).ne, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

end PercolationIR.WalkAdjoint
