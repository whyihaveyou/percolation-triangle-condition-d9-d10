import PercolationIR.WalkAdjoint
import PercolationIR.WalkRadial

/-! # Weighted sums of radial walk probabilities

The radial step moves the weights to the preceding time by the adjoint.
A signed comparison of those weights then bounds the change in the sum,
with the contribution at level zero giving the return probability.
-/

namespace PercolationIR.WalkMass
open WalkAdjoint WalkRadial WalkCore

noncomputable def mass (d r : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), val d r j * (((r : ℝ) + j) * b j)

/-- Move the weight at time `r + 1` onto the values at time `r`. -/
theorem next (d r : ℕ) (b : ℕ → ℝ) :
    (d : ℝ) * mass d (r + 1) b =
      ((r : ℝ) + 1) * ∑ j ∈ Finset.range (d + 1), val d r j * adj d b j := by
  rw [mass, ← dual, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_succ]
  calc
    _ = (d : ℝ) * ((r : ℝ) + 1 + j) * val d (r + 1) j * b j := by ring
    _ = _ := by
      rw [WalkRadial.step d r j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      ring

/-- The sign is already inside the pointwise hypothesis. Only the nonnegative
radial probabilities and the positive dimension enter the order argument. -/
theorem compare (d r : ℕ) (hd : 0 < d) (b c : ℕ → ℝ) (u : ℝ) (s : ℝ)
    (h : ∀ j ≤ d, s * ((d : ℝ) * (((r : ℝ) + j) * b j) -
      (((r : ℝ) + 1) * adj d c j + if j = 0 then (d : ℝ) * u else 0)) ≥ 0) :
    0 ≤ s * (mass d r b - (u * walk d r 0 + mass d (r + 1) c)) := by
  have hzero : (∑ j ∈ Finset.range (d + 1),
      val d r j * (if j = 0 then (d : ℝ) * u else 0)) = (d : ℝ) * (u * walk d r 0) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos d))]
    · rw [ite_eq_left (rfl : (0 : ℕ) = 0), WalkRadial.zero]
      ring
    · intro j _ hj
      rw [ite_eq_right hj, mul_zero]
  refine nonneg_of_mul_nonneg_right ?_ (show 0 < (d : ℝ) from Nat.cast_pos.mpr hd)
  rw [mul_left_comm (d : ℝ) s, mul_sub, mul_add, WalkMass.next, ← hzero, mass,
    Finset.mul_sum _ _ (d : ℝ), Finset.mul_sum _ _ ((r : ℝ) + 1),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_nonneg fun j hj => ?_
  have hjd := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (mul_nonneg (WalkRadial.nonneg d r j) (h j hjd)).trans_eq (by ring)

end PercolationIR.WalkMass
