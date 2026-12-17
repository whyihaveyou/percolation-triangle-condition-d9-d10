import PercolationIR.WalkCore

/-! # Coordinate flux of the nearest-neighbour walk

Split the final coordinate into its value one step earlier and the increment
of the last step. Only the two directions on the chosen axis contribute to
the increment. The earlier value accounts for the other `k` steps.
-/

namespace PercolationIR.WalkFlux
open BoxExhaustion WalkCore

/-- The signed coordinate of a step selects the two opposite directions. -/
private theorem signed_sum {d : ℕ} (i : Fin d) (F : Site d → ℝ) :
    (∑ e ∈ directions d, (e i : ℝ) * F e) = F (axis i) - F (-axis i) := by
  have hne : axis i ≠ -axis i := by
    intro he
    have h := congrFun he i
    norm_num [axis] at h
  have hsub : ({axis i, -axis i} : Finset (Site d)) ⊆ directions d := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (mem_directions _).mpr (.inl ⟨i, rfl⟩)
    · exact (mem_directions _).mpr (.inr ⟨i, (Finset.mem_singleton.mp he).symm⟩)
  have hz (e : Site d) (he : e ∈ directions d) (hout : e ∉ ({axis i, -axis i} : Finset _)) :
      (e i : ℝ) * F e = 0 := by
    rcases (mem_directions _).mp he with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hij : i ≠ j := by rintro rfl; exact hout (by simp)
      simp [axis, hij]
    · have hij : i ≠ j := by rintro rfl; exact hout (by simp)
      simp [axis, hij]
  rw [← Finset.sum_subset hsub hz, Finset.sum_pair hne]
  simp [axis, sub_eq_add_neg]

private theorem step_sum {d : ℕ} (hd : 2 * (d : ℝ) ≠ 0) (k : ℕ) (z : Site d) :
    2 * (d : ℝ) * walk d (k + 1) z = ∑ e ∈ directions d, walk d k (z - e) := by
  rw [walk, mul_div_cancel₀ _ hd]

/-- Separate the contribution of the last step from the preceding position. -/
private theorem split_step {d : ℕ} (i : Fin d) (hd : 2 * (d : ℝ) ≠ 0) (k : ℕ) (z : Site d) :
    2 * (d : ℝ) * (z i : ℝ) * walk d (k + 1) z =
      (∑ e ∈ directions d, ((z - e) i : ℝ) * walk d k (z - e)) +
        (walk d k (z - axis i) - walk d k (z + axis i)) := by
  rw [mul_comm (2 * (d : ℝ)) (z i : ℝ), mul_assoc, step_sum hd, Finset.mul_sum]
  have h := signed_sum i (fun e => walk d k (z - e))
  rw [sub_neg_eq_add] at h
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Pi.sub_apply, Int.cast_sub, ← add_mul, sub_add_cancel]

/-- The displacement in coordinate `i` is the sum of the `k + 1` equal
signed step contributions, with the endpoint fixed at `z`. -/
theorem flux {d : ℕ} (i : Fin d) (k : ℕ) (z : Site d) :
    2 * (d : ℝ) * (z i : ℝ) * walk d (k + 1) z =
      ((k : ℝ) + 1) * (walk d k (z - axis i) - walk d k (z + axis i)) := by
  have hd : 2 * (d : ℝ) ≠ 0 := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    positivity
  induction k generalizing z with
  | zero =>
    have hzero (x : Site d) : (x i : ℝ) * walk d 0 x = 0 := by
      by_cases hx : x = 0 <;> simp [walk, hx]
    rw [split_step i hd]
    simp only [hzero, Finset.sum_const_zero, zero_add, Nat.cast_zero, one_mul]
  | succ k ih =>
    have hsum : (∑ e ∈ directions d, ((z - e) i : ℝ) * walk d (k + 1) (z - e)) =
        ((k : ℝ) + 1) * (walk d (k + 1) (z - axis i) - walk d (k + 1) (z + axis i)) := by
      apply mul_left_cancel₀ hd
      rw [Finset.mul_sum, mul_left_comm (2 * (d : ℝ)) ((k : ℝ) + 1), mul_sub,
        step_sum hd, step_sum hd, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_assoc, ih, show z - e - axis i = z - axis i - e by abel, sub_add_eq_add_sub]
    rw [split_step i hd, hsum, Nat.cast_succ]
    ring

end PercolationIR.WalkFlux
