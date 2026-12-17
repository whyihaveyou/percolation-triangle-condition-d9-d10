import PercolationIR.TailSqrt

/-! The analytic half of the marked-cluster estimate for finite graphs.
The hypotheses are the one-arm volume bound and a three-arm tree estimate.
We use a telescoping majorant to avoid taking improper integrals. -/
noncomputable section
namespace PercolationIR

private def charge (u v x : ℝ) := if x*u ≤ v then 4*u*v - 2*x*u^2 else 2*v^2/x

private theorem charge_step {u v x y r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 0 < y) (hxy : x ≤ y) (hr : 0 ≤ r) (hru : r ≤ u)
    (hrv : y*r ≤ v) :
    2*(y-x)*r^2 ≤ charge u v x - charge u v y := by
  have h1 := mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (pow_le_pow_left₀ hr hru 2))
  unfold charge
  split_ifs with h k k
  · linarith only [h1]
  · have h2 : (2*v^2/y)*y = 2*v^2 := div_mul_cancel₀ _ hy.ne'
    have h8 := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr
      (pow_le_pow_left₀ (mul_nonneg hy.le hr) hrv 2))
    have h9 := mul_nonneg (sub_nonneg.mpr (le_of_not_ge k))
      (add_nonneg (mul_nonneg hy.le (sub_nonneg.mpr h))
        (mul_nonneg hv (sub_nonneg.mpr hxy)))
    apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    have e : (2*v^2/y)*y^2 = 2*v^2*y := by rw [sq y, ← mul_assoc, h2]
    linarith only [h8,h9,e]
  · exact False.elim (h ((mul_le_mul_of_nonneg_right hxy hu).trans k))
  · have hx' := pos_of_mul_pos_left (hv.trans_lt (lt_of_not_ge h)) hu
    have h3 := pow_le_pow_left₀ (mul_nonneg hy.le hr) hrv 2
    have h4 : x*y*r^2 ≤ v^2 := by
      nlinarith only [h3,mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hy.le (sq_nonneg r))]
    have h5 := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h4)
    apply le_of_mul_le_mul_right _ (mul_pos hx' hy)
    have e1 : (2*v^2/x)*(x*y) = 2*v^2*y := by rw [← mul_assoc, div_mul_cancel₀ _ hx'.ne']
    have e2 : (2*v^2/y)*(x*y) = 2*v^2*x := by rw [mul_comm x y, ← mul_assoc, div_mul_cancel₀ _ hy.ne']
    linarith only [h5,e1,e2]

theorem marked_tail_sum (N : ℕ) {A u v : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (F r : ℕ → ℝ) (hf : ∀ j < N, F j * Real.sqrt (↑(j+1) : ℝ) ≤ A)
    (hr : ∀ j < N, 0 ≤ r j ∧ r j ≤ u ∧ Real.sqrt (↑(j+1) : ℝ)*r j ≤ v) :
    ∑ j ∈ Finset.range N, F j * r j ^ 2 ≤ 4*A*u*v := by
  let z (j : ℕ) := Real.sqrt (j : ℝ)
  have hn (j : ℕ) : 0 ≤ z j := Real.sqrt_nonneg _
  have h0 : charge u v (z 0) = 4*u*v := by simp [charge,z,hv]
  have hend : 0 ≤ charge u v (z N) := by
    unfold charge
    split
    · next h => nlinarith only [mul_le_mul_of_nonneg_right h hu,mul_nonneg hu hv]
    · exact div_nonneg (by positivity) (hn N)
  calc
    _ ≤ ∑ j ∈ Finset.range N, A * (charge u v (z j) - charge u v (z (j+1))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨h1,h2,h3⟩ := hr j hj'
      have hy : 0 < z (j+1) := by unfold z; positivity
      have hxy : z j ≤ z (j+1) := Real.sqrt_le_sqrt (by norm_cast; omega)
      have h4 := charge_step hu hv hy hxy h1 h2 h3
      have eq1 : z (j+1) ^ 2 = (j:ℝ)+1 := by unfold z; rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
      have eq2 : z j ^ 2 = (j:ℝ) := Real.sq_sqrt (Nat.cast_nonneg j)
      have h5 : 1 ≤ 2*(z (j+1)-z j)*z (j+1) := by
        nlinarith only [eq1,eq2,sq_nonneg (z (j+1)-z j)]
      have h6 : F j ≤ A * (2*(z (j+1)-z j)) := by
        apply le_of_mul_le_mul_right _ hy
        exact (hf j hj').trans (by linarith only [mul_le_mul_of_nonneg_left h5 hA])
      refine (mul_le_mul_of_nonneg_right h6 (sq_nonneg (r j))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 hA
    _ = A * (charge u v (z 0) - charge u v (z N)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => charge u v (z j))]
    _ ≤ _ := by rw [h0]; linarith only [mul_nonneg hA hend]

theorem marked_triangle_upper {V : Type*} [Fintype V] (N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (u b : V → ℝ) (hu : ∀ x, 0 ≤ u x) (hb : ∀ x, 0 ≤ b x)
    (F : ℕ → ℝ) (r : V → ℕ → ℝ) (hf : ∀ j < N, F j * Real.sqrt (↑(j+1) : ℝ) ≤ A)
    (hr : ∀ x j, j < N → 0 ≤ r x j ∧ r x j ≤ u x ∧
      Real.sqrt (↑(j+1) : ℝ)*r x j ≤ 4*A*b x) :
    ∑ j ∈ Finset.range N, F j * ∑ x, r x j ^ 2 ≤ 16*A^2 * ∑ x, u x * b x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  exact (marked_tail_sum N hA (hu x) (mul_nonneg (by positivity) (hb x)) F (r x) hf
    (hr x)).trans_eq (by ring)

end PercolationIR
