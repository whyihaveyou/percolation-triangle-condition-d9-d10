import PercolationIR.WalkAdjoint

/-! # Rescaling the adjoint inequality at two consecutive times -/

namespace PercolationIR.WalkRatio
open WalkAdjoint

/-- The normalized expression is the original one divided by `D`, including
its source at level zero. No sign condition on `s` is needed. -/
theorem ratio {d r j : ℕ} (b c : ℕ → ℝ) (D E t u s : ℝ) (hD : 0 < D) (hE : 0 < E)
    (h : t*E = ((r:ℝ)+1)*D)
    (hs : 0 ≤ s*((d:ℝ)*(((r:ℝ)+j)*b j) -
      (t*adj d c j + if j = 0 then (d:ℝ)*u*D else 0))) :
    0 ≤ s*((d:ℝ)*(((r:ℝ)+j)*(b j / D)) -
      (((r:ℝ)+1)*adj d (fun i => c i / E) j + if j = 0 then (d:ℝ)*u else 0)) := by
  have hadj : adj d (fun i => c i / E) j = adj d c j / E := by
    unfold adj
    split_ifs <;> ring
  have ht : ((r : ℝ) + 1) / E = t / D :=
    (div_eq_div_iff hE.ne' hD.ne').mpr h.symm
  have ha : ((r : ℝ) + 1) * adj d (fun i => c i / E) j = t * adj d c j / D := by
    rw [hadj, ← mul_div_assoc, mul_div_right_comm, ht, div_mul_eq_mul_div]
  have hu : (if j = 0 then (d : ℝ)*u else 0) =
      (if j = 0 then (d : ℝ)*u*D else 0) / D := by
    split <;> simp [hD.ne']
  rw [ha, hu, ← add_div, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← mul_div_assoc]
  exact div_nonneg hs hD.le

end PercolationIR.WalkRatio
