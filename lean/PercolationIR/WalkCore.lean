import PercolationIR.BoxExhaustion

/-! The nearest-neighbour simple random walk at integer times. -/
noncomputable section
namespace PercolationIR.WalkCore
open BoxExhaustion

def walk (d : ℕ) : ℕ → Site d → ℝ
  | 0, z => if z = 0 then 1 else 0
  | k+1, z => (∑ e ∈ directions d, walk d k (z-e))/(2*(d:ℝ))

theorem walk_nonneg (d k : ℕ) (z : Site d) : 0 ≤ walk d k z := by
  induction k generalizing z with
  | zero => simp only [walk]; split <;> norm_num
  | succ k ih =>
    rw [walk]
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => ih _)) (by positivity)

end PercolationIR.WalkCore
