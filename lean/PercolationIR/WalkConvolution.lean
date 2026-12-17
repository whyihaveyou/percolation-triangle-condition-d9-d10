import PercolationIR.WalkCore

/-! Convolution of two simple random walk kernels, with arbitrary displacement. -/
namespace PercolationIR.WalkConvolution
open BoxExhaustion WalkCore

private theorem neg_step {d : ℕ} (e : Site d) (he : e ∈ directions d) :
    -e ∈ directions d := by
  have h : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  simpa only [lattice_adj, zero_sub] using h.symm

/-- Reversing the last step turns the displacement `z - y` into the usual
walk recursion at `y`. The finite sum of `HasSum` proofs gives summability too. -/
theorem shifted_sum {d : ℕ} (k l : ℕ) (y : Site d) :
    HasSum (fun z => walk d k z * walk d l (z - y)) (walk d (k+l) y) := by
  induction l generalizing y with
  | zero =>
    refine (hasSum_ite_eq y (walk d k y)).congr_fun fun z => ?_
    by_cases hz : z = y <;> simp [walk, sub_eq_zero, hz]
  | succ l ih =>
    have h := hasSum_sum (s := directions d)
      (f := fun e z => walk d k z * walk d l (z - (y - e)))
      (a := fun e => walk d (k+l) (y - e)) (fun e _ => ih (y - e))
    rw [Nat.add_succ k l, walk.eq_2 d y]
    refine (h.div_const (2 * (d : ℝ))).congr_fun fun z => ?_
    rw [walk.eq_2 d (z - y), ← mul_div_assoc, Finset.mul_sum]
    apply congrArg (fun r : ℝ => r / (2 * (d : ℝ)))
    refine Finset.sum_bij' (fun e _ => -e) (fun e _ => -e) neg_step neg_step
      (fun e _ => neg_neg e) (fun e _ => neg_neg e) ?_
    intro e _
    rw [sub_neg_eq_add, sub_add_eq_sub_sub]

/-- The spatial inner product of the two time slices is the return kernel. -/
theorem square_sum {d : ℕ} (k l : ℕ) :
    HasSum (fun z => walk d k z * walk d l z) (walk d (k+l) 0) := by
  simpa only [sub_zero] using shifted_sum (d := d) k l 0

end PercolationIR.WalkConvolution
