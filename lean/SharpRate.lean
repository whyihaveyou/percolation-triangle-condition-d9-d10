import PercolationIR.ExitSharp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Integration of the finite-set differential inequality in the Bernoulli
parameter. No exchange of infinite-volume limits with derivatives is used. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace PercolationIR.SharpRate
open BoxExhaustion KernelLimit LatticeApplication ExitBox
variable {d : ℕ} {p q : ℝ} {f : ℝ → ℝ}

/-- Integrating factor for the no-exit probability. -/
def potential (f : ℝ → ℝ) (p : ℝ) := p * (1 - f p) / (1 - p)

theorem derivative (hx : p < 1) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (potential f) ((1 - f p - p * (1-p) * deriv f p) / (1-p)^2) p := by
  have h := ((hasDerivAt_id' p).mul (hf.hasDerivAt.const_sub 1)).div
    ((hasDerivAt_id' p).const_sub 1) (sub_pos.mpr hx).ne'
  convert h using 1
  unfold potential
  all_goals first | rfl | (simp only [Pi.mul_apply]; ring)

/-- An estimate uniform in the size and the shape of the finite region. -/
theorem integrated (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) (h0 : 0 ≤ f p)
    (hf : Differentiable ℝ f)
    (hr : ∀ x ∈ Ioo p q, 1 - f x ≤ x * (1-x) * deriv f x) :
    (q-p) / (q * (1-p)) ≤ f q := by
  have hi : ∀ x ∈ Icc p q, HasDerivAt (potential f)
      ((1 - f x - x * (1-x) * deriv f x) / (1-x)^2) x :=
    fun x hx => derivative (hx.2.trans_lt hq) (hf x)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (potential f)
    (fun x => (1 - f x - x * (1-x) * deriv f x) / (1-x)^2) hpq
    (fun x hx => (hi x hx).continuousAt.continuousWithinAt)
    (fun x hx => hi x (Ioo_subset_Icc_self hx))
  have hdec : potential f q ≤ potential f p := by
    have hle := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr x hx)) (sq_nonneg (1-x))
    rw [he] at hle
    rw [div_le_iff₀ (sub_pos.mpr hpq), zero_mul] at hle
    exact sub_nonpos.mp hle
  have h1 := sub_pos.mpr (hpq.trans hq)
  have h2 := sub_pos.mpr hq
  have hq0 := hp.trans_lt hpq
  unfold potential at hdec
  rw [div_le_div_iff₀ h2 h1] at hdec
  rw [div_le_iff₀ (mul_pos hq0 h1)]
  linarith only [hdec, mul_nonneg (mul_nonneg hp h0) h2.le]

/-- Failure of summability at `p` implies a uniform lower bound for all
finite trial sets at every larger parameter, including the endpoints. -/
theorem large_exits {p q : unitInterval} (hp : ¬ Summable (realKernel d p))
    (hpq : p ≤ q) (S : Finset (Site d)) (h0 : 0 ∈ S) : 1 ≤ exitSum S q := by
  exact le_of_not_gt fun h => hp (InfiniteRusso.below hpq (ExitSharp.summable_of_exit h0 h))

end PercolationIR.SharpRate
