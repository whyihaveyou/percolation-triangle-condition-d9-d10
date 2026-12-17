import PercolationIR.TiltFinite
import PercolationIR.TiltBox
import PercolationIR.LatticeSharp

/-! A lattice parameter comparison. The cost comes from the cluster at the
lower, summable parameter even when the final parameter is supercritical. -/
noncomputable section
open scoped Classical
namespace PercolationIR.TiltTransfer
open BoxExhaustion BernoulliCluster LatticeApplication

theorem tails {d : ℕ} (p q : unitInterval) (hp : 0 < (p:ℝ)) (hpc : (p:ℝ) < (critical d:ℝ))
    (hq : 0 < (q:ℝ)) (hq' : (q:ℝ) < 1) (k : ℕ) :
    volumeTail d q k ≤ 2 * volumeTail d p k +
      2 * (((q:ℝ) - p)^2 / ((q:ℝ)*(1-q))) * ((2*d:ℕ):ℝ) * susceptibility d p := by
  have hp' := hpc.trans_le (critical d).property.2
  rw [← mul_div_assoc]
  refine TiltBox.volumeTail_le_of_finite (LatticeSharp.summable hpc) le_rfl ?_
  intro V _ _ G r hD
  simpa only [mul_div_assoc] using TiltFinite.compare G r hD hp hp' hq hq'
    (fun A => k ≤ A.card)

end PercolationIR.TiltTransfer
