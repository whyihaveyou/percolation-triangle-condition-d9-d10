import PercolationIR.RussoBridge
import PercolationIR.ClusterResampling

/-! Closed-pivotal identities with the deleted component resampled. -/
noncomputable section
open SimpleGraph
open scoped Classical
namespace PercolationIR.FiniteDeletion
open FirstEdgeFinite PivotalBridge ClusterResampling RussoBridge
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Delete the current component of `r` and use fresh bits for the exterior. -/
def term (G : SimpleGraph V) (p : ℝ) (r t a b : V) : ℝ :=
  ∑ ω, if a ∈ cluster G r ω then mass p ω * tauOff G p (cluster G r ω) b t else 0

theorem two_point_deleted (G : SimpleGraph V) (p : ℝ) (r t : V) :
    (1-p) * deriv (fun q => tau G q r t) p =
      ∑ ab ∈ arcs G, term G p r t ab.1 ab.2 := by
  rw [two_point]
  exact Finset.sum_congr rfl fun ab _ => prob_oriented_resampled G p r t ab.1 ab.2

/-- Finite-volume version of equation (2.2), with the exact closed-edge factor. -/
theorem susceptibility_deleted (G : SimpleGraph V) (p : ℝ) (r : V) :
    (1-p) * deriv (fun q => ∑ t, tau G q r t) p =
      ∑ ab ∈ arcs G, ∑ t, term G p r t ab.1 ab.2 := by
  rw [susceptibility_directed]
  exact Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl
    fun t _ => prob_oriented_resampled G p r t ab.1 ab.2

end PercolationIR.FiniteDeletion
