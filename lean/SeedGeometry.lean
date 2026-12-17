import PercolationIR.SeedInverse
import PercolationIR.SeedBypass

open SimpleGraph
namespace PercolationIR.SeedGeometry
open BoxExhaustion SeedSymmetry

theorem cut_adj {d : ℕ} (e z y : Site d) (hz : z ≠ e) :
    ((lattice d).deleteEdges {s(0,e)}).Adj z y ↔
      (lattice d).Adj z y ∧ (z = 0 → y ≠ e) := by
  simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, hz, false_and, or_false,
    not_and]

theorem puncture_adj {d : ℕ} (z y : Site d) (hz : z ≠ 0) :
    (puncture 0).Adj z y ↔ (lattice d).Adj z y ∧ y ≠ 0 := by
  rw [puncture, deleteIncidenceSet_adj]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hz, h.2⟩⟩

theorem sum_shift {d : ℕ} {G : Site d → ℝ}
    (hwalk : ∀ z, ∑ e ∈ directions d, G (z-e) = (2*d : ℝ)*(G z - if z = 0 then 1 else 0))
    (e z : Site d) (hz : z ≠ e) (a c : ℝ) :
    (∑ y ∈ (directions d).image (fun e => z-e), c*(G (y-e) - a*G y)) =
      (2*d : ℝ)*(c*(G (z-e)-a*G z)) + if z = 0 then (2*d : ℝ)*a*c else 0 := by
  have hs : (∑ u ∈ directions d, G (z - u - e)) = (2*d : ℝ) * G (z - e) := by
    simp_rw [sub_right_comm z _ e]
    rw [hwalk, ite_eq_right (sub_ne_zero.mpr hz), sub_zero]
  have hinj : Function.Injective (fun u : Site d => z - u) := (Equiv.subLeft z).injective
  rw [Finset.sum_image hinj.injOn, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hwalk]
  split <;> ring

end PercolationIR.SeedGeometry
