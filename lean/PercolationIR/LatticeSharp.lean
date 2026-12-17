import PercolationIR.SharpRate
import PercolationIR.SharpFinite
import PercolationIR.SharpLimit

/-! Sharpness for the product bond measure on the nearest-neighbour lattice,
using the finite-set argument of Duminil-Copin and Tassion. All derivatives
are taken before the infinite-volume limit. -/
noncomputable section
open SimpleGraph MeasureTheory Set
open scoped Classical
namespace PercolationIR.LatticeSharp
open FirstEdgeFinite BoxExhaustion BernoulliCluster KernelLimit LatticeApplication
open SharpPivot SharpEmbed SharpLimit
variable {d : ℕ} {p q : unitInterval}

/-- If susceptibility is infinite at `p`, the probability of exiting any
finite set at `q` is bounded below by a constant independent of the set. -/
theorem out_lower (hp : ¬ Summable (realKernel d p)) (hpq : p < q) (hq : (q:ℝ) < 1)
    (S : Finset (Site d)) (h0 : 0 ∈ S) :
    ((q:ℝ)-p) / (q * (1-(p:ℝ))) ≤ (μ d q).real (out d S) := by
  rw [out_eq_prob h0]
  have hlt : (p:ℝ) < q := hpq
  refine SharpRate.integrated (f := fun r => prob r (hit (graph S) (root S h0) (outer S)))
    p.property.1 hlt hq (prob_nonneg p.property.1 p.property.2 _)
    (SharpFinite.differentiable_hit _ _ _) ?_
  intro x hx
  let r : unitInterval := ⟨x,p.property.1.trans hx.1.le,hx.2.le.trans q.property.2⟩
  refine SharpFinite.differential (graph S) (root S h0) (outer S) r ?_
  intro A hA
  obtain ⟨ha,hb⟩ := (mem_admissible _ _ A).mp hA
  rw [phi_eq A _ (root_val h0) (cover_of_disjoint hb) r]
  have hm := mem_project.mpr ha
  rw [root_val] at hm
  exact SharpRate.large_exits hp (show p ≤ r from hx.1.le) (project A) hm

theorem theta_lower (hp : ¬ Summable (realKernel d p)) (hpq : p < q) (hq : (q:ℝ) < 1) :
    ((q:ℝ)-p) / (q * (1-(p:ℝ))) ≤ theta d q :=
  le_theta_of_out (out_lower hp hpq hq)

/-- The converse of `ExitSharp.subcritical`, proved without assuming
continuity of the infinite-cluster probability at criticality. -/
theorem summable (hp : (p:ℝ) < (critical d : ℝ)) : Summable (realKernel d p) := by
  by_contra h
  obtain ⟨r,hpr,hrc⟩ := exists_between hp
  have hr := p.property.1.trans_lt hpr
  have hr1 := hrc.trans_le (critical d).property.2
  let q : unitInterval := ⟨r,hr.le,hr1.le⟩
  have hq : 0 < theta d q := lt_of_lt_of_le
    (div_pos (sub_pos.mpr hpr) (mul_pos hr (sub_pos.mpr (hpr.trans hr1))))
    (theta_lower h (q := q) hpr hr1)
  exact hrc.not_ge (show critical d ≤ q from
    sInf_le (s := {p : unitInterval | 0 < theta d p}) hq)

theorem real_summable {r : ℝ} (h0 : 0 ≤ r) (hr : r < (critical d : ℝ)) :
    Summable (realKernel d r) :=
  summable (p := ⟨r,h0,hr.le.trans (critical d).property.2⟩) hr

theorem iff_subcritical (i : Fin d) (p : unitInterval) :
    Summable (realKernel d p) ↔ (p:ℝ) < (critical d : ℝ) :=
  ⟨ExitSharp.subcritical i, summable⟩

/-- Sharpness with an arbitrary summable starting parameter. -/
theorem sharp (i : Fin d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : Summable (realKernel d s)) : Sharpness d s :=
  ⟨ExitSharp.subcritical (p := ⟨s,hs,hs'⟩) i h,
    fun _ hr => real_summable (hs.trans hr.1) hr.2, ExitSharp.nonsummable_critical i⟩

/-- The one-sided mean-field lower bound follows even without the triangle condition. -/
theorem supercritical (i : Fin d) (hc : critical d < q) (hq : (q:ℝ) < 1) :
    ((q:ℝ)-critical d) / (q * (1-(critical d:ℝ))) ≤ theta d q :=
  theta_lower (ExitSharp.nonsummable_critical i) hc hq

end PercolationIR.LatticeSharp
