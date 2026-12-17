import PercolationIR.StartSharp
import PercolationIR.ExitBox
import PercolationIR.ExitPath
import PercolationIR.ExitCriterion

/-! The finite-set susceptibility criterion and critical divergence on the
nearest-neighbour lattice. The proof includes the endpoint p = 1. -/
noncomputable section
open Filter Topology SimpleGraph MeasureTheory Set
open scoped Classical
namespace PercolationIR.ExitSharp
open BoxExhaustion LatticeApplication KernelLimit StartSharp ExitBox ExitPath
variable {d : ℕ} {p : unitInterval} {S : Finset (Site d)}

theorem pointwise (h0 : 0 ∈ S) (p : unitInterval) (x : Site d) (hx : x ∉ S) :
    realKernel d p x ≤ ∑ be ∈ exits S, exitWeight S p be * realKernel d p (x-(be.1+be.2)) := by
  rw [realKernel_eq]
  refine (lattice_exit_bound p h0 hx).trans_eq ?_
  let f : Site d × Site d → Site d × Site d := fun be => (be.1,be.1+be.2)
  have fi : Function.Injective f := by
    rintro ⟨b,e⟩ ⟨c,u⟩ h
    change (b,b+e) = (c,c+u) at h
    obtain ⟨rfl,h2⟩ := Prod.mk.inj h
    rw [add_left_cancel h2]
  change (∑ ab ∈ (exits S).image f, _) = _
  rw [Finset.sum_image fi.injOn]
  refine Finset.sum_congr rfl fun be _ => ?_
  simp only [f,exitWeight,fullTau_comm (lattice d) p (be.1+be.2) x,
    fullTau_eq_kernel lattice_adj p x (be.1+be.2)]
  rw [mul_comm _ (p:ℝ)]

theorem summable_of_exit (h0 : 0 ∈ S) (h : exitSum S p < 1) : Summable (realKernel d p) := by
  refine ExitCriterion.summable (b := fun be => be.1 + be.2) (S := S) (E := exits S)
    (w := exitWeight S p) (realKernel_nonneg d p) ?_ (fun be _ => exitWeight_nonneg S p be) h
    (pointwise h0 p)
  intro x
  rw [realKernel_eq]
  exact measureReal_le_one

theorem exit_iff (p : unitInterval) : Summable (realKernel d p) ↔
    ∃ S : Finset (Site d), 0 ∈ S ∧ exitSum S p < 1 := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_cube p h
    exact ⟨_,zero_mem_cube d n,hn⟩
  · rintro ⟨_,h0,hs⟩
    exact summable_of_exit h0 hs

theorem right_open (hp : p < 1) (h : Summable (realKernel d p)) :
    ∃ q : unitInterval, p < q ∧ Summable (realKernel d q) := by
  obtain ⟨_,q,h0,hpq,_,hs⟩ := exists_larger hp h
  exact ⟨q,hpq,summable_of_exit h0 hs⟩

/-- At unit density all of one coordinate ray is connected, almost surely. -/
theorem nonsummable_one (i : Fin d) : ¬ Summable (realKernel d (1:unitInterval)) := by
  intro h
  have hf := KernelContinuity.finiteRoot_of_summable (q := 1) h
  let f : ℕ → Site d := fun n => n • axis i
  have hi : Function.Injective f := by
    intro n m he
    have he' := congrFun he i
    simpa [f,axis] using he'
  have ha (n : ℕ) : ∀ᵐ ω ∂(BernoulliCluster.μ d 1), ω ∈ event (lattice d) (f n) (f (n+1)) := by
    have hadj : (lattice d).Adj (f n) (f (n+1)) := by
      rw [lattice_adj,show f (n+1) - f n = axis i by simp only [f, succ_nsmul, add_sub_cancel_left]]
      exact (mem_directions _).mpr (.inl ⟨i,rfl⟩)
    have hv : fullTau (lattice d) 1 (f n) (f (n+1)) = 1 :=
      le_antisymm measureReal_le_one (adjacent_lower 1 hadj)
    rw [ae_iff,← measureReal_eq_zero_iff]
    change (law _ (1:unitInterval)).real (event (lattice d) (f n) (f (n+1)))ᶜ = 0
    rw [probReal_compl_eq_one_sub (measurable_event _ _ _)]
    exact sub_eq_zero.mpr hv.symm
  obtain ⟨ω,hω,ho⟩ := (hf.and (ae_all_iff.mpr ha)).exists
  apply (Set.infinite_range_of_injective hi)
  refine hω.subset ?_
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero =>
    rw [show f 0 = 0 by simp [f]]
    exact Reachable.refl _
  | succ n ih => exact Reachable.trans ih (ho n)

theorem nonsummable_critical (i : Fin d) : ¬ Summable (realKernel d (critical d)) := by
  intro h
  rcases (show critical d ≤ 1 from (critical d).property.2).eq_or_lt with he | hl
  · rw [he] at h
    exact nonsummable_one i h
  · exact (lt_irrefl _) (lt_critical_of_exists_summable (right_open hl h))

theorem subcritical (i : Fin d) (h : Summable (realKernel d p)) : (p:ℝ) < (critical d:ℝ) :=
  lt_critical_of_summable h (nonsummable_critical i)

end PercolationIR.ExitSharp
