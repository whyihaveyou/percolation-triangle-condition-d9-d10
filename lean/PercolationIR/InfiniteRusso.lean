import PercolationIR.BoxDerivative
import PercolationIR.ExteriorLimit
import PercolationIR.KernelContinuity
import PercolationIR.DerivativeLimit
import PercolationIR.PathBK

/-! The infinite-volume derivative is obtained by dominated convergence
of the finite-box increments. The dominating kernel comes from a single
higher parameter at which the susceptibility is finite. -/
noncomputable section
open Filter Topology MeasureTheory Set SimpleGraph
open scoped Classical
namespace PercolationIR.InfiniteRusso
open BoxExhaustion BoxDerivative OrientedLimit BernoulliCluster KernelLimit LatticeApplication
open DeletionLattice KernelContinuity ExteriorLimit DerivativeLimit
variable {d : ℕ} {p q : unitInterval}

def H (d j : ℕ) (r : ℝ) := ∑ e ∈ directions d, ∑' bx, piece (cubes d j) (trunc r) e bx

def limitH (d : ℕ) (r : ℝ) := ∑ e ∈ directions d, ∑' bx, whole (trunc r) e bx

theorem whole_eq (p : unitInterval) (e : Site d) (bx : Site d × Site d) :
    whole p e bx = deleted p e bx := (deleted_eq_oriented p e bx).symm

theorem restored_mono (hpq : p ≤ q) (e : Site d) (bx : Site d × Site d) :
    restored p e bx ≤ restored q e bx := by
  unfold restored
  exact mul_le_mul (realKernel_mono _ _ p.property q.property hpq)
    (realKernel_mono _ _ p.property q.property hpq) (realKernel_nonneg _ _ _) (realKernel_nonneg _ _ _)

theorem piece_le (S : Set (Site d)) [Finite S] (hpq : p ≤ q) (e : Site d) (bx : Site d × Site d) :
    piece S p e bx ≤ restored q e bx := by
  refine le_trans ?_ (restored_mono hpq e bx)
  have h := boxOriented_le_fullTau_mul (lattice d) p S 0 bx.2 bx.1 (bx.1+e)
  rw [fullTau_eq_kernel lattice_adj p (bx.1+e) bx.2] at h
  rw [restored,realKernel_eq]
  exact h

theorem below (hpq : p ≤ q) (ht : Summable (realKernel d q)) : Summable (realKernel d p) :=
  ht.of_nonneg_of_le (realKernel_nonneg _ _) (fun x => realKernel_mono d x p.property q.property hpq)

theorem H_limit (ht : Summable (realKernel d p)) :
    Tendsto (fun j => H d j p) atTop (𝓝 (limitH d p)) := by
  simp only [H,limitH,trunc_val]
  refine tendsto_finsetSum _ fun e _ => tendsto_tsum_of_dominated_convergence
    (restored_sum p e ht).1 (fun bx => ?_) (Eventually.of_forall fun j bx => ?_)
  · exact boxOriented_convergence (lattice d) p (cubes d) 0 bx.2 bx.1 (bx.1+e)
  · rw [Real.norm_of_nonneg (show 0 ≤ piece (cubes d j) p e bx from measureReal_nonneg)]
    exact piece_le (cubes d j) le_rfl e bx

theorem H_bound (hpq : p ≤ q) (ht : Summable (realKernel d q)) (j : ℕ) :
    |H d j p| ≤ ∑ _e ∈ directions d, susceptibility d q ^ 2 := by
  simp only [H,trunc_val]
  have hn : 0 ≤ ∑ e ∈ directions d, ∑' bx, piece (cubes d j) p e bx :=
    Finset.sum_nonneg (fun _ _ => tsum_nonneg fun _ => measureReal_nonneg)
  rw [abs_of_nonneg hn]
  refine Finset.sum_le_sum fun e _ => ?_
  obtain ⟨hs,he⟩ := restored_sum q e ht
  have hl := piece_le (cubes d j) hpq e
  exact (Summable.tsum_le_tsum hl (hs.of_nonneg_of_le (fun _ => measureReal_nonneg) hl) hs).trans_eq he

theorem limit_continuous (ht : Summable (realKernel d q)) : ContinuousOn (limitH d) (Ioo 0 (q:ℝ)) := by
  refine continuousOn_finsetSum _ fun e _ => continuousOn_tsum (fun bx r hr => ?_)
    (restored_sum q e ht).1 (fun bx r hr => ?_)
  · let t : unitInterval := ⟨r,hr.1.le,hr.2.le.trans q.property.2⟩
    have htq : t < q := hr.2
    simp only [whole,fullOriented_eq,trunc]
    exact (continuousAt_oriented_real htq (finiteRoot_of_summable ht) bx.1 e bx.2).continuousWithinAt
  · let t : unitInterval := ⟨r,hr.1.le,hr.2.le.trans q.property.2⟩
    have htq : t ≤ q := hr.2.le
    change ‖whole (trunc (t:ℝ)) e bx‖ ≤ _
    rw [trunc_val, Real.norm_of_nonneg (show 0 ≤ whole t e bx from measureReal_nonneg),whole_eq]
    exact (deleted_le t e bx).trans (restored_mono htq e bx)

theorem box_identity (j : ℕ) (p : unitInterval) :
    ∃ a, HasDerivAt (boxChi d j) a (p:ℝ) ∧ (1-(p:ℝ))*a = H d j p := by
  let := Fintype.ofFinite (cubes d j)
  simp only [H,trunc_val]
  exact box_deriv (cubes d j) (zero_mem d j) p

/-- No differentiability, BK, resampling or interchange of limits is assumed. -/
theorem identity (hp : 0 < (p:ℝ)) (hpq : p < q) (hq : (q:ℝ) < 1)
    (ht : Summable (realKernel d q)) : RussoIdentity d p := by
  have hr (r : ℝ) (h : r ∈ Ioo 0 (q:ℝ)) : r ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2.le.trans hq.le⟩
  have h := exists_hasDerivAt_of_one_sub_mul (F := boxChi d) (H := H d)
    (f := susceptibility d) (h := limitH d) (C := ∑ _e ∈ directions d, susceptibility d q ^ 2)
    hq (fun j r h => box_identity j ⟨r,hr r h⟩)
    (fun r h => boxChi_limit ⟨r,hr r h⟩ (below (q := q) h.2.le ht))
    (fun r h => H_limit (p := ⟨r,hr r h⟩) (below (q := q) h.2.le ht))
    (fun j r h => H_bound (p := ⟨r,hr r h⟩) (q := q) h.2.le ht j)
    (limit_continuous ht) (p := (p:ℝ)) ⟨hp,hpq⟩
  simp only [limitH,trunc_val,whole_eq] at h
  exact h

/-- The loss statement needed by the quantitative endpoint theorem. -/
theorem deletion (i : Fin d) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ) ≤ 1/2) (hpq : p < q)
    (hq : (q:ℝ) < 1) (ht : Summable (realKernel d q)) :
    ∃ a loss : ℝ, ∃ e ∈ directions d, HasDerivAt (susceptibility d) a (p:ℝ) ∧
    0 ≤ loss ∧ loss ≤ 2*(d:ℝ) * susceptibility d p ^ 2 *
    (∑' xy, shiftedTriangleTerm (realKernel d p) e xy) ∧
    (1-(p:ℝ))*a = 2*(d:ℝ) * susceptibility d p ^ 2 - loss := by
  have ht' := below hpq.le ht
  exact loss_from_pointwise i p ht' (PathBK.pointwise_lattice p hp' ht') (identity hp hpq hq ht)

end PercolationIR.InfiniteRusso
