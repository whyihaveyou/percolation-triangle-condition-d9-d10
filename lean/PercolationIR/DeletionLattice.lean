import PercolationIR.DeletionDiagram
import PercolationIR.LatticeCore

/-! Two independent lattice configurations for the deletion identity. The
pointwise estimate and Russo identity are proved in PathBK and InfiniteRusso. -/
noncomputable section
open Filter Topology MeasureTheory Set SimpleGraph
open scoped Classical
namespace PercolationIR.DeletionLattice
open BoxExhaustion BernoulliCluster KernelLimit LatticeApplication DeletionDiagram
variable {d : ℕ}

/-- Deleted vertices stay in the ambient type with all incident edges closed.
The endpoint conditions remove the empty path at a deleted vertex. -/
def surviving (d : ℕ) (e : Site d) (bx : Site d × Site d) : Set (Ω d × Ω d) :=
  {ω | bx.1 ∈ rootCluster d ω.1 ∧ bx.1+e ∉ rootCluster d ω.1 ∧ bx.2 ∉ rootCluster d ω.1 ∧
    ∃ w : (FirstEdgeFinite.openGraph (lattice d) ω.2).Walk (bx.1+e) bx.2,
      ∀ y ∈ w.support, y ∉ rootCluster d ω.1}

/-- The avoidance condition uses only finitely many vertices of one walk.
This description works even when the deleted cluster is infinite. -/
theorem surviving_eq (e : Site d) (bx : Site d × Site d) :
    surviving d e bx = ⋃ F : Finset (Site d),
      ({ω | bx.1 ∈ rootCluster d ω} ∩ ⋂ y ∈ F, {ω | y ∈ rootCluster d ω}ᶜ) ×ˢ
      boxEvent (lattice d) (F : Set (Site d)) (bx.1+e) bx.2 := by
  ext ω
  constructor
  · rintro ⟨hb, _, _, w, hw⟩
    let F := w.support.toFinset
    have hh (x : Site d) (hx : x ∈ w.support) : x ∈ (F : Set (Site d)) :=
      List.mem_toFinset.mpr hx
    refine Set.mem_iUnion.mpr ⟨F, ⟨hb, ?_⟩, hh _ w.start_mem_support,
      hh _ w.end_mem_support, ⟨w.induce (F : Set (Site d)) hh⟩⟩
    exact Set.mem_iInter₂.mpr fun y hy => hw y (List.mem_toFinset.mp hy)
  · intro h
    obtain ⟨F,⟨hb,hF⟩,hs,ht,⟨w⟩⟩ := Set.mem_iUnion.mp h
    have off (y : Site d) (hy : y ∈ F) : y ∉ rootCluster d ω.1 :=
      Set.mem_iInter₂.mp hF y hy
    refine ⟨hb,off _ hs,off _ ht,w.map (SimpleGraph.Embedding.induce (F : Set (Site d))).toHom,?_⟩
    intro y hy
    erw [Walk.support_map] at hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact off _ z.property

theorem measurable_surviving (e : Site d) (bx : Site d × Site d) :
    MeasurableSet (surviving d e bx) := by
  rw [surviving_eq]
  refine MeasurableSet.iUnion fun F => MeasurableSet.prod ?_
    (measurable_boxEvent (lattice d) (F : Set (Site d)) _ _)
  exact (measurable_mem d 0 bx.1).inter (MeasurableSet.biInter (Finset.countable_toSet F)
    (fun y _ => (measurable_mem d 0 y).compl))

def deleted (p : unitInterval) (e : Site d) (bx : Site d × Site d) : ℝ :=
  ((μ d p).prod (μ d p)).real (surviving d e bx)

def restored (p : unitInterval) (e : Site d) (bx : Site d × Site d) : ℝ :=
  realKernel d p bx.1 * realKernel d p (bx.1+e-bx.2)

theorem deleted_le (p : unitInterval) (e : Site d) (bx : Site d × Site d) :
    deleted p e bx ≤ restored p e bx := by
  let A := event (lattice d) 0 bx.1
  let B := event (lattice d) (bx.1+e) bx.2
  have sub : surviving d e bx ⊆ A ×ˢ B := by
    rintro ω ⟨hb,_,_,w,_⟩
    exact ⟨hb,⟨w⟩⟩
  refine (measureReal_mono (μ := (μ d p).prod (μ d p)) sub).trans_eq ?_
  rw [measureReal_prod_prod, restored, realKernel_eq]
  exact congrArg ((μ d p).real A * ·) (fullTau_eq_kernel lattice_adj p (bx.1+e) bx.2)

theorem restored_sum (p : unitInterval) (e : Site d) (ht : Summable (realKernel d p)) :
    Summable (restored p e) ∧ ∑' bx, restored p e bx = susceptibility d p ^ 2 := by
  let f : (Site d × Site d) ≃ (Site d × Site d) :=
    { toFun := fun q => (q.1, q.1+e-q.2)
      invFun := fun q => (q.1, q.1+e-q.2)
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
  let g := fun q : Site d × Site d => realKernel d p q.1 * realKernel d p q.2
  have hg : Summable g := ht.mul_of_nonneg ht (realKernel_nonneg d p) (realKernel_nonneg d p)
  refine ⟨f.summable_iff.mpr hg, ?_⟩
  change (∑' bx, g (f bx)) = _
  rw [f.tsum_eq, hg.tsum_prod]
  simp only [g, tsum_mul_left, tsum_mul_right, susceptibility, sq]

theorem kernel_even (p : unitInterval) (x : Site d) : realKernel d p (-x) = realKernel d p x := by
  rw [realKernel_eq]
  have h := fullTau_eq_kernel lattice_adj p 0 x
  rw [zero_sub] at h
  exact h.symm

def defect (p : unitInterval) (e : Site d) (bx : Site d × Site d) :=
  restored p e bx - deleted p e bx

/-- This is the local estimate obtained by applying BK at the deleted vertex
and then at the branch vertex of a three-arm tree. -/
def PointwiseBound (d : ℕ) (p : unitInterval) : Prop :=
  ∀ e ∈ directions d, ∀ bx, defect p e bx ≤ ∑' yz, five (realKernel d p) e (bx,yz)

/-- This identity has no loss or triangle parameter in its statement. -/
def RussoIdentity (d : ℕ) (p : unitInterval) : Prop :=
  ∃ a, HasDerivAt (susceptibility d) a (p:ℝ) ∧
    (1-(p:ℝ))*a = ∑ e ∈ directions d, ∑' bx, deleted p e bx

theorem sum_defect (p : unitInterval) (e : Site d) (ht : Summable (realKernel d p)) :
    (∑' bx, deleted p e bx) = susceptibility d p ^ 2 - ∑' bx, defect p e bx := by
  obtain ⟨hr,he⟩ := restored_sum p e ht
  have hd : Summable (deleted p e) := hr.of_nonneg_of_le (fun _ => measureReal_nonneg) (deleted_le p e)
  simp only [defect]
  rw [hr.tsum_sub hd, he, sub_sub_cancel]

theorem loss_from_pointwise (i : Fin d) (p : unitInterval) (ht : Summable (realKernel d p))
    (bk : PointwiseBound d p) (russo : RussoIdentity d p) :
    ∃ a loss : ℝ, ∃ e ∈ directions d, HasDerivAt (susceptibility d) a (p:ℝ) ∧
    0 ≤ loss ∧ loss ≤ 2*(d:ℝ) * susceptibility d p ^ 2 *
    (∑' xy, shiftedTriangleTerm (realKernel d p) e xy) ∧
    (1-(p:ℝ))*a = 2*(d:ℝ) * susceptibility d p ^ 2 - loss := by
  let U := fun e => ∑' xy, shiftedTriangleTerm (realKernel d p) e xy
  have h1 (x : Site d) : realKernel d p x ≤ 1 := by
    rw [realKernel_eq]
    exact measureReal_le_one
  have h (e : Site d) (he : e ∈ directions d) := deletion_bound ht (realKernel_nonneg d p) h1
    (kernel_even p) (defect p e) (fun bx => sub_nonneg.mpr (deleted_le p e bx)) (bk e he)
  obtain ⟨a,ha,hder⟩ := russo
  obtain ⟨e,he,hem⟩ := (directions d).exists_max_image U
    ⟨axis i, (mem_directions _).mpr (.inl ⟨i,rfl⟩)⟩
  refine ⟨a, ∑ f ∈ directions d, ∑' bx, defect p f bx, e, he, ha,
    Finset.sum_nonneg (fun f hf => (h f hf).2.1), ?_, ?_⟩
  · have hb : ∀ f ∈ directions d, (∑' bx, defect p f bx) ≤ susceptibility d p ^ 2 * U e :=
      fun f hf => (h f hf).2.2.trans (mul_le_mul_of_nonneg_left (hem f hf) (sq_nonneg _))
    have hh := Finset.sum_le_card_nsmul _ _ _ hb
    simpa only [nsmul_eq_mul, card_directions, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc] using hh
  · rw [hder]
    simp only [fun e => sum_defect p e ht, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul,card_directions,Nat.cast_mul,Nat.cast_ofNat]

end PercolationIR.DeletionLattice
