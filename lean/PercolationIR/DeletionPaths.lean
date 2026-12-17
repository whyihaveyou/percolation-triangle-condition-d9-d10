import PercolationIR.DeletionLattice

/-! Reduction of the infinite-lattice deletion loss to two single-sample
path estimates. All sums here are over the actual countable lattice. -/
noncomputable section
open MeasureTheory Set SimpleGraph
open scoped Classical ENNReal
namespace PercolationIR.DeletionPaths
open BoxExhaustion BernoulliCluster KernelLimit LatticeApplication DeletionDiagram DeletionLattice
variable {d : ℕ}

/-- Countable union bound with a separately summable real majorant. -/
theorem union_bound {α ι : Type*} [MeasurableSpace α] [Countable ι] {ν : Measure α}
    [IsFiniteMeasure ν] {A : Set α} {f : ι → Set α} {b : ι → ℝ}
    (hA : A ⊆ ⋃ i, f i) (hb : Summable b) (hle : ∀ i, ν.real (f i) ≤ b i) :
    ν.real A ≤ ∑' i, b i := by
  have hn (i : ι) : 0 ≤ b i := measureReal_nonneg.trans (hle i)
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn), ENNReal.ofReal_tsum_of_nonneg hn hb,
    ofReal_measureReal]
  refine (measure_mono hA).trans ((measure_iUnion_le f).trans (ENNReal.tsum_le_tsum fun i => ?_))
  rw [← ofReal_measureReal (μ := ν) (s := f i)]
  exact ENNReal.ofReal_le_ofReal (hle i)

/-- A simple open path through `y`, including either endpoint. -/
def via (u y x : Site d) : Set (Ω d) :=
  {ω | ∃ w : (FirstEdgeFinite.openGraph (lattice d) ω).Walk u x, w.IsPath ∧ y ∈ w.support}

def joint (b y : Site d) : Set (Ω d) :=
  {ω | b ∈ rootCluster d ω ∧ y ∈ rootCluster d ω}

def full (e : Site d) (bx : Site d × Site d) : Set (Ω d × Ω d) :=
  (event (lattice d) 0 bx.1) ×ˢ (event (lattice d) (bx.1+e) bx.2)

theorem defect_eq (p : unitInterval) (e : Site d) (bx : Site d × Site d) :
    defect p e bx = ((μ d p).prod (μ d p)).real (full e bx \ surviving d e bx) := by
  have sub : surviving d e bx ⊆ full e bx := by
    rintro ω ⟨hb,_,_,w,_⟩
    exact ⟨hb,⟨w⟩⟩
  rw [measureReal_sdiff sub (measurable_surviving _ _), defect, deleted, full,
    measureReal_prod_prod, restored, realKernel_eq]
  rw [show (μ d p).real (event (lattice d) (bx.1+e) bx.2) =
    kernel (lattice d) p (bx.1+e-bx.2) from fullTau_eq_kernel lattice_adj p _ _]
  rfl

/-- Choose any simple path in the restored sample. If it avoids the root
cluster then it survives, even when the second path has length zero. -/
theorem lost_subset (e : Site d) (bx : Site d × Site d) :
    full e bx \ surviving d e bx ⊆
      ⋃ y, (joint bx.1 y) ×ˢ (via (bx.1+e) y bx.2) := by
  rintro ω ⟨⟨hb,hx⟩,hdel⟩
  obtain ⟨w,hw⟩ := Reachable.exists_isPath hx
  have hit : ∃ y ∈ w.support, y ∈ rootCluster d ω.1 := by
    by_contra! off
    exact hdel ⟨hb,off _ w.start_mem_support,off _ w.end_mem_support,w,off⟩
  obtain ⟨y,hy,hky⟩ := hit
  exact Set.mem_iUnion.mpr ⟨y,⟨hb,hky⟩,w,hw,hy⟩

/-- BK on the two segments of a simple path, in one sample. -/
def TwoArm (d : ℕ) (p : unitInterval) : Prop :=
  ∀ u y x : Site d, (μ d p).real (via u y x) ≤ realKernel d p (u-y) * realKernel d p (y-x)

/-- The three-terminal tree-graph inequality, also in one sample. -/
def Tree (d : ℕ) (p : unitInterval) : Prop :=
  ∀ b y : Site d, (μ d p).real (joint b y) ≤ ∑' z,
    realKernel d p z * realKernel d p (b-z) * realKernel d p (y-z)

theorem pointwise (p : unitInterval) (ht : Summable (realKernel d p))
    (two : TwoArm d p) (tree : Tree d p) : PointwiseBound d p := by
  intro e _ bx
  have hn := realKernel_nonneg d p
  have hu (x : Site d) : realKernel d p x ≤ 1 := by
    rw [realKernel_eq]
    exact measureReal_le_one
  have h := ((five_sum ht hn (kernel_even p) (shifted_summable ht hn hu e)).1.prod_factor bx)
  rw [defect_eq, h.tsum_prod]
  refine union_bound (lost_subset e bx) h.prod fun y => ?_
  rw [measureReal_prod_prod]
  have hb := mul_le_mul (tree bx.1 y) (two (bx.1+e) y bx.2) measureReal_nonneg
    (measureReal_nonneg.trans (tree bx.1 y))
  refine hb.trans_eq ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun z => by simp only [five, mul_assoc]

end PercolationIR.DeletionPaths
