import PercolationIR.WeightedExit

/-! Uniform continuity in the spatial argument of the weighted convolution
as a function of the bond parameter on compact subcritical intervals.
The estimate uses an injective slice of the difference of two product kernels. -/
noncomputable section
open Filter Topology Set
namespace PercolationIR.SpatialContinuity
open BoxExhaustion KernelLimit LatticeApplication WeightedExit FourierContinuity
variable {d : ℕ} {p q r : ℝ}

def product (d : ℕ) (p : ℝ) (z : Site d × Site d) : ℝ :=
  (rad z.1 * realKernel d p z.1) * realKernel d p z.2

def slice (x y : Site d) : Site d × Site d := (y,x-y)

def W (d : ℕ) (p : ℝ) (x : Site d) := ∑' y, product d p (slice x y)

def change (d : ℕ) (p r : ℝ) : ℝ := ∑' z, |product d p z - product d r z|

theorem product_nonneg (d : ℕ) (p : ℝ) (z : Site d × Site d) : 0 ≤ product d p z :=
  mul_nonneg (mul_nonneg (rad_nonneg _) (realKernel_nonneg _ _ _)) (realKernel_nonneg _ _ _)

theorem product_summable (hp : 0 ≤ p) (hc : p < (critical d : ℝ)) : Summable (product d p) :=
  (WeightedExit.summable hp hc).mul_of_nonneg (LatticeSharp.real_summable hp hc)
    (fun x => mul_nonneg (rad_nonneg x) (realKernel_nonneg d p x)) (realKernel_nonneg d p)

theorem slice_injective (x : Site d) : Function.Injective (slice x) :=
  fun _ _ h => congrArg Prod.fst h

theorem W_le (hp : Summable (product d p)) (x : Site d) : W d p x ≤ ∑' z, product d p z :=
  tsum_comp_le_tsum_of_inj hp (product_nonneg d p) (slice_injective x)

theorem diff_le (hp : Summable (product d p)) (hr : Summable (product d r)) (x : Site d) :
    |W d p x - W d r x| ≤ change d p r := by
  have hi := slice_injective x
  have hu := hp.comp_injective hi
  have hv := hr.comp_injective hi
  change |tsum (product d p ∘ slice x) - tsum (product d r ∘ slice x)| ≤ _
  rw [← hu.tsum_sub hv, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hu.sub hv).norm).trans ?_
  simp only [Real.norm_eq_abs]
  exact tsum_comp_le_tsum_of_inj (hp.sub hr).abs (fun z => abs_nonneg _) hi

theorem change_tends (hq : q < (critical d : ℝ)) (hp : p ∈ Icc 0 q) :
    Tendsto (fun r => change d r p) (𝓝[Icc 0 q] p) (𝓝 0) := by
  have hq0 := hp.1.trans hp.2
  have hq1 := hq.le.trans (critical d).property.2
  have h : ContinuousOn (fun r => change d r p) (Icc 0 q) := by
    refine continuousOn_tsum (f := fun z r => |product d r z - product d p z|) ?_
      ((product_summable hq0 hq).add (product_summable hp.1 (hp.2.trans_lt hq))) ?_
    · intro z
      exact (((continuousOn_const.mul (continuousOn_coordinate hq z.1)).mul
        (continuousOn_coordinate hq z.2)).sub continuousOn_const).abs
    · intro z r hr
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (product_nonneg _ _ _),abs_of_nonneg (product_nonneg _ _ _)]
      have hle (x : Site d) := realKernel_mono d x ⟨hr.1,hr.2.trans hq1⟩ ⟨hq0,hq1⟩ hr.2
      exact add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left (hle z.1) (rad_nonneg _))
        (hle z.2) (realKernel_nonneg _ _ _) (mul_nonneg (rad_nonneg _) (realKernel_nonneg _ _ _))) _
  have ht : Tendsto (fun r => change d r p) (𝓝[Icc 0 q] p) (𝓝 (change d p p)) := h p hp
  simpa only [change,sub_self,abs_zero,tsum_zero] using ht

/-- Each index specifies one spatial displacement and its allowed value.
Repeated displacements and infinite classes cause no issue. -/
def excess {ι : Type*} (x : ι → Site d) (cap : ι → ℝ) (p : ℝ) := ⨆ i, W d p (x i) - cap i

variable {ι : Type*} {x : ι → Site d} {cap : ι → ℝ}

theorem le_excess (hcap : ∀ i, 0 ≤ cap i) (hp : Summable (product d p)) (i : ι) :
    W d p (x i) - cap i ≤ excess x cap p := by
  apply le_ciSup _ i
  refine ⟨∑' z, product d p z, ?_⟩
  rintro _ ⟨j,rfl⟩
  exact (sub_le_self _ (hcap j)).trans (W_le hp (x j))

variable [Nonempty ι]

private theorem excess_sub (hcap : ∀ i, 0 ≤ cap i)
    (hp : Summable (product d p)) (hr : Summable (product d r)) :
    excess x cap p - excess x cap r ≤ change d p r := by
  apply sub_le_iff_le_add.mpr
  refine ciSup_le fun i => ?_
  linarith only [le_excess (x:=x) hcap hr i, (abs_le.mp (diff_le hp hr (x i))).2]

theorem continuousOn_excess (hq : q < (critical d : ℝ)) (hcap : ∀ i, 0 ≤ cap i) :
    ContinuousOn (excess x cap) (Icc 0 q) := by
  intro p hp
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (change_tends hq hp)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  have hs := product_summable hp.1 (hp.2.trans_lt hq)
  have ht := product_summable hr.1 (hr.2.trans_lt hq)
  have he : change d p r = change d r p := tsum_congr fun _ => abs_sub_comm _ _
  exact abs_sub_le_iff.mpr ⟨excess_sub hcap ht hs, he ▸ excess_sub hcap hs ht⟩

theorem continuousOn_max (hq : q < (critical d : ℝ)) (hcap : ∀ i, 0 ≤ cap i) :
    ContinuousOn (fun p => max (error d p) (excess x cap p)) (Icc 0 q) :=
  (continuousOn_error hq).sup (continuousOn_excess hq hcap)

end PercolationIR.SpatialContinuity
