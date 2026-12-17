import PercolationIR.LatticeSharp
import PercolationIR.KernelContinuity
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Subcritical continuity in ℓ¹ and uniform control of the real Fourier transform.
All frequencies are allowed. No sign assumption on the transform is used. -/
noncomputable section
open Filter Topology Set
namespace PercolationIR.FourierContinuity
open BoxExhaustion KernelLimit KernelContinuity LatticeApplication

variable {d : ℕ} {p r q : ℝ}

/-- The real cosine transform on the whole lattice. -/
def f (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ :=
  ∑' x : Site d, realKernel d p x * Real.cos (∑ i, k i * (x i : ℝ))

def s {d : ℕ} (k : Fin d → ℝ) : ℝ := (∑ i, Real.cos (k i)) / (d : ℝ)

def error (d : ℕ) (p : ℝ) : ℝ := ⨆ k : Fin d → ℝ, (1 - s k) * f d p k - 1.30

def l1Diff (d : ℕ) (p r : ℝ) : ℝ := ∑' x, |realKernel d p x - realKernel d r x|

private theorem summable_on (hq : q < (critical d : ℝ)) (hp : p ∈ Icc 0 q) :
    Summable (realKernel d p) := LatticeSharp.real_summable hp.1 (hp.2.trans_lt hq)

/-- Use the clamped law for continuity at the left endpoint as well. -/
theorem continuousOn_coordinate (hq : q < (critical d : ℝ)) (x : Site d) :
    ContinuousOn (fun t => realKernel d t x) (Icc 0 q) := by
  intro p hp
  obtain ⟨r, hqr, hrc⟩ := exists_between hq
  have hr0 := hp.1.trans (hp.2.trans hqr.le)
  have hr1 := hrc.le.trans (critical d).property.2
  let u : unitInterval := ⟨p, hp.1, hp.2.trans (hqr.le.trans hr1)⟩
  let v : unitInterval := ⟨r, hr0, hr1⟩
  have huv : u < v := hp.2.trans_lt hqr
  have hv : FiniteRoot d v := finiteRoot_of_summable (LatticeSharp.real_summable hr0 hrc)
  have hc := (stable_event huv hv 0 x).continuousAt_real
  refine hc.continuousWithinAt.congr ?_ ?_
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hqr.le.trans hr1)⟩
    rw [projIcc_of_mem _ ht', realKernel, dite_eq_left ht']
    rfl
  · rw [projIcc_val, realKernel_eq]
    rfl

/-- The ℓ¹ distance tends to zero within the closed subcritical interval. -/
theorem tendsto_l1 (hq : q < (critical d : ℝ)) (hp : p ∈ Icc 0 q) :
    Tendsto (fun r => l1Diff d r p) (𝓝[Icc 0 q] p) (𝓝 0) := by
  have hq0 := hp.1.trans hp.2
  have hq1 := hq.le.trans (critical d).property.2
  have h : ContinuousOn (fun r => l1Diff d r p) (Icc 0 q) := by
    unfold l1Diff
    refine continuousOn_tsum (f := fun x r => |realKernel d r x - realKernel d p x|)
      (fun x => ((continuousOn_coordinate hq x).sub continuousOn_const).abs)
      ((LatticeSharp.real_summable hq0 hq).add (summable_on hq hp)) ?_
    intro x r hr
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (realKernel_nonneg _ _ _), abs_of_nonneg (realKernel_nonneg _ _ _)]
    exact add_le_add_left (realKernel_mono d x ⟨hr.1, hr.2.trans hq1⟩ ⟨hq0, hq1⟩ hr.2) _
  have ht : Tendsto (fun r => l1Diff d r p) (𝓝[Icc 0 q] p) (𝓝 (l1Diff d p p)) := h p hp
  simpa only [l1Diff, sub_self, abs_zero, tsum_zero] using ht

/-- The restricted kernel, bundled in the normed sequence space. -/
def kernelL1 (d : ℕ) (hq : q < (critical d : ℝ)) (p : Icc 0 q) :
    lp (fun _ : Site d => ℝ) 1 := by
  refine ⟨realKernel d p, ?_⟩
  change Memℓp (realKernel d p) 1
  apply (memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)).mpr
  simpa using (summable_on hq p.property).norm

@[simp] theorem kernelL1_apply (hq : q < (critical d : ℝ)) (p : Icc 0 q) (x : Site d) :
    kernelL1 d hq p x = realKernel d p x := rfl

theorem continuous_kernelL1 (hq : q < (critical d : ℝ)) : Continuous (kernelL1 d hq) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun r : Icc 0 q => l1Diff d r p) (𝓝 p) (𝓝 0) :=
    (tendsto_l1 hq p.property).comp (show Tendsto Subtype.val (𝓝 p) (𝓝[Icc 0 q] (p : ℝ))
      from (map_nhds_subtype_val p).le)
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp [l1Diff, Real.norm_eq_abs]

private theorem cos_norm (a t : ℝ) : ‖a * Real.cos t‖ ≤ |a| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one t)

theorem summable_cos (hp : Summable (realKernel d p)) (k : Fin d → ℝ) :
    Summable (fun x : Site d => realKernel d p x * Real.cos (∑ i, k i * (x i : ℝ))) :=
  hp.abs.of_norm_bounded (fun _ => cos_norm _ _)

theorem abs_f_le (hp : Summable (realKernel d p)) (k : Fin d → ℝ) :
    |f d p k| ≤ ∑' x, realKernel d p x := by
  rw [← Real.norm_eq_abs, f]
  have h := (summable_cos hp k).norm
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (fun x =>
    (cos_norm _ _).trans_eq (abs_of_nonneg (realKernel_nonneg d p x))) hp)

/-- A single ℓ¹ estimate works simultaneously at all frequencies. -/
theorem abs_f_sub_le (hp : Summable (realKernel d p)) (hr : Summable (realKernel d r))
    (k : Fin d → ℝ) : |f d p k - f d r k| ≤ l1Diff d p r := by
  have h := ((summable_cos hp k).sub (summable_cos hr k)).norm
  rw [← Real.norm_eq_abs, f, f, ← (summable_cos hp k).tsum_sub (summable_cos hr k)]
  refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_ (hp.sub hr).abs)
  intro x
  rw [← sub_mul]
  exact cos_norm _ _

theorem abs_s_le_one (k : Fin d → ℝ) : |s k| ≤ 1 := by
  by_cases hd : d = 0
  · simp [s, hd]
  rw [s, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd) : (0 : ℝ) < d)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.abs_cos_le_one (k i)))

theorem abs_one_sub_s_le (k : Fin d → ℝ) : |1 - s k| ≤ 2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  linarith only [abs_s_le_one k]

theorem bddAbove_error (hp : Summable (realKernel d p)) :
    BddAbove (range (fun k => (1 - s k) * f d p k - 1.30)) := by
  refine ⟨2 * (∑' x, realKernel d p x) - 1.30, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine sub_le_sub ((le_abs_self _).trans ?_) le_rfl
  rw [abs_mul]
  exact mul_le_mul (abs_one_sub_s_le k) (abs_f_le hp k) (abs_nonneg _) (by norm_num)

theorem le_error (hp : Summable (realKernel d p)) (k : Fin d → ℝ) :
    (1 - s k) * f d p k - 1.30 ≤ error d p := le_ciSup (bddAbove_error hp) k

private theorem error_sub_le (hp : Summable (realKernel d p)) (hr : Summable (realKernel d r)) :
    error d p - error d r ≤ 2 * l1Diff d p r := by
  apply sub_le_iff_le_add.mpr
  refine ciSup_le fun k => ?_
  have h : (1 - s k) * (f d p k - f d r k) ≤ 2 * l1Diff d p r := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_one_sub_s_le k) (abs_f_sub_le hp hr k) (abs_nonneg _) (by norm_num)
  linarith only [h, le_error hr k]

/-- A uniform bound for the change in the supremum. No maximizer is required. -/
theorem abs_error_sub_le (hp : Summable (realKernel d p)) (hr : Summable (realKernel d r)) :
    |error d p - error d r| ≤ 2 * l1Diff d p r := by
  have he : l1Diff d r p = l1Diff d p r := tsum_congr fun _ => abs_sub_comm _ _
  exact abs_sub_le_iff.mpr ⟨error_sub_le hp hr, he ▸ error_sub_le hr hp⟩

theorem continuousOn_f (hq : q < (critical d : ℝ)) (k : Fin d → ℝ) :
    ContinuousOn (fun p => f d p k) (Icc 0 q) := by
  intro p hp
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_l1 hq hp)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  exact abs_f_sub_le (summable_on hq hr) (summable_on hq hp) k

/-- Continuity of the supremum over all real frequencies on `[0,q]`. -/
theorem continuousOn_error (hq : q < (critical d : ℝ)) : ContinuousOn (error d) (Icc 0 q) := by
  intro p hp
  have ht := (tendsto_l1 hq hp).const_mul (2 : ℝ)
  rw [mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  exact abs_error_sub_le (summable_on hq hr) (summable_on hq hp)

end PercolationIR.FourierContinuity
