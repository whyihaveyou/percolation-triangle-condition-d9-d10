import PercolationIR.ClusterLaplace
import PercolationIR.TailSqrt

/-!
# The window, the published comparisons, and the physical magnetic response

A single shifted bound on the closed bootstrap set feeds both the Russo loss
estimate and the critical limit. AN and BA enter through `TriangleEstimates`.
No extra bound on the magnetization is required.
-/
open Set MeasureTheory Filter Topology
noncomputable section
namespace PercolationIR
variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω]
    {χ E : ℝ → ℝ} {pc s P n u cap : ℝ} {τ : ℝ → G → ℝ} {τc : G → ℝ} {e : G}

/-- A joint model input. The same `U p` controls the loss and every finite
shifted sum. The bound `U p ≤ u` is needed only at points satisfying `E p ≤ 0`.
The model must still supply the exploration identity and the local estimates. -/
structure DiagramWindow (χ E U : ℝ → ℝ) (τ : ℝ → G → ℝ) (τc : G → ℝ) (e : G)
    (pc s P n u : ℝ) : Prop where
  subcritical : s < pc
  diverges : Tendsto χ (𝓝[<] pc) atTop
  start : E s ≤ 0
  continuous : ∀ q ∈ Icc s P, q < pc → ContinuousOn E (Icc s q)
  improve : ∀ p ∈ Icc s P, p < pc → E p ≤ 0 → E p < 0
  leftLimit : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z))
  step : ∀ p ∈ Icc s P, p < pc → ∀ z, 0 ≤ τ p z ∧ p * τ p z ≤ τ p (z + e)
  shifted : ∀ p ∈ Icc s P, p < pc → E p ≤ 0 → U p ≤ u ∧
    ∀ S : Finset (G × G), ∑ xy ∈ S, shiftedTriangleTerm (τ p) e xy ≤ U p
  deletion : ∀ p ∈ Icc s P, p < pc → 0 < χ p ∧ ∃ d loss : ℝ, HasDerivAt χ d p ∧
    0 ≤ loss ∧ loss ≤ n * χ p ^ 2 * U p ∧ (1-p) * d = n * χ p ^ 2 - loss

variable {U : ℝ → ℝ}

theorem window_input_of_diagram (w : DiagramWindow χ E U τ τc e pc s P n u) :
    WindowInput χ E pc s P n u := by
  refine ⟨w.subcritical, w.diverges, w.start, w.continuous, w.improve, ?_⟩
  intro p hp hc hE
  obtain ⟨pos, d, loss, hd, hl⟩ := w.deletion p hp hc
  exact ⟨pos, d, U p, loss, hd, (w.shifted p hp hc hE).1, hl⟩

/-- The window result localizes the left filter inside the window. Propagation
then supplies the shifted estimates without any independent endpoint premise. -/
theorem critical_triangle_of_diagram (w : DiagramWindow χ E U τ τc e pc s P n u)
    (hs : 0 < s) (r : Result χ pc s P n u cap) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ u / s := by
  have restricted : ∀ᶠ p in 𝓝[<] pc, p ∈ Icc s P ∧ p < pc := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds w.subcritical).filter_mono nhdsWithin_le_nhds] with p hpc hsp
    exact ⟨⟨hsp.le, (lt_trans hpc r.2.1).le⟩, hpc⟩
  refine critical_triangle_of_shifted (e := e) ?_ w.leftLimit hs ?_ ?_
  · exact restricted.mono fun p hp z => (w.step p hp.1 hp.2 z).1
  · filter_upwards [restricted] with p hp z
    obtain ⟨pos, step⟩ := w.step p hp.1 hp.2 z
    exact (mul_le_mul_of_nonneg_right hp.1.1 pos).trans step
  · filter_upwards [restricted] with p hp S
    have good := propagate hp.1.1 (w.continuous p hp.1 hp.2) w.start
      (fun q hq => w.improve q ⟨hq.1, hq.2.trans hp.1.2⟩ (hq.2.trans_lt hp.2))
    obtain ⟨hu, hb⟩ := w.shifted p hp.1 hp.2 good.le
    exact (hb S).trans hu

variable [Countable G] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → G → Set G}
    {θ : ℝ → ℝ} {F : ℕ → ℝ}

/-- All observables in the paper, including the response of the actual random
set `K`. The probability estimates of AN/BA are supplied as implications. -/
theorem triangle_to_magnetic_mean_field (tri : Summable (triangleTerm τc))
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    MeanFieldConclusion χ θ F pc μ K ∧
    TwoSidedAt (𝓝[>] (0 : ℝ)) (rootClusterMagnetization μ K) Real.sqrt ∧
    MagneticDeltaTwo (rootClusterMagnetization μ K) := by
  have mf := mean_field_of_triangle tri pub law
  obtain ⟨hn, _, hm⟩ := cluster_tail_properties law
  have hid : ∀ h, 0 < h → rootClusterMagnetization μ K h = geometricTailMean F h :=
    fun _ hh => root_magnetization_tail_series law hmeas hh
  exact ⟨mf, sqrt_of_geometric_tail_identity hn hm mf.bounds.volume hid,
    magnetic_delta_two_of_geometric_tail_identity hn hm mf.bounds.volume hid⟩

/-- Bundle the conditional application including the explicit triangle cap. -/
def ApplicationResult (χ θ : ℝ → ℝ) (F : ℕ → ℝ) (μ : Measure Ω) (K : Ω → G → Set G)
    (τc : G → ℝ) (pc s P n u cap bound : ℝ) : Prop :=
  Result χ pc s P n u cap ∧
  (Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ bound) ∧
  MeanFieldConclusion χ θ F pc μ K ∧
  TwoSidedAt (𝓝[>] (0 : ℝ)) (rootClusterMagnetization μ K) Real.sqrt ∧
  MagneticDeltaTwo (rootClusterMagnetization μ K)

theorem nine_mean_field_from_window
    (w : DiagramWindow χ E U τ τc e pc (1/17) (3/50) 18 0.36520)
    (cavity : CavityInput (χ (1/17)) 18 (1/17) 1.067746086381 1.067746086382 1.239873031021)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    ApplicationResult χ θ F μ K τc pc (1/17) (3/50) 18 0.36520 0.0599852 6.2084 := by
  have r := nine (window_input_of_diagram w) cavity
  have tri := critical_triangle_of_diagram w (by norm_num) r
  exact ⟨r, ⟨tri.1, tri.2.trans (by norm_num)⟩, triangle_to_magnetic_mean_field tri.1 pub law hmeas⟩

theorem ten_mean_field_from_window
    (w : DiagramWindow χ E U τ τc e pc (1/19) 0.053978375397 20 0.285)
    (cavity : CavityInput (χ (1/19)) 20 (1/19) 1.05954374 1.05954375 1.20560749)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    ApplicationResult χ θ F μ K τc pc (1/19) 0.053978375397 20 0.285 0.053325 5.415 := by
  have r := ten (window_input_of_diagram w) cavity
  have tri := critical_triangle_of_diagram w (by norm_num) r
  exact ⟨r, ⟨tri.1, tri.2.trans (by norm_num)⟩, triangle_to_magnetic_mean_field tri.1 pub law hmeas⟩

end PercolationIR
