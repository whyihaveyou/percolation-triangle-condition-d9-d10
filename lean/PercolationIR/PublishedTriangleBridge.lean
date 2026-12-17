import PercolationIR.Certificates
import PercolationIR.Consequences
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Minimal bridge for the nine- and ten-dimensional candidate arguments.

The window/cavity inputs, the shifted triangle estimates, the published
triangle-condition consequences, and the cluster-law identifications are all
explicit hypotheses. This file packages the logical route; it does not assert
that those probabilistic hypotheses have been proved for nearest-neighbor
Bernoulli percolation. -/
open Filter MeasureTheory Topology
noncomputable section
namespace PercolationIR

variable {G : Type*} [AddCommGroup G]

/-- Model-level inputs that turn uniform shifted finite-sum bounds into the
critical triangle condition. These encode nonnegativity, the left-limit
identification, a one-step comparison, and the shifted finite-volume estimate.
Each field must be verified for the model under study. -/
structure ShiftedTriangleInput (τ : ℝ → G → ℝ) (τc : G → ℝ)
    (pc : ℝ) (e : G) (shift bound : ℝ) : Prop where
  nonnegative : ∀ᶠ p in 𝓝[<] pc, ∀ z, 0 ≤ τ p z
  leftLimit : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z))
  shift_pos : 0 < shift
  oneStep : ∀ᶠ p in 𝓝[<] pc, ∀ z, shift * τ p z ≤ τ p (z + e)
  finiteSums : ∀ᶠ p in 𝓝[<] pc, ∀ S : Finset (G × G),
    ∑ xy ∈ S, shiftedTriangleTerm (τ p) e xy ≤ bound

theorem critical_triangle_of_input {τ : ℝ → G → ℝ} {τc : G → ℝ}
    {pc : ℝ} {e : G} {shift bound : ℝ}
    (h : ShiftedTriangleInput τ τc pc e shift bound) :
    Summable (triangleTerm τc) ∧
      ∑' xy, triangleTerm τc xy ≤ bound / shift := by
  exact critical_triangle_of_shifted h.nonnegative h.leftLimit h.shift_pos
    h.oneStep h.finiteSums

/-- The root-cluster Laplace loss `1 - exp(-h |K(0)|)` for `h > 0`.
On an infinite cluster it is assigned its limiting value `1`; on a finite
cluster `encard.toNat` is the cluster cardinality. -/
noncomputable def rootClusterLaplaceLoss {Ω : Type*} {G : Type*} [Zero G]
    (K : Ω → G → Set G) (h : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if (K ω 0).Infinite then 1
    else 1 - Real.exp (-h * ((K ω 0).encard.toNat : ℝ))

/-- Magnetic response `M(h) = E[1 - exp(-h |K(0)|)]`, represented by the
expectation of the root-cluster Laplace loss. -/
noncomputable def rootClusterMagnetization {Ω : Type*} [MeasurableSpace Ω] {G : Type*} [Zero G]
    (μ : Measure Ω) (K : Ω → G → Set G) (h : ℝ) : ℝ :=
  ∫ ω, rootClusterLaplaceLoss K h ω ∂μ

/-- Usual magnetic-field exponent convention: `log M(h) / log h → 1/δ`.
This predicate records the standard magnetic value `δ = 2`. -/
def MagneticDeltaTwo (M : ℝ → ℝ) : Prop :=
  Tendsto (fun h => Real.log (M h) / Real.log h)
    (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ))

/-- Explicit model input: the root-cluster loss is integrable and its expected
value has a two-sided square-root comparison. The probabilistic step deriving
this comparison from a cluster-tail estimate is left to the model argument. -/
structure MagneticSquareRootInput {Ω : Type*} [MeasurableSpace Ω]
    {G : Type*} [Zero G] (μ : Measure Ω) (K : Ω → G → Set G) : Prop where
  integrable : ∀ h, 0 < h → Integrable (fun ω => rootClusterLaplaceLoss K h ω) μ
  comparison : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      a * Real.sqrt h ≤ rootClusterMagnetization μ K h ∧
      rootClusterMagnetization μ K h ≤ c * Real.sqrt h

/-- Pure analysis: a positive two-sided comparison `M(h) ≍ sqrt(h)` implies
`log M(h) / log h → 1/2`, hence the usual magnetic-field exponent `δ = 2`.
No percolation hypothesis is used here. -/
theorem magnetic_delta_two_of_sqrt_comparison
    {M : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hcmp : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      a * Real.sqrt h ≤ M h ∧ M h ≤ c * Real.sqrt h) :
    MagneticDeltaTwo M := by
  have hL : Tendsto (fun h : ℝ => -Real.log h) (𝓝[>] (0 : ℝ)) atTop :=
    Filter.tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have haux : Tendsto (fun h => Real.log (M h) / -Real.log h)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    apply log_compare hL ha hc
    filter_upwards [hcmp, self_mem_nhdsWithin] with h hh hhpos
    have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
    refine ⟨hsqrt, ?_, hh⟩
    rw [Real.log_sqrt hhpos.le]
    ring
  simpa [MagneticDeltaTwo, div_neg] using haux.neg

/-- Apply the pure analytic exponent lemma to the explicit magnetic input. -/
theorem magnetic_delta_two_of_input
    {Ω : Type*} [MeasurableSpace Ω] {G : Type*} [Zero G]
    {μ : Measure Ω} {K : Ω → G → Set G}
    (input : MagneticSquareRootInput μ K) :
    MagneticDeltaTwo (rootClusterMagnetization μ K) := by
  obtain ⟨a, c, ha, hc, hcmp⟩ := input.comparison
  exact magnetic_delta_two_of_sqrt_comparison ha hc hcmp

/-- End-to-end nine-dimensional wrapper.

`window` and `cavity` are the actual numeric-window and cavity inputs used by
`Certificates.nine`. `triangleInput`, `published`, and `law` are additional
model-probability inputs. In particular, this theorem does not prove the
critical triangle condition for the nearest-neighbor model. -/
theorem nine_end_to_end
    {χ E : ℝ → ℝ} {pc : ℝ}
    (window : WindowInput χ E pc (1/17) (3/50) 18 0.36520)
    (cavity : CavityInput (χ (1/17)) 18 (1/17)
      1.067746086381 1.067746086382 1.239873031021)
    {τ : ℝ → G → ℝ} {τc : G → ℝ} {e : G}
    {shift bound : ℝ}
    (triangleInput : ShiftedTriangleInput τ τc pc e shift bound)
    {θ : ℝ → ℝ} {F : ℕ → ℝ}
    (published : TriangleEstimates τc χ θ F pc)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Countable G]
    {K : Ω → G → Set G}
    (law : CriticalClusterLaw μ K (θ pc) F)
    (magnetic : MagneticSquareRootInput μ K) :
    Result χ pc (1/17) (3/50) 18 0.36520 0.0599852 ∧
      (Summable (triangleTerm τc) ∧
        ∑' xy, triangleTerm τc xy ≤ bound / shift) ∧
      MeanFieldConclusion χ θ F pc μ K ∧
      MagneticDeltaTwo (rootClusterMagnetization μ K) := by
  have hresult := nine window cavity
  have htriangle := critical_triangle_of_input triangleInput
  have hmean := mean_field_of_triangle htriangle.1 published law
  exact ⟨hresult, htriangle, hmean,
    magnetic_delta_two_of_input magnetic⟩

/-- End-to-end ten-dimensional wrapper with the corresponding window and
cavity constants. Its triangle and published-theorem assumptions are the same
explicit model inputs as in `nine_end_to_end`. -/
theorem ten_end_to_end
    {χ E : ℝ → ℝ} {pc : ℝ}
    (window : WindowInput χ E pc (1/19) 0.053978375397 20 0.285)
    (cavity : CavityInput (χ (1/19)) 20 (1/19)
      1.05954374 1.05954375 1.20560749)
    {τ : ℝ → G → ℝ} {τc : G → ℝ} {e : G}
    {shift bound : ℝ}
    (triangleInput : ShiftedTriangleInput τ τc pc e shift bound)
    {θ : ℝ → ℝ} {F : ℕ → ℝ}
    (published : TriangleEstimates τc χ θ F pc)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Countable G] {K : Ω → G → Set G}
    (law : CriticalClusterLaw μ K (θ pc) F)
    (magnetic : MagneticSquareRootInput μ K) :
    Result χ pc (1/19) 0.053978375397 20 0.285 0.053325 ∧
      (Summable (triangleTerm τc) ∧
        ∑' xy, triangleTerm τc xy ≤ bound / shift) ∧
      MeanFieldConclusion χ θ F pc μ K ∧
      MagneticDeltaTwo (rootClusterMagnetization μ K) := by
  have hresult := ten window cavity
  have htriangle := critical_triangle_of_input triangleInput
  have hmean := mean_field_of_triangle htriangle.1 published law
  exact ⟨hresult, htriangle, hmean,
    magnetic_delta_two_of_input magnetic⟩

end PercolationIR
