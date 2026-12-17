import PercolationIR.MeanField
import PercolationIR.Triangle
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Real

/-! From the critical triangle condition to mean-field behaviour.
`TriangleEstimates` records the two external implications for a fixed model.
`CriticalClusterLaw` identifies the observables at criticality. The exponent
limits and simultaneous finiteness of all clusters are derived below. -/
open Filter MeasureTheory Topology
noncomputable section
namespace PercolationIR

/-- Two positive comparison constants, valid eventually along `l`. -/
def TwoSidedAt {ι : Type*} (l : Filter ι) (f g : ι → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ i in l, a * g i ≤ f i ∧ f i ≤ b * g i

/-- The three comparisons in the absolute parameter used by the exponent lemmas. -/
structure MeanFieldBounds (χ θ : ℝ → ℝ) (F : ℕ → ℝ) (pc : ℝ) : Prop where
  susceptibility : TwoSidedAt (𝓝[<] pc) χ (fun p => 1 / (pc - p))
  percolation : TwoSidedAt (𝓝[>] pc) θ (fun p => p - pc)
  volume : TwoSidedAt atTop F (fun k => (Real.sqrt k)⁻¹)

variable {G Ω : Type*} [MeasurableSpace Ω]

/-- The Aizenman–Newman and Barsky–Aizenman estimates as model-specific inputs,
with distance `t` from criticality tending to zero from above. -/
structure TriangleEstimates [AddCommGroup G] (τc : G → ℝ) (χ θ : ℝ → ℝ)
    (F : ℕ → ℝ) (pc : ℝ) : Prop where
  aizenman_newman : Summable (triangleTerm τc) →
    TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => χ (pc - t)) (fun t => 1 / t)
  barsky_aizenman : Summable (triangleTerm τc) →
    TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => θ (pc + t)) (fun t => t) ∧
    TwoSidedAt atTop F (fun k => (Real.sqrt k)⁻¹)

variable {χ θ : ℝ → ℝ} {F : ℕ → ℝ} {pc : ℝ}

/-- Apply the two inputs and change variables from `t` to `p` on each side of `pc`. -/
theorem mean_field_bounds_of_triangle [AddCommGroup G] {τc : G → ℝ}
    (htri : Summable (triangleTerm τc)) (pub : TriangleEstimates τc χ θ F pc) :
    MeanFieldBounds χ θ F pc := by
  obtain ⟨a, b, ha, hb, hχ⟩ := pub.aizenman_newman htri
  obtain ⟨⟨c, d, hc, hd, hθ⟩, hF⟩ := pub.barsky_aizenman htri
  refine ⟨⟨a, b, ha, hb, ?_⟩, ⟨c, d, hc, hd, ?_⟩, hF⟩
  · have hl : Tendsto (fun p => pc - p) (𝓝[<] pc) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := pc)).sub
          (show Tendsto (fun p : ℝ => p) (𝓝[<] pc) (𝓝 pc) from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with p hp using (sub_pos.mpr hp : 0 < pc - p)
    filter_upwards [hl.eventually hχ] with p hp
    simpa only [sub_sub_cancel] using hp
  · have hr : Tendsto (fun p => p - pc) (𝓝[>] pc) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (show Tendsto (fun p : ℝ => p) (𝓝[>] pc) (𝓝 pc) from
          nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := pc))
      · filter_upwards [self_mem_nhdsWithin] with p hp using (sub_pos.mpr hp : 0 < p - pc)
    filter_upwards [hr.eventually hθ] with p hp
    simpa only [add_comm pc (p - pc), sub_add_cancel] using hp

/-- `K ω x` is the cluster of `x` in configuration `ω` under the critical law.
Only the probability of the infinite-cluster event has to be translation invariant.
The extended cardinality counts an infinite cluster in every finite volume tail. -/
structure CriticalClusterLaw [Zero G] (μ : Measure Ω) (K : Ω → G → Set G)
    (θc : ℝ) (F : ℕ → ℝ) : Prop where
  root : μ.real {ω | (K ω 0).Infinite} = θc
  tail : ∀ k : ℕ, μ.real {ω | k ≤ (K ω 0).encard} = F k
  invariant : ∀ x, μ {ω | (K ω x).Infinite} = μ {ω | (K ω 0).Infinite}

/-- All comparisons, including the critical volume-tail logarithmic exponent
`-1/2 = -1/δ`, the critical order parameter, and a single full-measure event
for all vertices. The magnetic-field function `M(h)` is not represented here. -/
structure MeanFieldConclusion (χ θ : ℝ → ℝ) (F : ℕ → ℝ) (pc : ℝ)
    (μ : Measure Ω) (K : Ω → G → Set G) : Prop where
  bounds : MeanFieldBounds χ θ F pc
  gamma : GammaOne χ pc
  beta : Tendsto (fun p => Real.log (θ p) / Real.log (p - pc)) (𝓝[>] pc) (𝓝 1)
  /-- Logarithmic exponent of the critical volume tail: `-1/2 = -1/δ`
  for magnetic-field `δ = 2`; this field is not the magnetic exponent itself. -/
  delta : Tendsto (fun k : ℕ => Real.log (F k) / Real.log k) atTop (𝓝 (-(1/2 : ℝ)))
  theta_zero : θ pc = 0
  ae_finite : ∀ᵐ ω ∂μ, ∀ x, (K ω x).Finite

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → G → Set G}

/-- Infinite clusters belong to every volume tail. The upper bound alone suffices. -/
theorem critical_zero_of_volume [Zero G] {θc b : ℝ}
    (law : CriticalClusterLaw μ K θc F)
    (hupper : ∀ᶠ k in atTop, F k ≤ b * (Real.sqrt k)⁻¹) : θc = 0 := by
  rw [← law.root]
  refine critical_zero measureReal_nonneg (fun k => ?_) hupper
  rw [← law.tail k]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro ω hω
  change (K ω 0).Infinite at hω
  change ↑k ≤ (K ω 0).encard
  rw [hω.encard_eq]
  exact le_top

/-- Countability promotes the root estimate to simultaneous almost sure finiteness. -/
theorem ae_finite_clusters [Zero G] [Countable G] {θc : ℝ}
    (law : CriticalClusterLaw μ K θc F) (hz : θc = 0) :
    ∀ᵐ ω ∂μ, ∀ x, (K ω x).Finite := by
  refine ae_all_iff.mpr fun x => ae_iff.mpr ?_
  change μ {ω | (K ω x).Infinite} = 0
  rw [law.invariant x]
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (law.root.trans hz)

theorem mean_field_of_bounds [Zero G] [Countable G]
    (h : MeanFieldBounds χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F) :
    MeanFieldConclusion χ θ F pc μ K := by
  obtain ⟨_, _, ha, hb, hχ⟩ := h.susceptibility
  obtain ⟨_, _, hc, hd, hθ⟩ := h.percolation
  obtain ⟨_, _, he, hf, hF⟩ := h.volume
  have hz := critical_zero_of_volume law (hF.mono fun _ hk => hk.2)
  exact ⟨h, gamma_of_bounds ha hb hχ, beta_one hc hd hθ, delta_two he hf hF,
    hz, ae_finite_clusters law hz⟩

variable [AddCommGroup G] [Countable G] {τc : G → ℝ}

/-- The triangle condition requires only summability, with no smallness assumption. -/
theorem mean_field_of_triangle (htri : Summable (triangleTerm τc))
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F) :
    MeanFieldConclusion χ θ F pc μ K :=
  mean_field_of_bounds (mean_field_bounds_of_triangle htri pub) law

/-- Starting one step earlier retains the quantitative critical triangle estimate. -/
theorem mean_field_of_shifted {τ : ℝ → G → ℝ} {C s : ℝ} {e : G}
    (hn : ∀ᶠ p in 𝓝[<] pc, ∀ z, 0 ≤ τ p z)
    (hlim : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z)))
    (hs : 0 < s) (hstep : ∀ᶠ p in 𝓝[<] pc, ∀ z, s * τ p z ≤ τ p (z + e))
    (hbound : ∀ᶠ p in 𝓝[<] pc, ∀ S : Finset (G × G),
      ∑ xy ∈ S, shiftedTriangleTerm (τ p) e xy ≤ C)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F) :
    (Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ C / s) ∧
      MeanFieldConclusion χ θ F pc μ K := by
  have htri := critical_triangle_of_shifted hn hlim hs hstep hbound
  exact ⟨htri, mean_field_of_triangle htri.1 pub law⟩

end PercolationIR
