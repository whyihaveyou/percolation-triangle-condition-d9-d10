import PercolationIR.StarBound

/-! The reciprocal-susceptibility estimate already supplies the first of
the three classical comparisons. Only the two Barsky–Aizenman implications
need to be supplied to obtain the other exponents from a window. -/
open Filter Topology Set
noncomputable section
namespace PercolationIR
variable {G : Type*} [AddCommGroup G] {τc : G → ℝ} {χ θ : ℝ → ℝ}
  {F : ℕ → ℝ} {pc s P n u cap : ℝ}

def VolumeAndDensity (τc : G → ℝ) (θ : ℝ → ℝ) (F : ℕ → ℝ) (pc : ℝ) : Prop :=
  Summable (triangleTerm τc) →
    TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => θ (pc + t)) (fun t => t) ∧
    TwoSidedAt atTop F (fun k => (Real.sqrt k)⁻¹)

theorem window_susceptibility (r : Result χ pc s P n u cap)
    (hs : s < pc) (hP : P < 1) (hn : 0 < n) (hu : u < 1) :
    TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => χ (pc - t)) (fun t => 1/t) := by
  have h1 := sub_pos.mpr (hs.trans (r.2.1.trans hP))
  have h2 := sub_pos.mpr hP
  have h3 := sub_pos.mpr hu
  refine ⟨1/(n/(1-P)), 1/(n*(1-u)/(1-s)), by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (sub_pos.mpr hs)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have ht0 : 0 < t := ht
  have v := r.2.2.1 (pc-t) ⟨by linarith only [ht'], by linarith only [ht0]⟩
  rw [sub_sub_cancel] at v
  simpa only [one_div, mul_inv] using v

theorem comparisons_of_window (r : Result χ pc s P n u cap)
    (hs : s < pc) (hP : P < 1) (hn : 0 < n) (hu : u < 1)
    (ba : VolumeAndDensity τc θ F pc) : TriangleEstimates τc χ θ F pc :=
  ⟨fun _ => window_susceptibility r hs hP hn hu, ba⟩

end PercolationIR
