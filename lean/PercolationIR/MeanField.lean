import PercolationIR.Endpoint

/-! Consequences of the three two-sided estimates of Aizenman–Newman and
Barsky–Aizenman. The probabilistic estimates themselves are inputs. -/
open Filter Set Topology
noncomputable section
namespace PercolationIR

/-- Logarithmic exponents are unchanged by bounded positive factors. -/
theorem log_compare {ι : Type*} {l : Filter ι} {f b L : ι → ℝ} {a c r : ℝ}
    (hL : Tendsto L l atTop) (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ i in l, 0 < b i ∧ Real.log (b i) = r * L i ∧
      a*b i ≤ f i ∧ f i ≤ c*b i) :
    Tendsto (fun i => Real.log (f i) / L i) l (𝓝 r) := by
  have lim (u : ℝ) : Tendsto (fun i => Real.log u / L i + r) l (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x:= Real.log u)).div_atTop hL).add
      (tendsto_const_nhds (x:=r))
  have hpair : ∀ᶠ i in l, Real.log a / L i + r ≤ Real.log (f i) / L i ∧
      Real.log (f i) / L i ≤ Real.log c / L i + r := by
    filter_upwards [h, hL.eventually (eventually_gt_atTop 0)] with i hi hi'
    obtain ⟨hb,he,hlo,hhi⟩ := hi
    have lo := Real.log_le_log (mul_pos ha hb) hlo
    have up := Real.log_le_log ((mul_pos ha hb).trans_le hlo) hhi
    rw [Real.log_mul ha.ne' hb.ne', he] at lo
    rw [Real.log_mul hc.ne' hb.ne', he] at up
    constructor
    · simpa only [add_div,mul_div_cancel_right₀ _ hi'.ne'] using div_le_div_of_nonneg_right lo hi'.le
    · simpa only [add_div,mul_div_cancel_right₀ _ hi'.ne'] using div_le_div_of_nonneg_right up hi'.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim a) (lim c)
    (hpair.mono fun _ hi => hi.1) (hpair.mono fun _ hi => hi.2)

/-- The argument of θ is the absolute parameter, approached from above. -/
theorem beta_one {θ : ℝ → ℝ} {pc a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ p in 𝓝[>] pc, a*(p-pc) ≤ θ p ∧ θ p ≤ c*(p-pc)) :
    Tendsto (fun p => Real.log (θ p) / Real.log (p-pc)) (𝓝[>] pc) (𝓝 1) := by
  have hd : Tendsto (fun p => p-pc) (𝓝[>] pc) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hi : Tendsto (fun p : ℝ => p) (𝓝[>] pc) (𝓝 pc) := nhdsWithin_le_nhds
      simpa using hi.sub (tendsto_const_nhds (x := pc))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (show 0 < p-pc from sub_pos.mpr hp)
  have hl : Tendsto (fun p => -Real.log (p-pc)) (𝓝[>] pc) atTop :=
    by simpa only [Function.comp_def,Real.log_inv] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hd)
  have aux : Tendsto (fun p => Real.log (θ p) / -Real.log (p-pc)) (𝓝[>] pc) (𝓝 (-1)) := by
    apply log_compare (b:=fun p => p-pc) hl ha hc
    filter_upwards [h,self_mem_nhdsWithin] with p hp hp'
    exact ⟨sub_pos.mpr hp',by ring,hp⟩
  simpa [div_neg] using aux.neg

/-- Critical volume-tail logarithmic exponent. A limit of `-1/2` is `-1/δ`
when the magnetic-field exponent is `δ = 2`; this theorem does not define or
estimate the magnetic-field function `M(h)`. -/
theorem delta_two {F : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop, a * (Real.sqrt k)⁻¹ ≤ F k ∧ F k ≤ c * (Real.sqrt k)⁻¹) :
    Tendsto (fun k => Real.log (F k) / Real.log k) atTop (𝓝 (-(1/2:ℝ))) := by
  have hL : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply log_compare (b:=fun k : ℕ => (Real.sqrt k)⁻¹) hL ha hc
  filter_upwards [h,eventually_gt_atTop 0] with k hk hk'
  refine ⟨by positivity,?_,hk⟩
  rw [Real.log_inv,Real.log_sqrt (by positivity)]
  ring

/-- If the probability of an infinite root cluster lies below each tail
probability, the critical upper bound forces that probability to vanish. -/
theorem critical_zero {F : ℕ → ℝ} {z c : ℝ} (hz : 0 ≤ z) (hle : ∀ k, z ≤ F k)
    (h : ∀ᶠ k in atTop, F k ≤ c * (Real.sqrt k)⁻¹) : z = 0 := by
  have hi : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun k : ℕ => c * (Real.sqrt k)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=c)).mul hi.inv_tendsto_atTop
  exact le_antisymm (ge_of_tendsto hc (h.mono fun k hk => (hle k).trans hk)) hz
end PercolationIR
