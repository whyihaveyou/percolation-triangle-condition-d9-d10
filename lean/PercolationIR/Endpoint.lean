import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The left-hand susceptibility exponent. No value of χ at the critical point is used. -/
open Set Filter Topology
noncomputable section
namespace PercolationIR

def GammaOne (χ : ℝ → ℝ) (pc : ℝ) : Prop :=
  Tendsto (fun p => Real.log (χ p) / Real.log (1 / (pc - p))) (𝓝[<] pc) (𝓝 1)

private theorem log_scale (pc : ℝ) :
    Tendsto (fun p => Real.log (1 / (pc - p))) (𝓝[<] pc) atTop := by
  have h : Tendsto (fun p => pc - p) (𝓝[<] pc) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := pc)).sub
        (show Tendsto (fun p : ℝ => p) (𝓝[<] pc) (𝓝 pc) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with p hp using (show (0 : ℝ) < pc - p from sub_pos.mpr hp)
  simpa only [Function.comp_def, one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- Multiplicative constants vanish in the logarithmic ratio. -/
theorem gamma_of_bounds {χ : ℝ → ℝ} {pc a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (bounds : ∀ᶠ p in 𝓝[<] pc,
      a * (1 / (pc - p)) ≤ χ p ∧ χ p ≤ b * (1 / (pc - p))) : GammaOne χ pc := by
  let L := fun p => Real.log (1 / (pc - p))
  have hL : Tendsto L (𝓝[<] pc) atTop := log_scale pc
  have hc (c : ℝ) : Tendsto (fun p => Real.log c / L p + 1) (𝓝[<] pc) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log c)).div_atTop hL).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have both : ∀ᶠ p in 𝓝[<] pc,
      Real.log a / L p + 1 ≤ Real.log (χ p) / L p ∧
      Real.log (χ p) / L p ≤ Real.log b / L p + 1 := by
    filter_upwards [bounds, hL.eventually (eventually_gt_atTop 0), self_mem_nhdsWithin]
      with p h hp hp'
    have hd : 0 < 1 / (pc - p) := one_div_pos.mpr (sub_pos.mpr hp')
    have hlo := Real.log_le_log (mul_pos ha hd) h.1
    have hhi := Real.log_le_log ((mul_pos ha hd).trans_le h.1) h.2
    rw [Real.log_mul ha.ne' hd.ne'] at hlo
    rw [Real.log_mul hb.ne' hd.ne'] at hhi
    change Real.log a + L p ≤ _ at hlo
    change _ ≤ Real.log b + L p at hhi
    constructor
    · simpa only [add_div, div_self hp.ne'] using div_le_div_of_nonneg_right hlo hp.le
    · simpa only [add_div, div_self hp.ne'] using div_le_div_of_nonneg_right hhi hp.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hc a) (hc b)
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

/-- A scalar control can be the maximum of all the normalized bootstrap errors. -/
theorem propagate {E : ℝ → ℝ} {s q : ℝ} (hsq : s ≤ q)
    (cont : ContinuousOn E (Icc s q)) (seed : E s ≤ 0)
    (improve : ∀ p ∈ Icc s q, E p ≤ 0 → E p < 0) : E q < 0 := by
  by_contra! bad
  obtain ⟨x, hx, h0⟩ := intermediate_value_Icc hsq cont (show (0 : ℝ) ∈ Icc (E s) (E q) from ⟨seed,bad⟩)
  exact (improve x hx h0.le).ne h0

/-- Local bounds on the rate of decrease of the reciprocal susceptibility. -/
def Rates (χ : ℝ → ℝ) (A B p : ℝ) : Prop :=
  0 < χ p ∧ HasDerivAt χ⁻¹ (deriv χ⁻¹ p) p ∧ A ≤ -deriv χ⁻¹ p ∧ -deriv χ⁻¹ p ≤ B

theorem segment {χ : ℝ → ℝ} {A B p q : ℝ} (hpq : p < q)
    (h : ∀ x ∈ Icc p q, Rates χ A B x) :
    A * (q - p) ≤ (χ p)⁻¹ - (χ q)⁻¹ ∧ (χ p)⁻¹ - (χ q)⁻¹ ≤ B * (q - p) := by
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope χ⁻¹ (deriv χ⁻¹) hpq
    (fun t ht => (h t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).2.1)
  obtain ⟨lo,hi⟩ := (h x (Ioo_subset_Icc_self hx)).2.2
  have e := (eq_div_iff (sub_pos.mpr hpq).ne').mp eq
  simp only [Pi.inv_apply] at e
  constructor
  · linarith only [e, mul_le_mul_of_nonneg_right lo (sub_pos.mpr hpq).le]
  · linarith only [e, mul_le_mul_of_nonneg_right hi (sub_pos.mpr hpq).le]

/-- Take the limit through subcritical endpoints, without differentiating at pc. -/
theorem reciprocal_bounds {χ : ℝ → ℝ} {A B p pc : ℝ} (hp : p < pc)
    (diverges : Tendsto χ (𝓝[<] pc) atTop) (h : ∀ x ∈ Ico p pc, Rates χ A B x) :
    A * (pc - p) ≤ (χ p)⁻¹ ∧ (χ p)⁻¹ ≤ B * (pc - p) := by
  have hi : Tendsto (fun q : ℝ => q) (𝓝[<] pc) (𝓝 pc) := nhdsWithin_le_nhds
  have diff : Tendsto (fun q => (χ p)⁻¹ - (χ q)⁻¹) (𝓝[<] pc) (𝓝 (χ p)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (χ p)⁻¹)).sub diverges.inv_tendsto_atTop
  have step : ∀ᶠ q in 𝓝[<] pc,
      A * (q - p) ≤ (χ p)⁻¹ - (χ q)⁻¹ ∧ (χ p)⁻¹ - (χ q)⁻¹ ≤ B * (q - p) := by
    filter_upwards [Ioo_mem_nhdsLT hp] with q hq
    exact segment hq.1 fun x hx => h x ⟨hx.1, hx.2.trans_lt hq.2⟩
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hi.sub tendsto_const_nhds))
      diff (step.mono fun _ hx => hx.1),
    le_of_tendsto_of_tendsto diff (tendsto_const_nhds.mul (hi.sub tendsto_const_nhds))
      (step.mono fun _ hx => hx.2)⟩

/-- Reusable implication including the upper bound on pc, not assumed a priori. -/
theorem endpoint {χ : ℝ → ℝ} {A B s P pc : ℝ} (hs : s < pc) (hsP : s < P)
    (ha : 0 < A) (hb : 0 < B) (seed : (χ s)⁻¹ < A * (P - s))
    (diverges : Tendsto χ (𝓝[<] pc) atTop)
    (h : ∀ x ∈ Icc s P, x < pc → Rates χ A B x) :
    pc ≤ s + (χ s)⁻¹ / A ∧ pc < P ∧
    (∀ p ∈ Ico s pc, 1 / (B * (pc - p)) ≤ χ p ∧ χ p ≤ 1 / (A * (pc - p))) ∧
    GammaOne χ pc := by
  have within : pc ≤ P := by
    by_contra! bad
    have lower := (segment hsP (fun x hx => h x hx (hx.2.trans_lt bad))).1
    have pos := inv_pos.mpr (h P ⟨hsP.le,le_rfl⟩ bad).1
    linarith only [lower, pos, seed]
  have allRates : ∀ p ∈ Ico s pc, Rates χ A B p := fun p hp =>
    h p ⟨hp.1, hp.2.le.trans within⟩ hp.2
  have bound := (reciprocal_bounds hs diverges allRates).1
  have estimate : pc ≤ s + (χ s)⁻¹ / A := by
    have aux : pc - s ≤ (χ s)⁻¹ / A := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    linarith only [aux]
  have below : pc < P := by
    exact lt_of_mul_lt_mul_left (by linarith only [bound,seed] : A * pc < A * P) ha.le
  have sandwich : ∀ p ∈ Ico s pc, 1 / (B * (pc - p)) ≤ χ p ∧ χ p ≤ 1 / (A * (pc - p)) := by
    intro p hp
    have hc := (allRates p hp).1
    obtain ⟨lo,hi⟩ := reciprocal_bounds hp.2 diverges
      (fun x hx => allRates x ⟨hp.1.trans hx.1,hx.2⟩)
    constructor
    · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hc) hi
    · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (mul_pos ha (sub_pos.mpr hp.2)) lo
  refine ⟨estimate,below,sandwich,gamma_of_bounds (one_div_pos.mpr hb) (one_div_pos.mpr ha) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hs] with p hp
  simpa only [one_div, mul_inv] using sandwich p ⟨hp.1.le,hp.2⟩

end PercolationIR
