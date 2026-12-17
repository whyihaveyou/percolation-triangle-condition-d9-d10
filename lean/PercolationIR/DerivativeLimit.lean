import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Passing to a pointwise limit of uniformly bounded derivatives

On any oriented segment inside the open interval, the fundamental theorem of
calculus gives an identity for the increments of each approximant. Dominated
convergence passes that identity to the limit. Continuity of the limiting
derivative then gives a two-sided derivative at each interior point.

The approximating derivatives are measurable on each segment because they
agree there with `deriv`. No continuity of the approximating derivatives or
convergence at the endpoints of the open interval is required.
-/

open Filter MeasureTheory Set Topology

namespace PercolationIR.DerivativeLimit

variable {a b C : ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

/-- Limit of the increment identity on any segment in `(a,b)`, in either
orientation. This step does not require continuity of `g`. -/
theorem integral_eq_sub_of_dominated
    (hd : ∀ j x, x ∈ Ioo a b → HasDerivAt (F j) (G j x) x)
    (hf : ∀ x ∈ Ioo a b, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hg : ∀ x ∈ Ioo a b, Tendsto (fun j => G j x) atTop (𝓝 (g x)))
    (hbound : ∀ j x, x ∈ Ioo a b → |G j x| ≤ C)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    (∫ t in x..y, g t) = f y - f x := by
  have hseg : uIcc x y ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hx hy
  have hsub : uIoc x y ⊆ Ioo a b := uIoc_subset_uIcc.trans hseg
  have hm (j : ℕ) : AEStronglyMeasurable (G j) (volume.restrict (uIoc x y)) := by
    refine (measurable_deriv (F j)).aestronglyMeasurable.congr ?_
    exact ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => (hd j t (hsub ht)).deriv
  have hn (j : ℕ) (t : ℝ) (ht : t ∈ uIoc x y) : ‖G j t‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact hbound j t (hsub ht)
  have hc : IntervalIntegrable (fun _ : ℝ => C) volume x y := intervalIntegrable_const
  have hi (j : ℕ) : IntervalIntegrable (G j) volume x y := by
    apply intervalIntegrable_iff.mpr
    exact Integrable.mono' (intervalIntegrable_iff.mp hc) (hm j)
      (ae_restrict_of_forall_mem measurableSet_uIoc (hn j))
  have hlim : Tendsto (fun j => ∫ t in x..y, G j t) atTop (𝓝 (∫ t in x..y, g t)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall hm) (.of_forall fun j => .of_forall (hn j)) hc
      (.of_forall fun t ht => hg t (hsub ht))
  refine tendsto_nhds_unique_of_eventuallyEq hlim ((hf y hy).sub (hf x hx)) ?_
  exact .of_forall fun j => intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd j t (hseg ht)) (hi j)

/-- A continuous pointwise limit of uniformly bounded derivatives is the
ordinary derivative of the pointwise limit of the functions on `(a,b)`. -/
theorem hasDerivAt_of_dominated
    (hd : ∀ j x, x ∈ Ioo a b → HasDerivAt (F j) (G j x) x)
    (hf : ∀ x ∈ Ioo a b, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hg : ∀ x ∈ Ioo a b, Tendsto (fun j => G j x) atTop (𝓝 (g x)))
    (hbound : ∀ j x, x ∈ Ioo a b → |G j x| ≤ C)
    (hcont : ContinuousOn g (Ioo a b)) {p : ℝ} (hp : p ∈ Ioo a b) :
    HasDerivAt f (g p) p := by
  have hnb : Ioo a b ∈ 𝓝 p := isOpen_Ioo.mem_nhds hp
  have hprim : HasDerivAt (fun y => ∫ t in p..y, g t) (g p) p :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo p hp) (hcont.continuousAt hnb)
  refine (hprim.add_const (f p)).congr_of_eventuallyEq (eventually_of_mem hnb ?_)
  intro y hy
  change f y = (∫ t in p..y, g t) + f p
  rw [integral_eq_sub_of_dominated hd hf hg hbound hp hy, sub_add_cancel]

variable {H : ℕ → ℝ → ℝ} {h : ℝ → ℝ}

/-- Divide the pointwise derivative identities by `1 - x` on `(a,b)`.
The bound for the normalized derivatives is `C / (1 - b)`. -/
theorem hasDerivAt_of_one_sub_mul (hb : b < 1)
    (hd : ∀ j x, x ∈ Ioo a b → ∃ d, HasDerivAt (F j) d x ∧ (1 - x) * d = H j x)
    (hf : ∀ x ∈ Ioo a b, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hh : ∀ x ∈ Ioo a b, Tendsto (fun j => H j x) atTop (𝓝 (h x)))
    (hbound : ∀ j x, x ∈ Ioo a b → |H j x| ≤ C)
    (hcont : ContinuousOn h (Ioo a b)) {p : ℝ} (hp : p ∈ Ioo a b) :
    HasDerivAt f (h p / (1 - p)) p := by
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < 1 - x := sub_pos.mpr (hx.2.trans hb)
  have hden : ContinuousOn (fun x : ℝ => 1 - x) (Ioo a b) :=
    (continuous_const.sub continuous_id).continuousOn
  refine hasDerivAt_of_dominated (G := fun j x => H j x / (1 - x))
    (g := fun x => h x / (1 - x)) (C := C / (1 - b)) ?_ hf ?_ ?_ ?_ hp
  · intro j x hx
    obtain ⟨d, hderiv, heq⟩ := hd j x hx
    have hdval : H j x / (1 - x) = d :=
      (div_eq_iff (hpos x hx).ne').mpr (heq.symm.trans (mul_comm _ _))
    rw [hdval]
    exact hderiv
  · exact fun x hx => (hh x hx).div_const (1 - x)
  · intro j x hx
    rw [abs_div, abs_of_pos (hpos x hx)]
    calc
      |H j x| / (1 - x) ≤ |H j x| / (1 - b) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr hb) (sub_le_sub_left hx.2.le 1)
      _ ≤ C / (1 - b) := div_le_div_of_nonneg_right (hbound j x hx) (sub_pos.mpr hb).le
  · exact hcont.div hden (fun x hx => (hpos x hx).ne')

/-- The weighted derivative identity passes to the limit in the same form
as the identities for the approximants. -/
theorem exists_hasDerivAt_of_one_sub_mul (hb : b < 1)
    (hd : ∀ j x, x ∈ Ioo a b → ∃ d, HasDerivAt (F j) d x ∧ (1 - x) * d = H j x)
    (hf : ∀ x ∈ Ioo a b, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hh : ∀ x ∈ Ioo a b, Tendsto (fun j => H j x) atTop (𝓝 (h x)))
    (hbound : ∀ j x, x ∈ Ioo a b → |H j x| ≤ C)
    (hcont : ContinuousOn h (Ioo a b)) {p : ℝ} (hp : p ∈ Ioo a b) :
    ∃ d, HasDerivAt f d p ∧ (1 - p) * d = h p :=
  ⟨h p / (1 - p), hasDerivAt_of_one_sub_mul hb hd hf hh hbound hcont hp,
    mul_div_cancel₀ _ (sub_pos.mpr (hp.2.trans hb)).ne'⟩

/-- Version for finite identities stated with `deriv`. Explicit differentiability
ensures that each value of `deriv` is an actual derivative. -/
theorem exists_hasDerivAt_of_one_sub_mul_deriv (hb : b < 1)
    (hd : ∀ j x, x ∈ Ioo a b → DifferentiableAt ℝ (F j) x)
    (hmul : ∀ j x, x ∈ Ioo a b → (1 - x) * deriv (F j) x = H j x)
    (hf : ∀ x ∈ Ioo a b, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hh : ∀ x ∈ Ioo a b, Tendsto (fun j => H j x) atTop (𝓝 (h x)))
    (hbound : ∀ j x, x ∈ Ioo a b → |H j x| ≤ C)
    (hcont : ContinuousOn h (Ioo a b)) {p : ℝ} (hp : p ∈ Ioo a b) :
    ∃ d, HasDerivAt f d p ∧ (1 - p) * d = h p :=
  exists_hasDerivAt_of_one_sub_mul hb
    (fun j x hx => ⟨deriv (F j) x, (hd j x hx).hasDerivAt, hmul j x hx⟩)
    hf hh hbound hcont hp

end PercolationIR.DerivativeLimit
