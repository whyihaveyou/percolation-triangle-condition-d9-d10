import PercolationIR.FourierStart
import PercolationIR.SpatialWindow

/-! Appendix C, the Fourier estimate for a nonnegative spatial residual.
All sums are on the original lattice. The axial jump of length two uses one
uniform direction, with the same direction used for both unit steps. -/
noncomputable section
namespace PercolationIR.PositiveResidual
open BoxExhaustion KernelLimit LatticeApplication FourierContinuity
open FourierStart (average average_hasSum)
open KernelFourier (phase phase_sub)
open SpatialWindow (infrared)

variable {d : ℕ} {p a b C₀ C₁ : ℝ}

/-- Unit mass at the origin. -/
def delta (d : ℕ) (x : Site d) : ℝ := if x = 0 then 1 else 0

/-- Convolution with the uniform axial jump of length `m`. -/
def axial (m : ℕ) (t : Site d → ℝ) (x : Site d) : ℝ :=
  (∑ e ∈ directions d, t (x - m • e)) / (2 * (d : ℝ))

def D (d : ℕ) : Site d → ℝ := axial 1 (delta d)

def D₂ (d : ℕ) : Site d → ℝ := axial 2 (delta d)

/-- The axial cosine symbol, with frequencies in radians. -/
def axialSymbol (m : ℕ) (k : Fin d → ℝ) : ℝ := s (fun i => (m : ℝ) * k i)

def s₂ (k : Fin d → ℝ) : ℝ := axialSymbol 2 k

private theorem degree_pos (hd : 2 ≤ d) : 0 < 2 * (d : ℝ) := by
  have : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem delta_mass (d : ℕ) : HasSum (delta d) 1 := hasSum_ite_eq (0 : Site d) (1 : ℝ)

theorem delta_hasSum (k : Fin d → ℝ) :
    HasSum (fun x => delta d x * Real.cos (phase k x)) 1 := by
  refine (delta_mass d).congr_fun fun x => ?_
  by_cases hx : x = 0 <;> simp [delta, hx, phase]

theorem D_value (x : Site d) : D d x = if x ∈ directions d then 1 / (2 * (d : ℝ)) else 0 := by
  simp [D, axial, delta, sub_eq_zero, ite_div]

theorem D₂_value (x : Site d) :
    D₂ d x = if x ∈ (directions d).image (fun e => (2 : ℕ) • e) then 1 / (2 * (d : ℝ)) else 0 := by
  rw [D₂, axial]
  by_cases hx : x ∈ (directions d).image (fun e => (2 : ℕ) • e)
  · rw [ite_eq_left hx]
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.sum_eq_single_of_mem e he]
    · simp [delta]
    intro y _ hne
    have h : (2 : ℕ) • e ≠ (2 : ℕ) • y := by
      intro h
      apply hne
      funext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, two_nsmul] at hi
      omega
    rw [delta, ite_eq_right (sub_ne_zero.mpr h)]
  · rw [ite_eq_right hx, Finset.sum_eq_zero, zero_div]
    intro e he
    have h : x ≠ (2 : ℕ) • e := fun h => hx (Finset.mem_image.mpr ⟨e, he, h.symm⟩)
    rw [delta, ite_eq_right (sub_ne_zero.mpr h)]

/-- Compatibility with the first-step average, whose shifts are written with `+`. -/
theorem axial_one (p : ℝ) (x : Site d) : axial 1 (realKernel d p) x = average d p x := by
  have hn (e : Site d) (he : e ∈ directions d) : -e ∈ directions d := by
    have h : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
    simpa only [lattice_adj, zero_sub] using h.symm
  unfold axial average
  apply congrArg (fun r : ℝ => r / (2 * (d : ℝ)))
  refine Finset.sum_bij' (fun e _ => -e) (fun e _ => -e) hn hn
    (fun e _ => neg_neg e) (fun e _ => neg_neg e) ?_
  intro e _
  rw [one_smul, sub_eq_add_neg]

private theorem sum_axes (u : Site d → ℝ) :
    ∑ e ∈ directions d, u e = ∑ i : Fin d, (u (axis i) + u (-axis i)) := by
  have hp : Function.Injective (axis (d := d)) := by
    intro i j h
    by_contra hij
    simpa [axis, hij] using congrFun h i
  have hn : Function.Injective (fun i : Fin d => -axis i) :=
    fun _ _ h => hp (neg_injective h)
  have hd : Disjoint (Finset.univ.image (axis (d := d)))
      (Finset.univ.image (fun i : Fin d => -axis i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hy
    have he := congrFun h i
    by_cases hij : i = j <;> norm_num [axis, hij] at he
  rw [directions, Finset.sum_union hd, Finset.sum_image hp.injOn,
    Finset.sum_image hn.injOn, Finset.sum_add_distrib]

private theorem phase_shift (m : ℕ) (k : Fin d → ℝ) (x e : Site d) :
    phase k (x + m • e) = phase k x + phase (fun i => (m : ℝ) * k i) e := by
  simp only [phase, Pi.add_apply, Pi.smul_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

/-- Pairing opposite directions cancels the sine terms, even when `t` is not even. -/
theorem sum_cos_shift (hd : 2 ≤ d) (m : ℕ) (k : Fin d → ℝ) (x : Site d) :
    ∑ e ∈ directions d, Real.cos (phase k (x + m • e)) =
      (2 * (d : ℝ) * axialSymbol m k) * Real.cos (phase k x) := by
  let l : Fin d → ℝ := fun i => (m : ℝ) * k i
  have ha (i : Fin d) : phase l (axis i) = l i := by simp [phase, axis, mul_ite]
  have hn (i : Fin d) : phase l (-axis i) = -l i := by
    rw [← zero_sub, phase_sub, ha]
    simp [phase]
  have hs : (d : ℝ) * axialSymbol m k = ∑ i, Real.cos (l i) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0))
  rw [sum_axes, mul_assoc 2, hs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phase_shift, phase_shift]
  change Real.cos (phase k x + phase l (axis i)) + Real.cos (phase k x + phase l (-axis i)) = _
  rw [ha, hn, ← sub_eq_add_neg, Real.cos_add, Real.cos_sub]
  ring

/-- Each shifted series is absolutely summable before it is reindexed. -/
theorem axial_hasSum (hd : 2 ≤ d) {t : Site d → ℝ} (ht : Summable t)
    (m : ℕ) (k : Fin d → ℝ) {F : ℝ} (hf : HasSum (fun x => t x * Real.cos (phase k x)) F) :
    HasSum (fun x => axial m t x * Real.cos (phase k x)) (axialSymbol m k * F) := by
  let g (e x : Site d) := t x * Real.cos (phase k (x + m • e))
  let z (e : Site d) := ∑' x, g e x
  have hg (e : Site d) : HasSum (g e) (z e) := by
    apply Summable.hasSum
    refine ht.abs.of_norm_bounded fun x => ?_
    unfold g
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have he (e : Site d) : HasSum (fun x => t (x - m • e) * Real.cos (phase k x)) (z e) := by
    refine ((Equiv.subRight (m • e)).hasSum_iff.mpr (hg e)).congr_fun fun x => ?_
    change _ = g e (x - m • e)
    unfold g
    rw [sub_add_cancel]
  have hz : ∑ e ∈ directions d, z e = (2 * (d : ℝ) * axialSymbol m k) * F := by
    have h := hasSum_sum (f := g) (a := z) (s := directions d) (fun e _ => hg e)
    refine h.unique ((hf.mul_left (2 * (d : ℝ) * axialSymbol m k)).congr_fun fun x => ?_)
    simp only [g, ← Finset.mul_sum, sum_cos_shift hd]
    ring
  have h := hasSum_sum (s := directions d) (a := z)
    (f := fun e x => t (x - m • e) * Real.cos (phase k x)) (fun e _ => he e)
  have h' := h.mul_left (2 * (d : ℝ))⁻¹
  rw [hz, mul_assoc (2 * (d : ℝ)), inv_mul_cancel_left₀ (degree_pos hd).ne'] at h'
  refine h'.congr_fun fun x => ?_
  rw [axial, ← Finset.sum_mul, div_eq_inv_mul, mul_assoc]

theorem axial_mass (hd : 2 ≤ d) {t : Site d → ℝ} {X : ℝ} (ht : HasSum t X) (m : ℕ) :
    HasSum (axial m t) X := by
  have h : HasSum (fun x => t x * Real.cos (phase (0 : Fin d → ℝ) x)) X := by
    simpa [phase] using ht
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa [axialSymbol, s, phase, hn] using axial_hasSum hd ht.summable m 0 h

theorem D_mass (hd : 2 ≤ d) : HasSum (D d) 1 := axial_mass hd (delta_mass d) 1

theorem D₂_mass (hd : 2 ≤ d) : HasSum (D₂ d) 1 := axial_mass hd (delta_mass d) 2

theorem D_hasSum (hd : 2 ≤ d) (k : Fin d → ℝ) :
    HasSum (fun x => D d x * Real.cos (phase k x)) (s k) := by
  simpa [D, axialSymbol] using axial_hasSum hd (delta_mass d).summable 1 k (delta_hasSum k)

theorem D₂_hasSum (hd : 2 ≤ d) (k : Fin d → ℝ) :
    HasSum (fun x => D₂ d x * Real.cos (phase k x)) (s₂ k) := by
  simpa only [D₂, s₂, mul_one] using axial_hasSum hd (delta_mass d).summable 2 k (delta_hasSum k)

theorem abs_s₂_le_one (k : Fin d → ℝ) : |s₂ k| ≤ 1 := abs_s_le_one _

theorem s₂_eq (k : Fin d → ℝ) : s₂ k = (∑ i, Real.cos (2 * k i)) / (d : ℝ) := by
  simp [s₂, axialSymbol, s]

/-- The spatial residual in Appendix C. `average` is `D * t` by `axial_one`. -/
def R (d : ℕ) (p a b C₀ C₁ : ℝ) (x : Site d) : ℝ :=
  average d p x + b * axial 2 (realKernel d p) x + C₀ * delta d x + C₁ * D d x -
    (1 + a) * realKernel d p x

/-- Exact signed transform. In particular, the term from `C₁ D` is `C₁ s(k)`. -/
theorem residual_hasSum (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (a b C₀ C₁ : ℝ) (k : Fin d → ℝ) :
    HasSum (fun x => R d p a b C₀ C₁ x * Real.cos (phase k x))
      (C₀ + C₁ * s k - (1 - s k + a - b * s₂ k) * f d p k) := by
  have hf : HasSum (fun x => realKernel d p x * Real.cos (phase k x)) (f d p k) :=
    (summable_cos ht k).hasSum
  have h₂ : HasSum (fun x => axial 2 (realKernel d p) x * Real.cos (phase k x))
      (s₂ k * f d p k) := axial_hasSum hd ht 2 k hf
  have h := ((((average_hasSum hd ht k).add (h₂.mul_left b)).add
    ((delta_hasSum k).mul_left C₀)).add ((D_hasSum hd k).mul_left C₁)).sub (hf.mul_left (1+a))
  rw [show C₀ + C₁ * s k - (1 - s k + a - b * s₂ k) * f d p k =
    s k * f d p k + b * (s₂ k * f d p k) + C₀ * 1 + C₁ * s k - (1+a) * f d p k by ring]
  refine h.congr_fun fun x => ?_
  simp only [R, sub_mul, add_mul, mul_assoc]

/-- Zero frequency gives summability and the signed mass, without a positivity hypothesis. -/
theorem residual_mass (hd : 2 ≤ d) (ht : Summable (realKernel d p)) (a b C₀ C₁ : ℝ) :
    HasSum (R d p a b C₀ C₁) (C₀ + C₁ - (a-b) * susceptibility d p) := by
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : s (0 : Fin d → ℝ) = 1 := by simp [s, hn]
  have h₂ : s₂ (0 : Fin d → ℝ) = 1 := by simp [s₂_eq, hn]
  have hf : f d p 0 = susceptibility d p := by simp [f, susceptibility]
  have h := residual_hasSum hd ht a b C₀ C₁ 0
  rw [hs, h₂, hf, mul_one, mul_one, sub_self, zero_add] at h
  simpa [phase] using h

theorem residual_abs_mass (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (hr : ∀ x, 0 ≤ R d p a b C₀ C₁ x) :
    ∑' x, |R d p a b C₀ C₁ x| = C₀ + C₁ - (a-b) * susceptibility d p :=
  (tsum_congr (fun x => abs_of_nonneg (hr x))).trans (residual_mass hd ht a b C₀ C₁).tsum_eq

/-- Use `cos ≥ -1` on the residual. This keeps the sign of the nearest-neighbour
source, and gives the stronger estimate at frequencies where `s(k) < 1`. -/
theorem signed_bound (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (hr : ∀ x, 0 ≤ R d p a b C₀ C₁ x) (k : Fin d → ℝ) :
    (1 - s k + a - b * s₂ k) * f d p k ≤
      2 * C₀ + C₁ * (1 + s k) - (a-b) * susceptibility d p := by
  have h := hasSum_le (fun x => mul_le_mul_of_nonneg_left
    (Real.neg_one_le_cos (phase k x)) (hr x))
    ((residual_mass hd ht a b C₀ C₁).mul_right (-1)) (residual_hasSum hd ht a b C₀ C₁ k)
  linarith only [h]

theorem fourier_bound (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (hr : ∀ x, 0 ≤ R d p a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (k : Fin d → ℝ) :
    (1 - s k + a - b * s₂ k) * f d p k ≤
      2 * (C₀ + C₁) - (a-b) * susceptibility d p := by
  have hs : s k ≤ 1 := (le_abs_self _).trans (abs_s_le_one k)
  linarith only [signed_bound hd ht hr k, mul_le_mul_of_nonneg_left hs hC₁]

/-- `g ≤ 2` and `s₂ ≤ 1` give the factor `1 + (a-b)/2`. Nonnegativity
of the actual kernel's transform follows from the lattice positivity theorem. -/
theorem seed_ir_direct (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (hr : ∀ x, 0 ≤ R d p a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b) (hba : b ≤ a) :
    infrared d p ((2 * (C₀ + C₁) - (a-b) * susceptibility d p) / (1 + (a-b)/2)) := by
  intro k
  have hf : 0 ≤ f d p k := KernelFourier.tsum_cos_nonneg ht k
  have hgap := sub_nonneg.mpr hba
  have hden : 0 < 1 + (a-b)/2 := by positivity
  have hg : 1 - s k ≤ 2 := (le_abs_self _).trans (abs_one_sub_s_le k)
  have h₂ : s₂ k ≤ 1 := (le_abs_self _).trans (abs_s₂_le_one k)
  have hcoeff : (1 - s k) * (1 + (a-b)/2) ≤ 1 - s k + a - b * s₂ k := by
    linarith only [mul_le_mul_of_nonneg_right hg hgap, mul_le_mul_of_nonneg_left h₂ hb]
  rw [le_div_iff₀ hden, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hcoeff hf).trans (fourier_bound hd ht hr hC₁ k)

/-- The supremum form in the paper, over all frequencies including `k = 0`. -/
theorem seed_ir_sup (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (hr : ∀ x, 0 ≤ R d p a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b) (hba : b ≤ a) :
    (⨆ k : Fin d → ℝ, (1 - s k) * f d p k) ≤
      (2 * (C₀ + C₁) - (a-b) * susceptibility d p) / (1 + (a-b)/2) :=
  ciSup_le (seed_ir_direct hd ht hr hC₁ hb hba)

/-- Summability at the initial probability is already established in `StartStrict`. -/
theorem start (hd : 2 ≤ d) (hr : ∀ x, 0 ≤ R d (StartStrict.pI d hd) a b C₀ C₁ x)
    (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b) (hba : b ≤ a) :
    infrared d (StartStrict.pI d hd)
      ((2 * (C₀ + C₁) - (a-b) * susceptibility d (StartStrict.pI d hd)) / (1 + (a-b)/2)) :=
  seed_ir_direct hd (StartStrict.summable hd) hr hC₁ hb hba

/-! ### From the spatial comparisons to the nonnegative residual -/

theorem axial_nonneg (m : ℕ) (x : Site d) : 0 ≤ axial m (realKernel d p) x := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => realKernel_nonneg _ _ _) (by positivity)

private theorem direction_ne_zero {e : Site d} (he : e ∈ directions d) : e ≠ 0 := by
  have h : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  exact h.ne.symm

theorem average_origin (hd : 2 ≤ d) (q : unitInterval) (i : Fin d) :
    average d q 0 = realKernel d q (axis i) := by
  have he (e : Site d) (h : e ∈ directions d) :
      realKernel d q (0 + e) = realKernel d q (axis i) := by
    rw [zero_add, realKernel_eq, lattice_neighbour q i e h]
  rw [average, Finset.sum_congr rfl he, Finset.sum_const, card_directions, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (degree_pos hd).ne']

/-- Exact origin value. The axial term can be kept even if only the one-step
lower bound is needed to pay for the source at zero. -/
theorem residual_origin (hd : 2 ≤ d) (q : unitInterval) (i : Fin d) (a b C₀ C₁ : ℝ) :
    R d q a b C₀ C₁ 0 = realKernel d q (axis i) + b * axial 2 (realKernel d q) 0 + C₀ - (1+a) := by
  have hn : (0 : Site d) ∉ directions d := fun h => direction_ne_zero h rfl
  have h0 : realKernel d q 0 = 1 := by rw [realKernel_eq, kernel, fullTau_self]
  rw [R, average_origin hd q i, D_value, ite_eq_right hn, h0]
  simp [delta]

/-- Value supplied by the direct bond and disjoint square detours in Appendix C.
Its probabilistic lower bound is an explicit hypothesis below. -/
def vMinus (d : ℕ) (p : ℝ) : ℝ := p + (1-p) * (1 - (1-p^3)^(2*d-2))

def sourceOne (d : ℕ) (a a₀ v : ℝ) : ℝ := 2 * (d : ℝ) * (a-a₀) * v

/-- Three spatial cases. The neighbour comparison uses `a₀`. Away from the
origin and its neighbours the stronger comparison includes the axial cost. -/
theorem nonneg_of_comparisons (hd : 2 ≤ d) (q : unitInterval) (i : Fin d)
    {a₀ vLower vUpper : ℝ} (hb : 0 ≤ b) (ha : a₀ ≤ a)
    (hlo : vLower ≤ realKernel d q (axis i)) (hhi : realKernel d q (axis i) ≤ vUpper)
    (hnear : ∀ x ∈ directions d, (1+a₀) * realKernel d q x ≤ average d q x)
    (hfar : ∀ x : Site d, x ≠ 0 → x ∉ directions d →
      (1+a) * realKernel d q x ≤ average d q x + b * axial 2 (realKernel d q) x) :
    0 ≤ sourceOne d a a₀ vUpper ∧
      ∀ x, 0 ≤ R d q a b (1 + a - vLower) (sourceOne d a a₀ vUpper) x := by
  have hdiff := sub_nonneg.mpr ha
  have hv := (realKernel_nonneg _ _ _).trans hhi
  refine ⟨mul_nonneg (mul_nonneg (degree_pos hd).le hdiff) hv, ?_⟩
  intro x
  have hcost := mul_nonneg hb (axial_nonneg (p := (q : ℝ)) 2 x)
  by_cases h0 : x = 0
  · subst x
    rw [residual_origin hd q i]
    linarith only [hlo, hcost]
  rw [R, delta, ite_eq_right h0, D_value, mul_zero, add_zero]
  by_cases hx : x ∈ directions d
  · have hu : realKernel d q x ≤ vUpper := by
      rw [realKernel_eq, lattice_neighbour q i x hx, ← realKernel_eq]
      exact hhi
    have hs : sourceOne d a a₀ vUpper * (1 / (2 * (d : ℝ))) = (a-a₀) * vUpper := by
      rw [sourceOne, mul_assoc (2 * (d : ℝ)), ← mul_div_assoc, mul_one,
        mul_div_cancel_left₀ _ (degree_pos hd).ne']
    rw [ite_eq_left hx, hs]
    linarith only [hnear x hx, mul_le_mul_of_nonneg_left hu hdiff, hcost]
  · rw [ite_eq_right hx, mul_zero, add_zero]
    exact sub_nonneg.mpr (hfar x h0 hx)

/-- Apply the local comparisons at the exact starting parameter. -/
theorem start_of_comparisons (hd : 2 ≤ d) (i : Fin d) {a₀ v : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a₀ ≤ a)
    (hlo : vMinus d (StartStrict.pI d hd) ≤ realKernel d (StartStrict.pI d hd) (axis i))
    (hhi : realKernel d (StartStrict.pI d hd) (axis i) ≤ v)
    (hnear : ∀ x ∈ directions d, (1+a₀) * realKernel d (StartStrict.pI d hd) x ≤
      average d (StartStrict.pI d hd) x)
    (hfar : ∀ x : Site d, x ≠ 0 → x ∉ directions d →
      (1+a) * realKernel d (StartStrict.pI d hd) x ≤ average d (StartStrict.pI d hd) x +
        b * axial 2 (realKernel d (StartStrict.pI d hd)) x) :
    infrared d (StartStrict.pI d hd)
      ((2 * (1 + a - vMinus d (StartStrict.pI d hd) + sourceOne d a a₀ v) -
        (a-b) * susceptibility d (StartStrict.pI d hd)) / (1 + (a-b)/2)) := by
  obtain ⟨hC₁, hr⟩ := nonneg_of_comparisons hd (StartStrict.pI d hd) i hb ha hlo hhi hnear hfar
  exact start hd hr hC₁ hb hba

/-! ### Rounded inputs of the two tables in Appendix C -/

/-- Sufficient outward scalar bounds for a prescribed cap. Only the indicated
lower bounds on the gap and susceptibility enter the product estimate. -/
theorem infrared_of_bounds (hd : 2 ≤ d) (ht : Summable (realKernel d p))
    (hr : ∀ x, 0 ≤ R d p a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    {gap U X L : ℝ} (hgap : gap ≤ a-b) (hC : C₀+C₁ ≤ U) (hX : X ≤ susceptibility d p)
    (hg : 0 ≤ gap) (hx : 0 ≤ X) (hl : 0 ≤ L) (hcalc : 2*U-gap*X ≤ L*(1+gap/2)) :
    infrared d p L := by
  have hdiff := hg.trans hgap
  have hden : 0 < 1 + (a-b)/2 := by positivity
  have hprod := mul_le_mul hgap hX hx hdiff
  intro k
  refine (seed_ir_direct hd ht hr hC₁ hb (sub_nonneg.mp hdiff) k).trans ?_
  rw [div_le_iff₀ hden]
  linarith only [hcalc, hC, hprod, mul_le_mul_of_nonneg_left hgap hl]

private theorem sum_start (hd : 2 ≤ d) (hp : p = 1 / (2 * (d : ℝ) - 1)) :
    Summable (realKernel d p) := by
  rw [hp]
  exact StartStrict.summable hd

theorem seven (hr : ∀ x, 0 ≤ R 7 (1/13) a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (hgap : 0.010928698714 ≤ a-b) (hC : C₀+C₁ ≤ 0.930759034364)
    (hX : 40.44059 ≤ susceptibility 7 (1/13)) : infrared 7 (1/13) 1.411841 := by
  exact infrared_of_bounds (by decide) (sum_start (by decide) (by norm_num)) hr hC₁ hb
    hgap hC hX (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem eight (hr : ∀ x, 0 ≤ R 8 (1/15) a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (hgap : 0.008586388006 ≤ a-b) (hC : C₀+C₁ ≤ 0.939495521273)
    (hX : 61.32394 ≤ susceptibility 8 (1/15)) : infrared 8 (1/15) 1.346659 := by
  exact infrared_of_bounds (by decide) (sum_start (by decide) (by norm_num)) hr hC₁ hb
    hgap hC hX (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem nine (hr : ∀ x, 0 ≤ R 9 (1/17) a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (hgap : 0.006912472178 ≤ a-b) (hC : C₀+C₁ ≤ 0.946212424382)
    (hX : 85.38955 ≤ susceptibility 9 (1/17)) : infrared 9 (1/17) 1.297687 := by
  exact infrared_of_bounds (by decide) (sum_start (by decide) (by norm_num)) hr hC₁ hb
    hgap hC hX (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem ten (hr : ∀ x, 0 ≤ R 10 (1/19) a b C₀ C₁ x) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b)
    (hgap : 0.005678726334 ≤ a-b) (hC : C₀+C₁ ≤ 0.951552893911)
    (hX : 112.55560 ≤ susceptibility 10 (1/19)) : infrared 10 (1/19) 1.260355 := by
  exact infrared_of_bounds (by decide) (sum_start (by decide) (by norm_num)) hr hC₁ hb
    hgap hC hX (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A strict cap gives strict negativity for the existing window variable. -/
theorem error_neg_of_infrared {L : ℝ} (hir : infrared d p L) (hl : L < 1.30) :
    error d p < 0 := by
  refine lt_of_le_of_lt (b := L - 1.30) ?_ (sub_neg.mpr hl)
  exact ciSup_le fun k => sub_le_sub (hir k) le_rfl

end PercolationIR.PositiveResidual
