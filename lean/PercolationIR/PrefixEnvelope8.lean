import PercolationIR.PhysicalWindow
import PercolationIR.WalkCore
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The non-backtracking prefix and the first-neighbour integral in (4.2)

The frequency cube and all spatial kernels use the existing lattice definitions.
The symbol of the spatial majorant may have either sign. We keep the signed
short-path term and bound only the terms containing a long prefix.
-/
noncomputable section
open MeasureTheory Filter
open scoped Classical Real
namespace PercolationIR.PrefixEnvelope8
open BoxExhaustion KernelLimit LatticeApplication FourierDiagram PrefixPower
open FourierContinuity (s f)
open KernelFourier (phase)
open OrbitPhase7 (Orbit signedSite signed_adj realKernel_signed axis_phase)
open PhysicalWindow (conv_signed)
open WalkAvoid (B W T)
open SpatialWindow (infrared)

variable {d : ℕ} {p : unitInterval} {P : ℝ}

section Convolution
variable {a b : Site d → ℝ}

/-- The full grid of convolution summands is absolutely summable, even for signed kernels. -/
theorem summable_grid (ha : Summable a) (hb : Summable b) :
    Summable (fun xz : Site d × Site d => a xz.1 * b (xz.2 - xz.1)) := by
  have hi : Function.Injective (fun xz : Site d × Site d => (xz.1, xz.2 - xz.1)) := by
    rintro ⟨x,z⟩ ⟨y,w⟩ h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    exact Prod.ext rfl (sub_left_inj.mp he)
  exact ((ha.norm.mul_norm hb.norm).comp_injective hi).of_norm_bounded fun _ => le_rfl

theorem summable_conv (ha : Summable a) (hb : Summable b) : Summable (conv a b) :=
  ((summable_grid ha hb).comp_injective (Equiv.prodComm _ _).injective).prod

theorem summable_wave (ha : Summable a) (k : Fin d → ℝ) :
    Summable (fun x => a x * Real.cos (phase k x)) := by
  refine ha.norm.of_norm_bounded fun x => ?_
  rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Real cosine transform of a convolution. Only the second kernel needs to be even. -/
theorem symbol_conv (ha : Summable a) (hb : Summable b) (hev : ∀ y, b (-y) = b y)
    (k : Fin d → ℝ) : symbol (conv a b) k = symbol a k * symbol b k := by
  let H (x z : Site d) := a x * b (z-x) * Real.cos (phase k z)
  have hh : Summable (Function.uncurry H) := by
    refine (summable_grid ha hb).norm.of_norm_bounded fun xz => ?_
    change ‖_ * Real.cos _‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  calc
    symbol (conv a b) k = ∑' z, ∑' x, H x z := by
      simp only [symbol, conv, H, tsum_mul_right]
    _ = ∑' x, ∑' z, H x z := hh.tsum_comm
    _ = symbol a k * symbol b k := by
      rw [symbol, ← tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [← (Equiv.subLeft x).tsum_eq (H x)]
      have hs := (hasSum_shift hb hev k x).mul_left (a x)
      rw [show a x * Real.cos (phase k x) * symbol b k =
          a x * (symbol b k * Real.cos (phase k x)) by ring]
      refine HasSum.tsum_eq (hs.congr_fun fun y => ?_)
      simp only [H, Equiv.subLeft_apply, sub_right_comm x y x, sub_self,
        zero_sub, hev, mul_assoc]

theorem symbol_add (ha : Summable a) (hb : Summable b) (k : Fin d → ℝ) :
    symbol (a + b) k = symbol a k + symbol b k := by
  simp only [symbol, Pi.add_apply, add_mul]
  exact (summable_wave ha k).tsum_add (summable_wave hb k)

theorem symbol_sub_mul (ha : Summable a) (hb : Summable b) (c : ℝ) (k : Fin d → ℝ) :
    symbol (fun x => a x - c * b x) k = symbol a k - c * symbol b k := by
  refine HasSum.tsum_eq (((summable_wave ha k).hasSum.sub
    ((summable_wave hb k).hasSum.mul_left c)).congr_fun fun x => ?_)
  ring

end Convolution

/-! ## Fourier polynomials from the actual walk counts -/

/-- Polynomial evaluation at `t`, including the exceptional length-two subtraction. -/
def walkPoly (d : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * (d:ℝ) * t
  | j+2 => 2 * (d:ℝ) * t * walkPoly d t (j+1) -
      (if j = 0 then 2 * (d:ℝ) else 2 * (d:ℝ) - 1) * walkPoly d t j

def shortPoly (d : ℕ) (P : ℝ) (h : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (h-1), P^(j+1) * walkPoly d t (j+1)

def tailPoly (d : ℕ) (P : ℝ) (h : ℕ) (t : ℝ) : ℝ := P^h * walkPoly d t h

theorem B_sum (d j : ℕ) : Summable (B d j) :=
  summable_of_hasFiniteSupport (WalkAvoid.B_finite d j)

theorem step_sum (g : Site d → ℝ) : (∑' x, B d 1 x * g x) = ∑ e ∈ directions d, g e := by
  rw [tsum_eq_sum (s := directions d) (fun x hx => by simp [WalkAvoid.B_one, hx])]
  exact Finset.sum_congr rfl fun e he => by simp [WalkAvoid.B_one, he]

theorem B_step (d j : ℕ) : B d (j+2) = fun x => conv (B d 1) (B d (j+1)) x -
    (if j = 0 then 2 * (d:ℝ) else 2 * (d:ℝ) - 1) * B d j x := by
  funext x
  rw [WalkAvoid.B_recurrence, conv, step_sum (fun y => B d (j+1) (x-y))]

theorem B_one_signed (o : Orbit d) (x : Site d) : B d 1 (signedSite o x) = B d 1 x := by
  have he := signed_adj o 0 x
  rw [map_zero, lattice_adj, lattice_adj, sub_zero, sub_zero] at he
  simp only [WalkAvoid.B_one, he]

theorem B_signed (o : Orbit d) (j : ℕ) (x : Site d) : B d j (signedSite o x) = B d j x := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero => simp [WalkAvoid.B_zero]
  | one => exact B_one_signed o x
  | more j ih ih' =>
    rw [B_step]
    dsimp only
    rw [conv_signed o (B_one_signed o) ih', ih]

theorem even_of_signed {a : Site d → ℝ} (h : ∀ o : Orbit d, ∀ x, a (signedSite o x) = a x)
    (x : Site d) : a (-x) = a x := by
  let o : Orbit d := (Equiv.refl _, fun _ => true)
  have ho : signedSite o x = -x := by funext i; simp [o, OrbitPhase7.signedSite]
  rw [← ho, h]

theorem symbol_B_one (k : Fin d → ℝ) : symbol (B d 1) k = 2 * (d:ℝ) * s k := by
  rw [symbol, step_sum (fun x => Real.cos (phase k x)), OrbitPhase7.direction_sum]
  simp only [axis_phase, OrbitPhase7.neg_axis_phase, Real.cos_neg, Finset.sum_add_distrib]
  by_cases hd : d = 0
  · subst d; simp
  · have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    unfold s
    field_simp
    ring

theorem symbol_B (j : ℕ) (k : Fin d → ℝ) : symbol (B d j) k = walkPoly d (s k) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [symbol, WalkAvoid.B_zero, phase, walkPoly]
  | one => exact symbol_B_one k
  | more j ih ih' =>
    have he : ∀ x, B d (j+1) (-x) = B d (j+1) x :=
      even_of_signed (fun o => B_signed o (j+1))
    rw [B_step, symbol_sub_mul (summable_conv (B_sum d 1) (B_sum d (j+1))) (B_sum d j),
      symbol_conv (B_sum d 1) (B_sum d (j+1)) he, symbol_B_one, ih', ih, walkPoly]

theorem symbol_T (P : ℝ) (h : ℕ) (k : Fin d → ℝ) :
    symbol (T d P h) k = tailPoly d P h (s k) := by
  simp only [tailPoly, ← symbol_B h k, symbol, T, mul_assoc, tsum_mul_left]

theorem symbol_W (P : ℝ) (h : ℕ) (k : Fin d → ℝ) :
    symbol (W d P h) k = shortPoly d P h (s k) := by
  let A (j : ℕ) (x : Site d) := T d P (j+1) x * Real.cos (phase k x)
  have ha (j : ℕ) : Summable (A j) :=
    summable_wave (summable_of_hasFiniteSupport (WalkAvoid.T_finite d P (j+1))) k
  have ht : symbol (W d P h) k = ∑' x, ∑ j ∈ Finset.range (h-1), A j x := by
    simp only [symbol, W, A, T, Finset.sum_mul]
  rw [ht, Summable.tsum_finsetSum (f := A) (fun j _ => ha j)]
  exact Finset.sum_congr rfl fun j _ => symbol_T P (j+1) k

theorem envelope_signed (p : unitInterval) (P : ℝ) (h : ℕ) (o : Orbit d) (x : Site d) :
    envelope d p P h (signedSite o x) = envelope d p P h x := by
  have ht : ∀ y, T d P h (signedSite o y) = T d P h y := fun y => by rw [T, T, B_signed]
  simp only [envelope, Pi.add_apply, W, B_signed, conv_signed o ht (realKernel_signed o p)]

theorem symbol_envelope (hc : (p:ℝ) < (critical d:ℝ)) (P : ℝ) (h : ℕ) (k : Fin d → ℝ) :
    symbol (envelope d p P h) k =
      shortPoly d P h (s k) + tailPoly d P h (s k) * f d p k := by
  have hs := (good_kernel hc).summable
  have hw : Summable (W d P h) := summable_of_hasFiniteSupport (WalkAvoid.W_finite d P h)
  have ht : Summable (T d P h) := summable_of_hasFiniteSupport (WalkAvoid.T_finite d P h)
  rw [envelope, symbol_add hw (summable_conv ht hs), symbol_conv ht hs (realKernel_even d p),
    symbol_T, symbol_W, symbol_realKernel]

/-! ## Directional coefficient is the `s`-weighted Fourier integral -/

variable {t : Site d → ℝ}

theorem coeff_signed (ht : Summable t)
    (hs : ∀ o : Orbit d, ∀ x, t (signedSite o x) = t x) (r : ℕ) (o : Orbit d) (z : Site d) :
    coeff t r (signedSite o z) = coeff t r z := by
  induction r generalizing z with
  | zero => simp [coeff_zero]
  | succ r ih =>
    have step (x : Site d) : coeff t (r+1) x = conv t (coeff t r) x :=
      (hasSum_coeff_succ ht (even_of_signed hs) r x).tsum_eq.symm
    rw [step, step, conv_signed o (hs o) ih]

/-- Every axis has the same coefficient *before* averaging. The integrands
for different axes need not be pointwise equal. -/
theorem coeff_axis (ht : Summable t) (hs : ∀ o : Orbit d, ∀ x, t (signedSite o x) = t x)
    (i : Fin d) (r : ℕ) :
    coeff t r (axis i) = ∫ u in zone d, s (freq u) * symbol t (freq u)^r := by
  let H (j : Fin d) (u : Fin d → ℝ) := symbol t (freq u)^r * wave (axis j) u
  have hint (j : Fin d) : IntegrableOn (H j) (zone d) :=
    integrable_zone ((((continuous_symbol ht).comp continuous_freq).pow r).mul
      (continuous_wave (axis j)))
  have heq (j : Fin d) : (∫ u in zone d, H j u) = coeff t r (axis i) := by
    obtain ⟨o,ho⟩ := PhysicalWindow.move_axis i ((mem_directions _).mpr (.inl ⟨j,rfl⟩))
    change coeff t r (axis j) = _
    rw [← ho, coeff_signed ht hs]
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  symm
  calc
    _ = ∫ u in zone d, (∑ j, H j u)/(d:ℝ) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [H, wave, axis_phase, FourierContinuity.s, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (f := H) (fun j _ => hint j)]
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hd

/-- The first three inverse transforms use precisely the spatial operations in `powers`. -/
theorem first_three (ht : Good t) (hs : ∀ o : Orbit d, ∀ x, t (signedSite o x) = t x)
    (i : Fin d) :
    coeff t 1 (axis i) = t (axis i) ∧ coeff t 2 (axis i) = conv t t (axis i) ∧
    coeff t 3 (axis i) = cube t (axis i) := by
  have he := even_of_signed hs
  exact ⟨coeff_one ht.summable he _, (hasSum_pair ht.summable he _).tsum_eq.symm,
    (hasSum_shifted ht.summable he _).unique (shifted_hasSum ht _)⟩

/-! ## The singularity at zero on the unit-volume frequency cube -/

def mode (u : Fin d → ℝ) : ℝ := s (freq u)

theorem continuous_mode : Continuous (mode (d := d)) := by
  unfold mode FourierContinuity.s freq
  fun_prop

theorem measurable_zone (d : ℕ) : MeasurableSet (zone d) := by
  unfold zone
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc

theorem zone_abs {u : Fin d → ℝ} (hu : u ∈ zone d) (i : Fin d) : |u i| ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := hu i
  exact abs_le.mpr ⟨by linarith, hr⟩

/-- Jordan's inequality with the project's `2π` normalization. -/
theorem gap_coordinate {u : Fin d → ℝ} (hu : u ∈ zone d) (i : Fin d) :
    8 * (u i)^2 ≤ 1 - Real.cos (freq u i) := by
  have hπ := Real.pi_pos
  have ha : |freq u i| ≤ π := by
    rw [freq, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
    exact (mul_le_mul_of_nonneg_left (zone_abs hu i) (by positivity : 0 ≤ 2*π)).trans_eq
      (by ring)
  have h := Real.cos_le_one_sub_mul_cos_sq ha
  have he : 2 / π^2 * (freq u i)^2 = 8 * (u i)^2 := by
    unfold freq
    field_simp
    ring
  rw [he] at h
  linarith only [h]

theorem gap_norm (hd : 0 < d) {u : Fin d → ℝ} (hu : u ∈ zone d) :
    8 * ‖u‖^2 ≤ (d:ℝ) * (1 - mode u) := by
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsum : (d:ℝ) * (1-mode u) = ∑ i, (1-Real.cos (freq u i)) := by
    simp only [mode, FourierContinuity.s, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, mul_div_cancel₀ _ hd']
  rw [hsum]
  have hn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖) hn
  have hb : ‖u‖ ≤ ‖u i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ _))
  have he : ‖u‖^2 ≤ (u i)^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  exact ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)).trans
    (gap_coordinate hu i)).trans (Finset.single_le_sum (f := fun j => 1-Real.cos (freq u j))
      (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ i))

theorem gap_pos (hd : 0 < d) {u : Fin d → ℝ} (hu : u ∈ zone d) (hne : u ≠ 0) :
    0 < 1 - mode u := by
  have hn := norm_pos_iff.mpr hne
  exact pos_of_mul_pos_right ((show 0 < 8 * ‖u‖^2 by positivity).trans_le (gap_norm hd hu))
    (Nat.cast_nonneg _)

theorem gap_ae (hd : 0 < d) : ∀ᵐ u ∂volume.restrict (zone d), 0 < 1 - mode u := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  filter_upwards [ae_restrict_mem (measurable_zone d),
    (volume.restrict (zone d)).ae_ne 0] with u hu hn
  exact gap_pos hd hu hn

/-- No singular-integral hypothesis. In dimension `d > 2j` the inverse power
of the spectral gap is locally dominated by a radial integrable power. -/
theorem integrable_gap {j : ℕ} (hdj : 2*j < d) :
    IntegrableOn (fun u => ((1 - mode u)^j)⁻¹) (zone d) := by
  have hd : 0 < d := by omega
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let b (u : Fin d → ℝ) := (d:ℝ)^j * ‖u‖ ^ (-(↑(2*j) : ℝ))
  have hd' : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_pi, Fintype.card_fin]; omega
  have hα : (↑(2*j) : ℝ) < Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_pi, Fintype.card_fin]; exact_mod_cast hdj
  have hb : IntegrableOn b (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow hd' (C := (d:ℝ)^j) hα ?_ ?_
    · exact Eventually.of_forall fun u => (Real.norm_of_nonneg
        (show 0 ≤ b u by unfold b; positivity)).le
    · unfold b
      exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hsub : zone d ⊆ Metric.ball (0 : Fin d → ℝ) 1 := by
    intro u hu
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt ?_ (by norm_num : (1:ℝ)/2 < 1))
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
      fun i => by rw [Real.norm_eq_abs]; exact zone_abs hu i
  refine Integrable.mono' (hb.mono_set hsub)
    ((((continuous_const.sub continuous_mode).pow j).measurable.inv).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurable_zone d),
    (volume.restrict (zone d)).ae_ne 0] with u hu hn
  have hg := gap_pos hd hu hn
  have hu' := norm_pos_iff.mpr hn
  have hle : ‖u‖^2 ≤ (d:ℝ) * (1 - mode u) := by
    nlinarith only [gap_norm hd hu, sq_nonneg ‖u‖]
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hle j
  rw [mul_pow] at hpow
  unfold b
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((1 - mode u)^j)⁻¹),
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, pow_mul, ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hpow

/-- All continuous numerators are allowed, e.g. a signed polynomial or
its absolute value or a Bernstein enclosure. -/
theorem integrable_fraction {j : ℕ} (hdj : 2*j < d) {A : ℝ → ℝ} (hA : Continuous A) :
    IntegrableOn (fun u => A (mode u) / (1 - mode u)^j) (zone d) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hA.continuousOn
  simp only [div_eq_mul_inv]
  exact (integrable_gap hdj).bdd_mul (c := C) (hA.comp continuous_mode).aestronglyMeasurable
    (Eventually.of_forall fun u => hC _ (abs_le.mp (FourierContinuity.abs_s_le_one (freq u))))

theorem continuous_walkPoly (d j : ℕ) : Continuous (fun t => walkPoly d t j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp only [walkPoly]; exact continuous_const
  | one => simp only [walkPoly]; fun_prop
  | more j ih ih' =>
    simp only [walkPoly]
    exact ((continuous_const.mul continuous_id').mul ih').sub (continuous_const.mul ih)

theorem continuous_shortPoly (d : ℕ) (P : ℝ) (h : ℕ) : Continuous (shortPoly d P h) := by
  unfold shortPoly
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_walkPoly d (j+1))

theorem continuous_tailPoly (d : ℕ) (P : ℝ) (h : ℕ) : Continuous (tailPoly d P h) :=
  continuous_const.mul (continuous_walkPoly d h)

/-! ## The signed short term and the absolute tail in formula (4.2) -/

/-- Coefficient of the `j`-tail product before taking the absolute value or
multiplying by the binomial coefficient. `j = 0` gives `t * w(t)^r`. -/
def numerator (d : ℕ) (P : ℝ) (h r j : ℕ) (t : ℝ) : ℝ :=
  t * shortPoly d P h t ^ (r-j) * tailPoly d P h t ^ j

theorem continuous_numerator (d : ℕ) (P : ℝ) (h r j : ℕ) :
    Continuous (numerator d P h r j) :=
  (continuous_id'.mul ((continuous_shortPoly d P h).pow (r-j))).mul
    ((continuous_tailPoly d P h).pow j)

/-- `M` in the paper, written with `j+1` ranging from `1` through `r`.
Its value is independent of the subcritical percolation parameter. -/
def M (d : ℕ) (P L : ℝ) (h r : ℕ) : ℝ :=
  (∫ u in zone d, mode u * shortPoly d P h (mode u)^r) +
    ∑ j ∈ Finset.range r, (r.choose (j+1) : ℝ) * L^(j+1) *
      ∫ u in zone d, |numerator d P h r (j+1) (mode u)| / (1-mode u)^(j+1)

theorem mixed_le {g F L : ℝ} (hg : 0 < g) (hf : 0 ≤ F) (hir : g * F ≤ L)
    (A : ℝ) (r j : ℕ) :
    (r.choose j : ℝ) * A * F^j ≤ (r.choose j : ℝ) * L^j * (|A| / g^j) := by
  have hF : F ≤ L / g := (le_div_iff₀ hg).mpr (by rwa [mul_comm])
  calc
    _ = (r.choose j : ℝ) * (A * F^j) := mul_assoc _ _ _
    _ ≤ (r.choose j : ℝ) * (|A| * (L/g)^j) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ hf hF j) (pow_nonneg hf j)
          (abs_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [div_pow]; ring

theorem split_power (d : ℕ) (P : ℝ) (h r : ℕ) (t F : ℝ) :
    t * (shortPoly d P h t + tailPoly d P h t * F)^r =
      t * shortPoly d P h t^r + ∑ j ∈ Finset.range r,
        (r.choose (j+1) : ℝ) * numerator d P h r (j+1) t * F^(j+1) := by
  rw [add_comm (shortPoly _ _ _ _), add_pow, Finset.sum_range_succ', add_comm, mul_add,
    Finset.mul_sum]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [numerator, mul_pow]
  ring

/-- One mixed integral. Neither `w`, `q` nor `s` is assumed nonnegative. -/
theorem mixed_integral_le {j : ℕ} {L : ℝ} (hdj : 2*j < d)
    (hc : (p:ℝ) < (critical d:ℝ)) (hir : infrared d p L) (P : ℝ) (h r : ℕ) :
    (∫ u in zone d, (r.choose j : ℝ) * numerator d P h r j (mode u) * f d p (freq u)^j) ≤
      (r.choose j : ℝ) * L^j *
        ∫ u in zone d, |numerator d P h r j (mode u)| / (1-mode u)^j := by
  have ht := (good_kernel hc).summable
  have hf : Continuous (fun u => f d p (freq u)) := (continuous_symbol ht).comp continuous_freq
  have hn := continuous_numerator d P h r j
  rw [← integral_const_mul]
  apply integral_mono_ae
    (integrable_zone ((continuous_const.mul (hn.comp continuous_mode)).mul (hf.pow j)))
    ((integrable_fraction hdj hn.abs).const_mul _)
  filter_upwards [gap_ae (by omega : 0 < d)] with u hu
  exact mixed_le hu (KernelFourier.fourier_nonneg ht (freq u)) (hir (freq u)) _ _ _

/-- Equation (4.2) for every order with `2*r < d` and every cutoff. This is
the coefficient of the actual spatial envelope at an arbitrary single axis. -/
theorem coeff_le_M {r : ℕ} {L : ℝ} (hdr : 2*r < d) (hp : (p:ℝ) ≤ P)
    (hc : (p:ℝ) < (critical d:ℝ)) (hir : infrared d p L) (i : Fin d) (h : ℕ) :
    coeff (envelope d p P h) r (axis i) ≤ M d P L h r := by
  let A (u : Fin d → ℝ) := mode u * shortPoly d P h (mode u)^r
  let H (j : ℕ) (u : Fin d → ℝ) :=
    (r.choose (j+1) : ℝ) * numerator d P h r (j+1) (mode u) * f d p (freq u)^(j+1)
  have hf : Continuous (fun u => f d p (freq u)) :=
    (continuous_symbol (good_kernel hc).summable).comp continuous_freq
  have ha : IntegrableOn A (zone d) := integrable_zone
    (continuous_mode.mul (((continuous_shortPoly d P h).comp continuous_mode).pow r))
  have hh (j : ℕ) (_ : j ∈ Finset.range r) : IntegrableOn (H j) (zone d) :=
    integrable_zone ((continuous_const.mul
      ((continuous_numerator d P h r (j+1)).comp continuous_mode)).mul (hf.pow (j+1)))
  rw [coeff_axis (good_envelope hc hp h).summable (envelope_signed p P h) i r]
  calc
    _ = ∫ u in zone d, A u + ∑ j ∈ Finset.range r, H j u := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [symbol_envelope hc]
      exact split_power d P h r (mode u) (f d p (freq u))
    _ = (∫ u in zone d, A u) + ∑ j ∈ Finset.range r, ∫ u in zone d, H j u := by
      rw [integral_add ha (integrable_finsetSum _ (f := H) hh), integral_finsetSum _ (f := H) hh]
    _ ≤ _ := by
      unfold M
      refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      exact mixed_integral_le (j := j+1) (by omega) hc hir P h r

/-- Actual spatial majorant, with no model input beyond subcriticality,
`p ≤ P` and the given infrared bound. -/
theorem powers_le_M {L : ℝ} (hd : 6 < d) (hp : (p:ℝ) ≤ P)
    (hc : (p:ℝ) < (critical d:ℝ)) (hir : infrared d p L) (i : Fin d) (h : ℕ) :
    let R := envelope d p P h
    R (axis i) ≤ M d P L h 1 ∧ conv R R (axis i) ≤ M d P L h 2 ∧
      cube R (axis i) ≤ M d P L h 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := first_three (good_envelope hc hp h) (envelope_signed p P h) i
  exact ⟨h₁.symm.trans_le (coeff_le_M (by omega) hp hc hir i h),
    h₂.symm.trans_le (coeff_le_M (by omega) hp hc hir i h),
    h₃.symm.trans_le (coeff_le_M (by omega) hp hc hir i h)⟩

/-- Formula (4.2) for the off-origin two-point kernel itself, before
averaging over neighbours. All three comparisons take place in space. -/
theorem off_powers_le_M {L : ℝ} {h : ℕ} (hd : 6 < d) (hh : 0 < h) (hp : (p:ℝ) ≤ P)
    (hc : (p:ℝ) < (critical d:ℝ)) (hir : infrared d p L) (i : Fin d) :
    let a := off (realKernel d p)
    a (axis i) ≤ M d P L h 1 ∧ conv a a (axis i) ≤ M d P L h 2 ∧
      cube a (axis i) ≤ M d P L h 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := powers_le_M hd hp hc hir i h
  obtain ⟨h₂',h₃'⟩ := PrefixPower.powers_le hh hp hc
  exact ⟨(off_le_envelope hh hp (axis i)).trans h₁, (h₂' _).trans h₂, (h₃' _).trans h₃⟩

/-- Only three parameter-independent integrals remain for each dimension. -/
def Bounds (d : ℕ) (P m₁ m₂ m₃ : ℝ) : Prop :=
  M d P 1.30 16 1 ≤ m₁ ∧ M d P 1.30 16 2 ≤ m₂ ∧ M d P 1.30 16 3 ≤ m₃

/-- Same quantifiers as `PhysicalWindow.Inputs.powers`. -/
theorem powers {a m₁ m₂ m₃ : ℝ} (hd : 6 < d) (i : Fin d) (H : Bounds d P m₁ m₂ m₃) :
    ∀ q : unitInterval, (q:ℝ) ∈ Set.Icc a P → (q:ℝ) < (critical d:ℝ) →
      infrared d q 1.30 → let R := envelope d q P 16
      R (axis i) ≤ m₁ ∧ conv R R (axis i) ≤ m₂ ∧ cube R (axis i) ≤ m₃ := by
  intro q hq hc hir
  obtain ⟨h₁,h₂,h₃⟩ := powers_le_M hd hq.2 hc hir i 16
  exact ⟨h₁.trans H.1, h₂.trans H.2.1, h₃.trans H.2.2⟩

theorem nine (H : Bounds 9 (3/50) 0.06541305 0.02838761 0.08476043) :
    ∀ q : unitInterval, (q:ℝ) ∈ Set.Icc (1/17) (3/50) → (q:ℝ) < (critical 9:ℝ) →
      infrared 9 q 1.30 → let R := envelope 9 q (3/50) 16
      R (axis 0) ≤ 0.06541305 ∧ conv R R (axis 0) ≤ 0.02838761 ∧
      cube R (axis 0) ≤ 0.08476043 := powers (by decide) 0 H

theorem ten (H : Bounds 10 0.053978375397 0.05818372 0.02092135 0.04640206) :
    ∀ q : unitInterval, (q:ℝ) ∈ Set.Icc (1/19) 0.053978375397 → (q:ℝ) < (critical 10:ℝ) →
      infrared 10 q 1.30 → let R := envelope 10 q 0.053978375397 16
      R (axis 0) ≤ 0.05818372 ∧ conv R R (axis 0) ≤ 0.02092135 ∧
      cube R (axis 0) ≤ 0.04640206 := powers (by decide) 0 H

/-! ## Further reduction of `Bounds` to ordinary returns and three Green integrals -/

open WalkCore (walk)

/-- No combinatorial moments are assumed. Each ordinary moment is a genuine
simple random walk return probability, including time zero. -/
theorem mode_moment (hd : 0 < d) (n : ℕ) :
    (∫ u in zone d, mode u ^ n) = walk d n 0 := by
  let c : ℝ := (2 * (d:ℝ))⁻¹
  let D : Site d → ℝ := fun x => c * B d 1 x
  have hs : Summable D := (B_sum d 1).mul_left c
  have he : ∀ x, D (-x) = D x := fun x => by
    unfold D
    rw [even_of_signed B_one_signed]
  have hD (k : Fin d → ℝ) : symbol D k = s k := by
    have hn : 2 * (d:ℝ) ≠ 0 := by positivity
    calc
      _ = c * symbol (B d 1) k := by simp only [symbol, D, mul_assoc, tsum_mul_left]
      _ = _ := by rw [symbol_B_one, ← mul_assoc, show c * (2*(d:ℝ)) = 1 from inv_mul_cancel₀ hn,
        one_mul]
  have hwalk (r : ℕ) (z : Site d) : coeff D r z = walk d r z := by
    induction r generalizing z with
    | zero => rw [coeff_zero, WalkCore.walk]
    | succ r ih =>
      rw [← (hasSum_coeff_succ hs he r z).tsum_eq, WalkCore.walk]
      simp only [D, ih, mul_assoc, tsum_mul_left]
      rw [step_sum (fun e => walk d r (z-e)), div_eq_mul_inv, mul_comm]
  rw [← hwalk, coeff]
  simp only [hD, mode, wave, phase, Pi.zero_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero, Real.cos_zero, mul_one]

/-- The even / odd majorization used after (4.2). No sign assumption on `O`. -/
theorem parity_majorant {t E O e o : ℝ} (ht : |t| ≤ 1) (he : 0 ≤ e) (ho : 0 ≤ o)
    (hE : -e ≤ E) (hO : -o ≤ O) :
    |E + t * O| ≤ E + (1+t^2)/2 * O + 2*(e+o) := by
  have h₁ : |E| ≤ E + 2*e := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |O| ≤ O + 2*o := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha : |t| ≤ (1+t^2)/2 := by nlinarith [sq_nonneg (1-|t|), sq_abs t]
  have hb : (1+t^2)/2 ≤ 1 := by
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) ht 2, sq_abs t]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hm := mul_le_mul ha h₂ (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith only [h₁, hm, mul_le_mul_of_nonneg_right hb ho]

/-- Inverse moments of the gap. Only `1,2,3` will be needed. -/
def J (d j : ℕ) : ℝ := ∫ u in zone d, ((1 - mode u)^j)⁻¹

/-- Regular coefficients in `s` and the principal part in `1-s`, ordered
as in the two shifts of `prefix.py`. -/
structure Expansion where
  count : ℕ
  regular : ℕ → ℝ
  singular : ℕ → ℝ

namespace Expansion
variable (v : Expansion)

def value (j : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range v.count, v.regular k * t^k) +
    ∑ k ∈ Finset.range j, v.singular k * ((1-t)^(j-k))⁻¹

def cost (d j : ℕ) (G : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range v.count, v.regular k * walk d k 0) +
    ∑ k ∈ Finset.range j, v.singular k * G (j-k)

theorem evaluate {j : ℕ} (hdj : 2*j < d) :
    IntegrableOn (fun u => v.value j (mode u)) (zone d) ∧
    (∫ u in zone d, v.value j (mode u)) = v.cost d j (J d) := by
  let A (k : ℕ) (u : Fin d → ℝ) := v.regular k * mode u^k
  let B' (k : ℕ) (u : Fin d → ℝ) := v.singular k * ((1-mode u)^(j-k))⁻¹
  have ha (k : ℕ) (_ : k ∈ Finset.range v.count) : IntegrableOn (A k) (zone d) :=
    integrable_zone (continuous_const.mul (continuous_mode.pow k))
  have hb (k : ℕ) (_ : k ∈ Finset.range j) : IntegrableOn (B' k) (zone d) :=
    (integrable_gap (show 2*(j-k) < d by omega)).const_mul _
  have HA := integrable_finsetSum _ (f := A) ha
  have HB := integrable_finsetSum _ (f := B') hb
  refine ⟨HA.add HB, ?_⟩
  unfold value cost
  rw [integral_add HA HB, integral_finsetSum _ (f := A) ha, integral_finsetSum _ (f := B') hb]
  simp only [A, B', integral_const_mul, mode_moment (by omega : 0 < d), J]

def upper (d j : ℕ) (lo hi : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range v.count, v.regular k * walk d k 0) +
    ∑ k ∈ Finset.range j, v.singular k * (if 0 ≤ v.singular k then hi (j-k) else lo (j-k))

/-- Each singular coefficient must use the corresponding signed endpoint. -/
theorem cost_le {j : ℕ} {lo hi : ℕ → ℝ}
    (hG : ∀ l, 1 ≤ l → l ≤ j → J d l ∈ Set.Icc (lo l) (hi l)) :
    v.cost d j (J d) ≤ v.upper d j lo hi := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  obtain ⟨hl,hr⟩ := hG (j-k) (by omega) (by omega)
  split
  · exact mul_le_mul_of_nonneg_left hr (by assumption)
  · exact mul_le_mul_of_nonpos_left hl (le_of_not_ge (by assumption))

/-- Polynomial numerator after clearing the `j`-th power of the gap. -/
def cleared (j : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range v.count, v.regular k * t^k) * (1-t)^j +
    ∑ k ∈ Finset.range j, v.singular k * (1-t)^k

theorem value_mul {t : ℝ} (ht : 0 < 1-t) (j : ℕ) :
    v.value j t * (1-t)^j = v.cleared j t := by
  rw [value, cleared, add_mul]
  simp only [Finset.sum_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hk' : k ≤ j := (Finset.mem_range.mp hk).le
  rw [mul_assoc, mul_comm _ ((1-t)^j), ← pow_sub₀ _ ht.ne' (Nat.sub_le j k), Nat.sub_sub_self hk']

/-- A univariate polynomial inequality and bounds on the finitely many
`J`'s suffice. The test at `t = 1` involves no division. -/
theorem integral_le {j : ℕ} {lo hi : ℕ → ℝ} {A : ℝ → ℝ} (hdj : 2*j < d)
    (hA : Continuous A) (hpoly : ∀ t, |t| ≤ 1 → A t ≤ v.cleared j t)
    (hG : ∀ l, 1 ≤ l → l ≤ j → J d l ∈ Set.Icc (lo l) (hi l)) :
    (∫ u in zone d, A (mode u) / (1-mode u)^j) ≤ v.upper d j lo hi := by
  obtain ⟨hint, hval⟩ := v.evaluate hdj
  refine le_trans ?_ (hval.trans_le (v.cost_le hG))
  apply integral_mono_ae (integrable_fraction hdj hA) hint
  filter_upwards [gap_ae (by omega : 0 < d)] with u hu
  exact (div_le_iff₀ (pow_pos hu j)).mpr
    ((hpoly _ (FourierContinuity.abs_s_le_one (freq u))).trans_eq (v.value_mul hu j).symm)
end Expansion

/-- A row of certificates for a fixed `r`, with the short term indexed by zero.
The `j = 0` numerator is signed. -/
def polynomialTests (d : ℕ) (P : ℝ) (h r : ℕ) (v : ℕ → Expansion) : Prop :=
  (∀ t, |t| ≤ 1 → t * shortPoly d P h t ^ r ≤ (v 0).cleared 0 t) ∧
  ∀ j, 1 ≤ j → j ≤ r → ∀ t, |t| ≤ 1 → |numerator d P h r j t| ≤ (v j).cleared j t

def upperRow (d : ℕ) (L : ℝ) (r : ℕ) (v : ℕ → Expansion) (lo hi : ℕ → ℝ) : ℝ :=
  (v 0).upper d 0 lo hi + ∑ j ∈ Finset.range r,
    (r.choose (j+1) : ℝ) * L^(j+1) * (v (j+1)).upper d (j+1) lo hi

theorem M_le_upperRow {h r : ℕ} {L : ℝ} {lo hi : ℕ → ℝ} {v : ℕ → Expansion}
    (hdr : 2*r < d) (hL : 0 ≤ L) (hpoly : polynomialTests d P h r v)
    (hG : ∀ l, 1 ≤ l → l ≤ r → J d l ∈ Set.Icc (lo l) (hi l)) :
    M d P L h r ≤ upperRow d L r v lo hi := by
  unfold M upperRow
  refine add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)
  · have h₀ := (v 0).integral_le (j := 0) (lo := lo) (hi := hi) (d := d) (by omega)
      (continuous_id'.mul ((continuous_shortPoly d P h).pow r)) hpoly.1
      (fun l hl hl' => hG l hl (by omega))
    simpa only [pow_zero, div_one, Pi.mul_apply, Pi.pow_apply] using h₀
  · have hj' : j+1 ≤ r := Finset.mem_range.mp hj
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (v (j+1)).integral_le (by omega)
      (continuous_numerator d P h r (j+1)).abs (hpoly.2 _ (by omega) hj')
      (fun l hl hl' => hG l hl (hl'.trans hj'))

/-- A concrete way to supply the three remaining scalar inequalities without
assuming any envelope bounds. All tests are independent of `p`. -/
theorem bounds_of_rows {lo hi : ℕ → ℝ} {m₁ m₂ m₃ : ℝ} (hd : 6 < d) (v : ℕ → ℕ → Expansion)
    (hG : ∀ l, 1 ≤ l → l ≤ 3 → J d l ∈ Set.Icc (lo l) (hi l))
    (hpoly : ∀ r, 1 ≤ r → r ≤ 3 → polynomialTests d P 16 r (v r))
    (h₁ : upperRow d 1.30 1 (v 1) lo hi ≤ m₁)
    (h₂ : upperRow d 1.30 2 (v 2) lo hi ≤ m₂)
    (h₃ : upperRow d 1.30 3 (v 3) lo hi ≤ m₃) :
    Bounds d P m₁ m₂ m₃ := by
  have hr (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 3) : M d P 1.30 16 r ≤ upperRow d 1.30 r (v r) lo hi :=
    M_le_upperRow (by omega) (by norm_num) (hpoly r hl hu) (fun l h h' => hG l h (h'.trans hu))
  exact ⟨(hr 1 (by decide) (by decide)).trans h₁, (hr 2 (by decide) (by decide)).trans h₂,
    (hr 3 (by decide) (by decide)).trans h₃⟩

/-! ## The Green integrals are actual binomially weighted return sums -/

open Topology

/-- Removing an Abel factor from nonnegative summands, without assuming
summability at the endpoint. Use finite partial sums in both directions. -/
theorem abel_nonnegative {a : ℕ → ℝ} {g : ℝ → ℝ} {b : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ x ∈ Set.Ico (0:ℝ) 1, HasSum (fun n => a n * x^n) (g x))
    (hg : Tendsto g (𝓝[<] 1) (𝓝 b)) : HasSum a b := by
  have hx : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Set.Ico 0 1 := Ico_mem_nhdsLT zero_lt_one
  apply hasSum_of_isLUB_of_nonneg b ha
  constructor
  · rintro _ ⟨S,rfl⟩
    have ht : Tendsto (fun x : ℝ => ∑ n ∈ S, a n * x^n) (𝓝[<] 1) (𝓝 (∑ n ∈ S, a n)) := by
      have cont : Continuous (fun x : ℝ => ∑ n ∈ S, a n * x^n) := by fun_prop
      simpa using (cont.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
    apply le_of_tendsto_of_tendsto ht hg
    filter_upwards [hx] with x h
    exact ((hs x h).summable.sum_le_tsum S (fun n _ => mul_nonneg (ha n)
      (pow_nonneg h.1 n))).trans_eq (hs x h).tsum_eq
  · intro c hc
    apply le_of_tendsto hg
    filter_upwards [hx] with x h
    apply le_of_tendsto (hs x h)
    exact Eventually.of_forall fun S => (Finset.sum_le_sum (s := S) (fun n _ =>
      mul_le_of_le_one_right (ha n) (pow_le_one₀ h.1 h.2.le))).trans (hc ⟨S,rfl⟩)

def damped (d j : ℕ) (x : ℝ) : ℝ := ∫ u in zone d, ((1-x*mode u)^j)⁻¹

theorem damped_sum (hd : 0 < d) (k : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun n => (((n+k).choose k : ℝ) * walk d n 0) * x^n) (damped d (k+1) x) := by
  let c (n : ℕ) := ((n+k).choose k : ℝ) * x^n
  let F (n : ℕ) (u : Fin d → ℝ) := c n * mode u^n
  have hx' : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1]; exact hx.2
  have hh : HasSum (fun n => ∫ u in zone d, F n u) (damped d (k+1) x) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (f := fun u => ((1-x*mode u)^(k+1))⁻¹) (fun n _ => c n) ?_ ?_ ?_ ?_ ?_
    · exact fun n => (continuous_const.mul (continuous_mode.pow n)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun u => ?_
      have hc : 0 ≤ c n := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)
      unfold F
      rw [norm_mul, Real.norm_of_nonneg hc, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right hc (pow_le_one₀ (abs_nonneg _)
        (FourierContinuity.abs_s_le_one (freq u)))
    · exact Eventually.of_forall fun _ => (hasSum_choose_mul_geometric_of_norm_lt_one k hx').summable
    · exact integrable_zone continuous_const
    · refine Eventually.of_forall fun u => ?_
      have h : ‖x * mode u‖ < 1 := by
        rw [norm_mul, Real.norm_eq_abs (mode u)]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (FourierContinuity.abs_s_le_one (freq u))).trans_lt hx'
      simpa only [F, c, mul_pow, one_div, mul_assoc] using
        hasSum_choose_mul_geometric_of_norm_lt_one k h
  refine hh.congr_fun fun n => ?_
  rw [show (∫ u in zone d, F n u) = c n * walk d n 0 by
    simp only [F, integral_const_mul, mode_moment hd]]
  unfold c
  ring

theorem damped_limit {j : ℕ} (hdj : 2*j < d) :
    Tendsto (damped d j) (𝓝[<] 1) (𝓝 (J d j)) := by
  have hgap := gap_ae (by omega : 0 < d)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun x u => ((1-x*mode u)^j)⁻¹) (f := fun u => ((1-mode u)^j)⁻¹)
    (μ := volume.restrict (zone d)) (fun u => 1 + ((1-mode u)^j)⁻¹) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (((continuous_const.sub (continuous_const.mul continuous_mode)).pow j).measurable.inv).aestronglyMeasurable
  · filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    filter_upwards [hgap] with u hu
    by_cases hs : 0 ≤ mode u
    · have hb : 1 - mode u ≤ 1 - x * mode u := sub_le_sub_left (mul_le_of_le_one_left hs hx.2.le) _
      have ha : 0 < 1 - x * mode u := hu.trans_le hb
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((1 - x*mode u)^j)⁻¹)]
      exact (inv_anti₀ (pow_pos hu j) (pow_le_pow_left₀ hu.le hb j)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hb : 1 ≤ 1 - x*mode u := by
        linarith only [mul_nonpos_of_nonneg_of_nonpos hx.1 (le_of_not_ge hs)]
      have ha : 0 < 1 - x * mode u := zero_lt_one.trans_le hb
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((1 - x*mode u)^j)⁻¹)]
      exact (inv_le_one_of_one_le₀ (one_le_pow₀ hb)).trans (le_add_of_nonneg_right (by positivity))
  · exact (integrable_zone (continuous_const (y := (1:ℝ)))).add (integrable_gap hdj)
  · filter_upwards [hgap] with u hu
    have hx : Tendsto (fun x : ℝ => 1 - x * mode u) (𝓝[<] 1) (𝓝 (1 - mode u)) := by
      have ht : Continuous (fun x : ℝ => 1 - x * mode u) := by fun_prop
      simpa only [one_mul] using (ht.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
    exact (hx.pow j).inv₀ (pow_pos hu j).ne'

/-- `J₁,J₂,J₃` have respective return weights `1,n+1,(n+2)(n+1)/2`. -/
theorem J_hasSum {k : ℕ} (hd : 2*(k+1) < d) :
    HasSum (fun n => ((n+k).choose k : ℝ) * walk d n 0) (J d (k+1)) :=
  abel_nonnegative (fun n => mul_nonneg (Nat.cast_nonneg _) (WalkCore.walk_nonneg d n 0))
    (damped_sum (by omega) k) (damped_limit hd)

/-- After each step the sum of the coordinates changes parity. -/
theorem walk_parity (n : ℕ) (z : Site d)
    (hz : (∑ i, z i) % 2 ≠ (n:ℤ) % 2) : walk d n z = 0 := by
  induction n generalizing z with
  | zero =>
    have hn : z ≠ 0 := by intro h; subst z; simp at hz
    simp [WalkCore.walk, hn]
  | succ n ih =>
    rw [WalkCore.walk, Finset.sum_eq_zero, zero_div]
    intro e he
    apply ih
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    have hdir : (∑ i, e i) = 1 ∨ (∑ i, e i) = -1 := by
      rcases (mem_directions e).mp he with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · left; simp [axis]
      · right; simp [axis]
    omega

/-- The even-time version exactly matches the indexing of `check.green`. -/
theorem J_even {k : ℕ} (hd : 2*(k+1) < d) :
    HasSum (fun n => ((2*n+k).choose k : ℝ) * walk d (2*n) 0) (J d (k+1)) := by
  have hi : Function.Injective (fun n : ℕ => 2*n) := by intro m n h; dsimp only at h; omega
  have hz (n : ℕ) (hn : n ∉ Set.range (fun l : ℕ => 2*l)) :
      ((n+k).choose k : ℝ) * walk d n 0 = 0 := by
    have h : (n:ℤ) % 2 ≠ 0 := fun hh => hn ⟨n/2, by dsimp only; omega⟩
    rw [walk_parity n (0 : Site d) (by simp [Ne.symm h]), mul_zero]
  exact (hi.hasSum_iff hz).mpr (J_hasSum hd)

/-- Only ordinary and binomially weighted simple-walk returns occur here. -/
def returnSum (d l : ℕ) : ℝ :=
  ∑' n : ℕ, ((2*n+(l-1)).choose (l-1) : ℝ) * walk d (2*n) 0

/-- Full `PhysicalWindow` power field from finite polynomial rows and
bounds on three return series. No integral estimates appear as hypotheses. -/
theorem powers_of_rows {a m₁ m₂ m₃ : ℝ} {lo hi : ℕ → ℝ} (hd : 6 < d) (i : Fin d)
    (v : ℕ → ℕ → Expansion)
    (hG : ∀ l, 1 ≤ l → l ≤ 3 → returnSum d l ∈ Set.Icc (lo l) (hi l))
    (hpoly : ∀ r, 1 ≤ r → r ≤ 3 → polynomialTests d P 16 r (v r))
    (h₁ : upperRow d 1.30 1 (v 1) lo hi ≤ m₁)
    (h₂ : upperRow d 1.30 2 (v 2) lo hi ≤ m₂)
    (h₃ : upperRow d 1.30 3 (v 3) lo hi ≤ m₃) :
    ∀ q : unitInterval, (q:ℝ) ∈ Set.Icc a P → (q:ℝ) < (critical d:ℝ) →
      infrared d q 1.30 → let R := envelope d q P 16
      R (axis i) ≤ m₁ ∧ conv R R (axis i) ≤ m₂ ∧ cube R (axis i) ≤ m₃ := by
  apply powers hd i
  refine bounds_of_rows hd v ?_ hpoly h₁ h₂ h₃
  rintro (_|k) hl hu
  · omega
  · rw [← (J_even (show 2*(k+1) < d by omega)).tsum_eq]
    exact hG (k+1) hl hu

end PercolationIR.PrefixEnvelope8
