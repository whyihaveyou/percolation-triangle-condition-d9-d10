import PercolationIR.FourierContinuity
import PercolationIR.KernelFourier
import PercolationIR.StartStrict

/-! The signed first-step remainder at the non-backtracking parameter.
The kernel is the actual lattice two-point function. -/
noncomputable section
open Filter Topology
namespace PercolationIR.FourierStart
open BoxExhaustion KernelLimit LatticeApplication FourierContinuity StartStrict
open KernelFourier (phase phase_sub)

variable {d : ℕ} {p : ℝ}

private theorem sum_axes (g : Site d → ℝ) :
    ∑ e ∈ directions d, g e = ∑ i : Fin d, (g (axis i) + g (-axis i)) := by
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

private theorem symbol (k : Fin d → ℝ) (x : Site d) :
    ∑ e ∈ directions d, Real.cos (phase k (x - e)) =
      (2 * (d : ℝ) * s k) * Real.cos (phase k x) := by
  have ha (i : Fin d) : phase k (axis i) = k i := by
    simp [phase, axis, mul_ite]
  have hn (i : Fin d) : phase k (-axis i) = -k i := by
    rw [← zero_sub, phase_sub, ha]
    simp [phase]
  have hs : (d : ℝ) * s k = ∑ i, Real.cos (k i) := by
    by_cases hd : d = 0
    · subst d
      simp
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd)
  rw [sum_axes, mul_assoc 2, hs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phase_sub, phase_sub, ha, hn, sub_neg_eq_add, Real.cos_sub, Real.cos_add]
  ring

def average (d : ℕ) (p : ℝ) (x : Site d) : ℝ :=
  (∑ e ∈ directions d, realKernel d p (x + e)) / (2 * (d : ℝ))

/-- Reindex each absolutely summable shifted row, then sum the paired phases. -/
theorem average_hasSum (hd : 2 ≤ d) (ht : Summable (realKernel d p)) (k : Fin d → ℝ) :
    HasSum (fun x => average d p x * Real.cos (phase k x)) (s k * f d p k) := by
  let g (e x : Site d) := realKernel d p x * Real.cos (phase k (x - e))
  let z (e : Site d) := ∑' x, g e x
  have hg (e : Site d) : HasSum (g e) (z e) := by
    apply Summable.hasSum
    refine ht.abs.of_norm_bounded fun x => ?_
    unfold g
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have he (e : Site d) : HasSum (fun x => realKernel d p (x + e) * Real.cos (phase k x)) (z e) := by
    refine ((Equiv.addRight e).hasSum_iff.mpr (hg e)).congr_fun fun x => ?_
    change _ = g e (x + e)
    unfold g
    rw [add_sub_cancel_right]
  have hz : ∑ e ∈ directions d, z e = (2 * (d : ℝ) * s k) * f d p k := by
    have h := hasSum_sum (f := g) (a := z) (s := directions d) (fun e _ => hg e)
    have hc : HasSum (fun x => realKernel d p x * Real.cos (phase k x)) (f d p k) :=
      (summable_cos ht k).hasSum
    refine h.unique ((hc.mul_left (2 * (d : ℝ) * s k)).congr_fun fun x => ?_)
    simp only [g, ← Finset.mul_sum, symbol]
    ring
  have h := hasSum_sum (s := directions d) (a := z)
    (f := fun e x => realKernel d p (x + e) * Real.cos (phase k x)) (fun e _ => he e)
  have hn : 2 * (d : ℝ) ≠ 0 := by
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h' := h.mul_left (2 * (d : ℝ))⁻¹
  rw [hz, mul_assoc (2 * (d : ℝ)), inv_mul_cancel_left₀ hn] at h'
  refine h'.congr_fun fun x => ?_
  rw [average, ← Finset.sum_mul, div_eq_inv_mul, mul_assoc]

/-- The source `1-p` accounts for the bond lower bound at each neighbour. -/
def loss (d : ℕ) (p : ℝ) (x : Site d) : ℝ :=
  (if x = 0 then 1-p else 0) + average d p x - realKernel d p x

theorem loss_nonneg (hd : 2 ≤ d) (x : Site d) : 0 ≤ loss d (pI d hd) x := by
  let t := pI d hd
  have hr : (2 * (d : ℝ) - 1) * (t : ℝ) = 1 := pI_mul hd
  have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (by
    intro h; rw [← h, mul_zero] at hr; exact zero_ne_one hr)
  have hn : 0 < 2 * (d : ℝ) := by
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  change 0 ≤ loss d (t : ℝ) x
  rw [loss, sub_nonneg, average, realKernel_eq]
  by_cases hx : x = 0
  · subst x
    have hl : 2 * (d : ℝ) * (t : ℝ) ≤ ∑ e ∈ directions d, kernel (lattice d) t (0 + e) := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← card_directions, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine Finset.sum_le_sum fun e he => ?_
      exact adjacent_lower t ((lattice_adj _ _).mpr (by simpa using he))
    have h0 : kernel (lattice d) t 0 = 1 := fullTau_self _ _ _
    rw [ite_eq_left rfl, h0]
    have hh := (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hl :
      (t : ℝ) * (2 * (d : ℝ)) ≤ ∑ e ∈ directions d, kernel (lattice d) t (0 + e))
    linarith only [hh]
  · rw [ite_eq_right hx, zero_add, le_div_iff₀ hn, mul_comm]
    have hs := lattice_star t (neg_ne_zero.mpr hx)
    have hc : 1 + (2 * (d : ℝ) - 1) * (t : ℝ)^2 = (t : ℝ) * (2 * (d : ℝ)) := by
      linear_combination (t : ℝ) * hr - hr
    rw [hc, neg_neg, mul_assoc] at hs
    simpa only [sub_neg_eq_add, add_comm x] using le_of_mul_le_mul_left hs hp

/-- No interchange of a spatial majorant and a Fourier inequality is used. -/
theorem loss_hasSum (hd : 2 ≤ d) (ht : Summable (realKernel d p)) (k : Fin d → ℝ) :
    HasSum (fun x => loss d p x * Real.cos (phase k x))
      (1 - p - (1 - s k) * f d p k) := by
  have hf : HasSum (fun x => realKernel d p x * Real.cos (phase k x)) (f d p k) :=
    (summable_cos ht k).hasSum
  have h := ((hasSum_ite_eq (0 : Site d) (1-p)).add (average_hasSum hd ht k)).sub hf
  rw [show 1 - p - (1 - s k) * f d p k = 1 - p + s k * f d p k - f d p k by ring]
  refine h.congr_fun fun x => ?_
  rw [loss, sub_mul, add_mul]
  by_cases hx : x = 0
  · subst x
    simp [phase]
  · simp [hx]

theorem loss_mass (hd : 2 ≤ d) (ht : Summable (realKernel d p)) :
    HasSum (loss d p) (1-p) := by
  have hs : s (0 : Fin d → ℝ) = 1 := by
    have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [s, hn]
  simpa [hs, phase] using loss_hasSum hd ht (0 : Fin d → ℝ)

def signedLoss (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ :=
  ∑' x, loss d p x * Real.cos (phase k x)

theorem start_identity (hd : 2 ≤ d) (k : Fin d → ℝ) :
    (1 - s k) * f d (pI d hd) k = 1 - (pI d hd : ℝ) - signedLoss d (pI d hd) k := by
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  rw [signedLoss, (loss_hasSum hd ht k).tsum_eq, sub_sub_cancel]

/-- Exact scale of the two-sided absolute loss estimate. -/
theorem loss_abs_mass (hd : 2 ≤ d) :
    ∑' x, |loss d (pI d hd) x| = 1 - (pI d hd : ℝ) := by
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  exact (tsum_congr (fun x => abs_of_nonneg (loss_nonneg hd x))).trans (loss_mass hd ht).tsum_eq

theorem start_absolute (hd : 2 ≤ d) (k : Fin d → ℝ) :
    (1 - s k) * f d (pI d hd) k ≤ 2 * (1 - (pI d hd : ℝ)) := by
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  have h := hasSum_le (fun x => mul_le_mul_of_nonneg_left
    (Real.neg_one_le_cos (phase k x)) (loss_nonneg hd x))
    ((loss_mass hd ht).mul_right (-1)) (loss_hasSum hd ht k)
  linarith only [h]

/-- A susceptibility bound suffices at the small frequencies. -/
theorem start_low (hd : 2 ≤ d) (k : Fin d → ℝ)
    (h : (1 - s k) * susceptibility d (pI d hd) ≤ 1.30) :
    (1 - s k) * f d (pI d hd) k ≤ 1.30 := by
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  have hs : 0 ≤ 1 - s k := sub_nonneg.mpr ((le_abs_self _).trans (abs_s_le_one k))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_f_le ht k)) hs).trans h

/-- Only the frequencies not covered by the susceptibility require a signed estimate. -/
theorem start_iff (hd : 2 ≤ d) : error d (pI d hd) ≤ 0 ↔
    ∀ k : Fin d → ℝ, 1.30 < (1 - s k) * susceptibility d (pI d hd) →
      -(0.30 + (pI d hd : ℝ)) ≤ signedLoss d (pI d hd) k := by
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  constructor
  · intro h k _
    have hk := (le_error ht k).trans h
    rw [start_identity] at hk
    linarith only [hk]
  · intro h
    refine ciSup_le fun k => sub_nonpos.mpr ?_
    rcases le_or_gt ((1 - s k) * susceptibility d (pI d hd)) 1.30 with hk | hk
    · exact start_low hd k hk
    · rw [start_identity]
      linarith only [h k hk]

theorem nine_low (k : Fin 9 → ℝ) (hk : 1 - s k ≤ 13/55270) :
    (1 - s k) * f 9 (1/17) k ≤ 1.30 := by
  have hd : 2 ≤ 9 := by decide
  have h := StartStrict.susceptibility_le hd (pI_mul hd)
  have hv : (pI 9 hd : ℝ) = 1/17 := by norm_num [pI_val]
  rw [← hv]
  apply start_low hd
  have hn := sub_nonneg.mpr ((le_abs_self _).trans (abs_s_le_one k))
  refine (mul_le_mul_of_nonneg_left h hn).trans ?_
  rw [hv]
  linarith only [hk]

theorem ten_low (k : Fin 10 → ℝ) (hk : 1 - s k ≤ 13/76210) :
    (1 - s k) * f 10 (1/19) k ≤ 1.30 := by
  have hd : 2 ≤ 10 := by decide
  have h := StartStrict.susceptibility_le hd (pI_mul hd)
  have hv : (pI 10 hd : ℝ) = 1/19 := by norm_num [pI_val]
  rw [← hv]
  apply start_low hd
  have hn := sub_nonneg.mpr ((le_abs_self _).trans (abs_s_le_one k))
  refine (mul_le_mul_of_nonneg_left h hn).trans ?_
  rw [hv]
  linarith only [hk]

/-- Every finite truncation gives an upper bound, since the neglected terms
carry the nonnegative factor `1 + cos`. -/
def cap (d : ℕ) (p : ℝ) (F : Finset (Site d)) (k : Fin d → ℝ) : ℝ :=
  2 * (1-p) - ∑ x ∈ F, loss d p x * (1 + Real.cos (phase k x))

theorem cap_bounds (hd : 2 ≤ d) (F : Finset (Site d)) (k : Fin d → ℝ) :
    (1 - s k) * f d (pI d hd) k ≤ cap d (pI d hd) F k ∧
    cap d (pI d hd) F k ≤ (1 - s k) * f d (pI d hd) k +
      2 * ((1 - (pI d hd : ℝ)) - ∑ x ∈ F, loss d (pI d hd) x) := by
  let p : ℝ := pI d hd
  have ht : Summable (realKernel d p) := StartStrict.summable hd
  have hm := loss_mass hd ht
  have hc := loss_hasSum hd ht k
  have ha := (hm.add hc).summable.sum_le_tsum F (fun x _ => by
    rw [add_comm]
    simpa only [mul_neg_one, neg_le_iff_add_nonneg] using
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (phase k x)) (loss_nonneg hd x))
  have hb := (hm.sub hc).summable.sum_le_tsum F (fun x _ =>
    sub_nonneg.mpr (mul_le_of_le_one_right (loss_nonneg hd x) (Real.cos_le_one _)))
  rw [(hm.add hc).tsum_eq, Finset.sum_add_distrib] at ha
  rw [(hm.sub hc).tsum_eq, Finset.sum_sub_distrib] at hb
  simp only [cap, mul_add, mul_one, Finset.sum_add_distrib]
  dsimp only [p] at ha hb
  constructor <;> linarith only [ha, hb]

/-- A single finite set works for every frequency if and only if the bootstrap
inequality holds with strict slack. The entries of `loss` still involve the
infinite-volume kernel, so using this test requires enclosures for those entries. -/
theorem strict_start_iff_finite (hd : 2 ≤ d) :
    error d (pI d hd) < 0 ↔ ∃ F : Finset (Site d), ∃ b : ℝ, b < 1.30 ∧
      ∀ k : Fin d → ℝ, cap d (pI d hd) F k ≤ b := by
  let p : ℝ := pI d hd
  have ht : Summable (realKernel d p) := StartStrict.summable hd
  constructor
  · intro h
    have hm : Tendsto (fun F : Finset (Site d) => ∑ x ∈ F, loss d p x) atTop (𝓝 (1-p)) :=
      loss_mass hd ht
    obtain ⟨F, hF⟩ := (hm.eventually_const_lt
      (show 1-p + error d p / 2 < 1-p by
        have hh : error d p < 0 := h
        linarith only [hh])).exists
    refine ⟨F, 1.30 + error d p + 2 * ((1-p) - ∑ x ∈ F, loss d p x), ?_, ?_⟩
    · linarith only [hF]
    · intro k
      refine (cap_bounds hd F k).2.trans (add_le_add_left ?_ _)
      exact sub_le_iff_le_add'.mp (le_error ht k)
  · rintro ⟨F, b, hb, hF⟩
    refine lt_of_le_of_lt (b := b - 1.30) (ciSup_le fun k => ?_) (sub_neg.mpr hb)
    exact sub_le_sub ((cap_bounds hd F k).1.trans (hF k)) le_rfl

/-- Subtract a multiple of the true two-point function from the loss before
taking absolute values. Summability does not require a tail hypothesis. -/
def residual (d : ℕ) (p a : ℝ) (x : Site d) := loss d p x - a * realKernel d p x

theorem residual_summable (hd : 2 ≤ d) (a : ℝ) :
    Summable (fun x => |residual d (pI d hd) a x|) := by
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  exact ((loss_mass hd ht).summable.sub (ht.mul_left a)).abs

theorem residual_bound (hd : 2 ≤ d) (a : ℝ) (k : Fin d → ℝ) :
    (1 - s k + a) * f d (pI d hd) k ≤
      1 - (pI d hd : ℝ) + ∑' x, |residual d (pI d hd) a x| := by
  let p : ℝ := pI d hd
  have ht : Summable (realKernel d p) := StartStrict.summable hd
  have hf : HasSum (fun x => realKernel d p x * Real.cos (phase k x)) (f d p k) :=
    (summable_cos ht k).hasSum
  have h := (loss_hasSum hd ht k).sub (hf.mul_left a)
  have hle := hasSum_le (hf := (residual_summable hd a).hasSum.neg) (hg := h) (fun x => by
    change -|residual d p a x| ≤ loss d p x * Real.cos (phase k x) -
      a * (realKernel d p x * Real.cos (phase k x))
    rw [← mul_assoc, ← sub_mul]
    apply neg_le_of_abs_le
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  dsimp only [p] at hle
  linarith only [hle]

/-- A sufficient spatial test. The extra `0.65 * a` uses `1 - s ≤ 2`.
No bound on this centred norm is assumed in the first-step identity. -/
theorem start_of_residual (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑' x, |residual d (pI d hd) a x| ≤ 0.30 + (pI d hd : ℝ) + 0.65 * a) :
    error d (pI d hd) ≤ 0 := by
  refine ciSup_le fun k => sub_nonpos.mpr ?_
  have ht : Summable (realKernel d (pI d hd)) := StartStrict.summable hd
  have hf : 0 ≤ f d (pI d hd) k := KernelFourier.tsum_cos_nonneg ht k
  by_contra! hbad
  have hlarge : 0.65 < f d (pI d hd) k := by
    have hs := (le_abs_self _).trans (abs_one_sub_s_le k)
    linarith only [hbad, mul_le_mul_of_nonneg_right hs hf]
  linarith only [residual_bound hd a k, h, mul_le_mul_of_nonneg_left hlarge.le ha, hbad]

/-! ### Limitation of the scalar information alone

For any prescribed susceptibility `χ ≥ c`, put `r = (χ-c)/(χ+c)`.
The scalar loss `c*(1-r)*z/(1-r*z^2)` is a geometric mixture of odd walk
powers when `z` is the walk symbol. The following algebraic obstruction only
concerns the listed scalar conditions. It does not assert that the example
is a percolation transform or has the required return coefficient at zero. -/

theorem scalar_obstruction {c χ : ℝ} (hc : 0.65 < c) (hχ : c ≤ χ) :
    ∃ F L : ℝ → ℝ, F 1 = χ ∧ L 1 = c ∧
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ F z ∧ F z ≤ χ ∧ |L z| ≤ c ∧ (1-z)*F z = c-L z) ∧
      1.30 < (1-(-1 : ℝ))*F (-1) := by
  let r := (χ - c) / (χ + c)
  have hc0 : 0 < c := by linarith
  have hχ0 : 0 < χ := hc0.trans_le hχ
  have hsum : 0 < χ + c := by positivity
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hχ) hsum.le
  have hr : r < 1 := (div_lt_iff₀ hsum).mpr (by linarith)
  have hid : r * (χ+c) = χ-c := div_mul_cancel₀ _ hsum.ne'
  let F := fun z : ℝ => c*(1+r*z)/(1-r*z^2)
  let L := fun z : ℝ => c*(1-r)*z/(1-r*z^2)
  have h1 : 0 < 1-r := sub_pos.mpr hr
  have hF : F 1 = χ := by
    simp only [F, one_pow, mul_one]
    apply (div_eq_iff h1.ne').mpr
    linarith only [hid]
  refine ⟨F, L, hF, ?_, ?_, ?_⟩
  · simp only [L, one_pow, mul_one]
    exact (div_eq_iff h1.ne').mpr rfl
  · intro z hz
    obtain ⟨hzl, hzu⟩ := abs_le.mp hz
    have hz2 : z^2 ≤ 1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hz2 hr0
    have hden : 1-r ≤ 1-r*z^2 := by linarith only [hm]
    have hd := h1.trans_le hden
    refine ⟨div_nonneg (mul_nonneg hc0.le ?_) hd.le, ?_, ?_, ?_⟩
    · nlinarith only [hr, hr0, hzl]
    · apply (div_le_iff₀ hd).mpr
      calc
        c*(1+r*z) ≤ c*(1+r) := mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_of_le_one_right hr0 hzu) _) hc0.le
        _ = χ*(1-r) := by linarith only [hid]
        _ ≤ χ*(1-r*z^2) := mul_le_mul_of_nonneg_left hden hχ0.le
    · rw [show L z = _ from rfl, abs_div, abs_of_pos hd, abs_mul,
        abs_of_pos (mul_pos hc0 h1), div_le_iff₀ hd]
      exact (mul_le_of_le_one_right (mul_pos hc0 h1).le hz).trans
        (mul_le_mul_of_nonneg_left hden hc0.le)
    · unfold F L
      rw [← mul_div_assoc, eq_sub_iff_add_eq, ← add_div, div_eq_iff hd.ne']
      ring
  · have he : F (-1) = c := by
      unfold F
      rw [neg_one_sq, mul_one, div_eq_iff h1.ne']
      ring
    rw [he]
    linarith only [hc]

end PercolationIR.FourierStart
