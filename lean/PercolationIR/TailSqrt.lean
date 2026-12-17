import PercolationIR.TailLaplace

/-!
# From the volume tail to the magnetic exponent

Use the inclusive tail `F n = P(V ≥ n)`, so the weight at `j` multiplies
`F (j+1)`. Only the comparison at infinity is required. The cut at `⌈1/h⌉`
leaves a geometric remainder bounded by the tail at the cut.
-/

open Filter Topology
noncomputable section
namespace PercolationIR

/-- Geometric tail transform for the inclusive volume tail. -/
def geometricTailMean (F : ℕ → ℝ) (h : ℝ) : ℝ :=
  (1 - Real.exp (-h)) * ∑' j : ℕ, Real.exp (-h) ^ j * F (j + 1)

private theorem inv_sqrt_step (j : ℕ) :
    (Real.sqrt (↑(j + 1) : ℝ))⁻¹ ≤
      2 * (Real.sqrt (↑(j + 1) : ℝ) - Real.sqrt j) := by
  have hp : 0 < Real.sqrt (↑(j + 1) : ℝ) := by positivity
  apply (inv_le_iff_one_le_mul₀ hp).2
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j + 1))
  have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
  push_cast at hs ⊢
  nlinarith only [hs, ht, sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt j)]

theorem volume_prefix_bound {F : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hu : ∀ᶠ k in atTop, F k ≤ b * (Real.sqrt k)⁻¹) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      (∑ j ∈ Finset.range N, F (j+1)) ≤ B * Real.sqrt N := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hu
  obtain ⟨c, hc⟩ := ((Finset.range k).finite_toSet.image
    (fun i : ℕ => F i * Real.sqrt i)).bddAbove
  let C := max b c
  have hC : 0 < C := hb.trans_le (le_max_left _ _)
  refine ⟨C * 2, by positivity, fun N => ?_⟩
  have hall (j : ℕ) : F (j+1) ≤ C * (Real.sqrt (↑(j+1) : ℝ))⁻¹ := by
    by_cases h : k ≤ j+1
    · exact (hk _ h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · apply (le_mul_inv_iff₀ (by positivity : 0 < Real.sqrt (↑(j+1) : ℝ))).2
      exact le_trans (hc ⟨j+1, Finset.mem_range.mpr (lt_of_not_ge h), rfl⟩) (le_max_right _ _)
  calc
    _ ≤ ∑ j ∈ Finset.range N, C * 2 *
          (Real.sqrt (↑(j+1) : ℝ) - Real.sqrt j) := by
      refine Finset.sum_le_sum fun j _ => (hall j).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inv_sqrt_step j) hC.le
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ => Real.sqrt j)]
      simp

/-- An arbitrary cut. The finite part costs at most `h` per term, and the
remaining geometric weights have total mass at most one. -/
theorem geometricTailMean_cut {F : ℕ → ℝ} (hn : ∀ k, 0 ≤ F k) (hm : Antitone F)
    {h : ℝ} (hh : 0 < h) (N : ℕ) :
    (1 - Real.exp (-(h * N))) * F N ≤ geometricTailMean F h ∧
    geometricTailMean F h ≤ h * (∑ j ∈ Finset.range N, F (j+1)) + F N := by
  let q := Real.exp (-h)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hd := sub_pos.mpr hq1
  have hg := summable_geometric_of_lt_one hq hq1
  let f := fun j : ℕ => q ^ j * F (j+1)
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg (pow_nonneg hq _) (hn _)
  have hs : Summable f := (hg.mul_right (F 0)).of_nonneg_of_le hf
    (fun _ => mul_le_mul_of_nonneg_left (hm (Nat.zero_le _)) (pow_nonneg hq _))
  change _ ≤ (1 - q) * ∑' j, f j ∧ (1 - q) * ∑' j, f j ≤ _
  constructor
  · have hpow : Real.exp (-(h * N)) = q ^ N := by
      rw [show -(h * N) = (N : ℝ) * (-h) by ring, Real.exp_nat_mul]
    rw [hpow, ← mul_neg_geom_sum, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ hd.le
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (hs.sum_le_tsum _ fun j _ => hf j)
    exact mul_le_mul_of_nonneg_left (hm (Finset.mem_range.mp hj)) (pow_nonneg hq _)
  · rw [← hs.sum_add_tsum_nat_add N, mul_add]
    apply add_le_add
    · apply mul_le_mul _ _ (Finset.sum_nonneg fun j _ => hf j) hh.le
      · dsimp [q]
        linarith [Real.one_sub_le_exp_neg h]
      · refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_of_le_one_left (hn _) (pow_le_one₀ hq hq1.le)
    · have ht : (∑' j, f (j+N)) ≤ ∑' j : ℕ, q ^ j * F N := by
        refine ((summable_nat_add_iff N).mpr hs).tsum_le_tsum (fun j => ?_) (hg.mul_right _)
        dsimp [f]
        rw [pow_add]
        exact mul_le_mul (mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq1.le))
          (hm (by omega)) (hn _) (pow_nonneg hq _)
      refine (mul_le_mul_of_nonneg_left ht hd.le).trans_eq ?_
      rw [tsum_mul_right, tsum_geometric_of_lt_one hq hq1, ← mul_assoc,
        mul_inv_cancel₀ hd.ne', one_mul]

/-- The eventual inverse-square-root volume tail suffices for the two-sided
magnetic comparison. The cut `N = ⌈1/h⌉` satisfies `1 ≤ h N ≤ 2` for `0 < h < 1`. -/
theorem geometricTailMean_sqrt {F : ℕ → ℝ}
    (hn : ∀ k, 0 ≤ F k) (hm : Antitone F)
    (ht : TwoSidedAt atTop F (fun k => (Real.sqrt k)⁻¹)) :
    TwoSidedAt (𝓝[>] (0 : ℝ)) (geometricTailMean F) Real.sqrt := by
  obtain ⟨a, b, ha, hb, htail⟩ := ht
  obtain ⟨B, hB, hprefix⟩ := volume_prefix_bound hb (htail.mono fun _ hk => hk.2)
  have hd : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨(1 - Real.exp (-1)) * (a / 2), B * 2 + b, by positivity, by positivity, ?_⟩
  have hcut : Tendsto (fun h : ℝ => ⌈h⁻¹⌉₊) (𝓝[>] 0) atTop :=
    tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [hcut.eventually htail, self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h htailN hh hsmall
  change 0 < h at hh
  let N := ⌈h⁻¹⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (inv_pos.mpr hh)
  have hs : 0 < Real.sqrt N := by positivity
  have hlo : 1 ≤ h * N := (inv_le_iff_one_le_mul₀' hh).mp (Nat.le_ceil _)
  have hhi : h * N ≤ 2 := by
    have hlt := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (inv_pos.mpr hh).le) hh
    rw [mul_add, mul_inv_cancel₀ hh.ne', mul_one] at hlt
    exact hlt.le.trans (by linarith)
  have hslo : 1 ≤ Real.sqrt h * Real.sqrt N := by
    rw [← Real.sqrt_mul hh.le, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlo
  have hshi : Real.sqrt h * Real.sqrt N ≤ 2 := by
    rw [← Real.sqrt_mul hh.le]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hhi.trans (by norm_num)⟩
  obtain ⟨hl, hu⟩ := geometricTailMean_cut hn hm hh N
  constructor
  · rw [mul_assoc]
    have hw : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(h * N)) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hlo)) _
    refine hl.trans' (mul_le_mul hw ?_ (by positivity) (hd.le.trans hw))
    refine le_trans ?_ htailN.1
    apply (le_mul_inv_iff₀ hs).mpr
    calc
      _ = a / 2 * (Real.sqrt h * Real.sqrt N) := by ring
      _ ≤ a / 2 * 2 := mul_le_mul_of_nonneg_left hshi (by positivity)
      _ = a := by ring
  · refine hu.trans ?_
    rw [add_mul]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_left (hprefix N) hh.le).trans ?_
      calc
        _ = B * (Real.sqrt h * Real.sqrt N) * Real.sqrt h := by
          rw [show B * (Real.sqrt h * Real.sqrt N) * Real.sqrt h =
            (Real.sqrt h * Real.sqrt h) * (B * Real.sqrt N) by ring, Real.mul_self_sqrt hh.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshi hB.le)
          (Real.sqrt_nonneg _)
    · exact htailN.2.trans (mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ hs).mpr hslo) hb.le)

/-- Transport the comparison along a positive-field layer-cake identity. -/
theorem sqrt_of_geometric_tail_identity {F : ℕ → ℝ} {M : ℝ → ℝ}
    (hn : ∀ k, 0 ≤ F k) (hm : Antitone F)
    (ht : TwoSidedAt atTop F (fun k => (Real.sqrt k)⁻¹))
    (hid : ∀ h, 0 < h → M h = geometricTailMean F h) :
    TwoSidedAt (𝓝[>] (0 : ℝ)) M Real.sqrt := by
  obtain ⟨a, b, ha, hb, hcmp⟩ := geometricTailMean_sqrt hn hm ht
  refine ⟨a, b, ha, hb, ?_⟩
  filter_upwards [hcmp, self_mem_nhdsWithin] with h hc hh
  rw [hid h hh]
  exact hc

/-- The magnetic exponent follows from the tail and the identity alone. -/
theorem magnetic_delta_two_of_geometric_tail_identity {F : ℕ → ℝ} {M : ℝ → ℝ}
    (hn : ∀ k, 0 ≤ F k) (hm : Antitone F)
    (ht : TwoSidedAt atTop F (fun k => (Real.sqrt k)⁻¹))
    (hid : ∀ h, 0 < h → M h = geometricTailMean F h) : MagneticDeltaTwo M := by
  obtain ⟨a, b, ha, hb, hcmp⟩ := sqrt_of_geometric_tail_identity hn hm ht hid
  exact magnetic_delta_two_of_sqrt_comparison ha hb hcmp

end PercolationIR
