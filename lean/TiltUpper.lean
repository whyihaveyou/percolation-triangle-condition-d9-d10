import PercolationIR.LatticeSharp

/-! # An upper bound for the critical lattice cluster tail

A finite witness to the tail event bounds its indicator by the full cluster
count, including on infinite clusters. At distance `t = 1 / √k` below the
critical parameter, both terms of the tilt comparison are controlled by
`t ^ 2` times the subcritical susceptibility.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace PercolationIR.TiltUpper
open BoxExhaustion BernoulliCluster KernelLimit LatticeApplication

variable {d : ℕ} {p : unitInterval}

/-- Markov's inequality for the full lattice cluster, allowing infinite expectation. -/
theorem mul_tail_measure_le_expectedVolume (d : ℕ) (p : unitInterval) (k : ℕ) :
    (k : ℝ≥0∞) * μ d p {ω | ↑k ≤ (cluster d ω 0).encard} ≤ expectedVolume d p := by
  rw [← lintegral_indicator_const (measurable_tail d k), expectedVolume]
  refine lintegral_mono (Set.indicator_le fun ω hω => ?_)
  rw [tail_eq_iUnion, Set.mem_iUnion] at hω
  obtain ⟨⟨S, hS⟩, hmem⟩ := hω
  refine le_trans ?_ (ENNReal.sum_le_tsum S)
  calc
    (k : ℝ≥0∞) = ∑ _x ∈ S, (1 : ℝ≥0∞) := by simp [hS]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hxω : ω ∈ {η | x ∈ cluster d η 0} := Set.mem_iInter.mp hmem ⟨x, hx⟩
      rw [Set.indicator_of_mem hxω]
      exact le_rfl

/-- Tonelli and summability identify the extended first moment with the real series. -/
theorem ofReal_susceptibility_eq (hs : Summable (realKernel d p)) :
    ENNReal.ofReal (susceptibility d p) = expectedVolume d p := by
  rw [susceptibility, ENNReal.ofReal_tsum_of_nonneg (realKernel_nonneg d p) hs,
    expectedVolume_eq, realKernel_eq]
  exact tsum_congr fun x => ofReal_measureReal (measure_ne_top _ _)

theorem mul_volumeTail_le_susceptibility (hs : Summable (realKernel d p)) (k : ℕ) :
    (k : ℝ) * volumeTail d p k ≤ susceptibility d p := by
  have hχ : 0 ≤ susceptibility d p := tsum_nonneg (realKernel_nonneg d p)
  rw [← ENNReal.ofReal_le_ofReal_iff hχ, ofReal_susceptibility_eq hs,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    volumeTail, volumeTailAt, ofReal_measureReal]
  exact mul_tail_measure_le_expectedVolume d p k

/-- Apply the tilt estimate at `q = pc` and `p = pc - 1 / √k`. Only the upper
half of the comparison for the susceptibility is needed. The constant also
covers every positive threshold outside the near-critical window. -/
theorem critical_volumeTail_upper (hc0 : 0 < (critical d : ℝ)) (hc1 : (critical d : ℝ) < 1)
    (hχ : TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => susceptibility d ((critical d : ℝ) - t))
      (fun t => 1 / t))
    (hT : ∀ p q : unitInterval, 0 < (p : ℝ) → (p : ℝ) < (critical d : ℝ) →
      0 < (q : ℝ) → (q : ℝ) < 1 → ∀ k : ℕ,
        volumeTail d q k ≤ 2 * volumeTail d p k +
          2 * (((q : ℝ) - (p : ℝ)) ^ 2 / ((q : ℝ) * (1 - (q : ℝ)))) *
            ((2 * d : ℕ) : ℝ) * susceptibility d p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → volumeTail d (critical d) k ≤ C * (Real.sqrt k)⁻¹ := by
  obtain ⟨_, B, _, hB, hcomp⟩ := hχ
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (critical d : ℝ) ∧
      susceptibility d ((critical d : ℝ) - t) ≤ B * (1 / t) := by
    filter_upwards [Ioo_mem_nhdsGT hc0, hcomp] with t ht h using ⟨ht.2, h.2⟩
  obtain ⟨δ, hδ, hnear⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hsmall
  let u := (critical d : ℝ) * (1 - (critical d : ℝ))
  have hu : 0 < u := mul_pos hc0 (sub_pos.mpr hc1)
  let A : ℝ := 2 + 2 * ((2 * d : ℕ) : ℝ) / u
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max (A * B) δ⁻¹, lt_max_of_lt_left (mul_pos hA hB), ?_⟩
  intro k hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 < t := by unfold t; positivity
  by_cases h : δ ≤ t
  · have hprob : volumeTail d (critical d) k ≤ 1 := measureReal_le_one
    exact hprob.trans (((one_le_inv_mul₀ hδ).mpr h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le))
  obtain ⟨htc, hχp⟩ := hnear (show t ∈ Set.Ioo 0 δ from ⟨ht, lt_of_not_ge h⟩)
  have hp0 := sub_pos.mpr htc
  have hpc := sub_lt_self (critical d : ℝ) ht
  let p : unitInterval := ⟨(critical d : ℝ) - t, hp0.le, (hpc.trans hc1).le⟩
  have hs : Summable (realKernel d p) := LatticeSharp.real_summable hp0.le hpc
  have htail : volumeTail d p k ≤ t ^ 2 * susceptibility d p := by
    have htk : t ^ 2 * (k : ℝ) = 1 := by
      unfold t
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg k), inv_mul_cancel₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (mul_volumeTail_le_susceptibility hs k) (sq_nonneg t)
    rwa [← mul_assoc, htk, one_mul] at hm
  have hscaled : t ^ 2 * susceptibility d p ≤ B * t := by
    refine (mul_le_mul_of_nonneg_left hχp (sq_nonneg t)).trans_eq ?_
    rw [one_div, sq, mul_mul_mul_comm, mul_inv_cancel₀ ht.ne', mul_one, mul_comm]
  have htilt := hT p (critical d) hp0 hpc hc0 hc1 k
  rw [show (critical d : ℝ) - (p : ℝ) = t from sub_sub_cancel _ _] at htilt
  refine htilt.trans ?_
  calc
    _ ≤ 2 * (t ^ 2 * susceptibility d p) +
        2 * (t ^ 2 / u) * ((2 * d : ℕ) : ℝ) * susceptibility d p :=
      add_le_add (mul_le_mul_of_nonneg_left htail (by norm_num)) le_rfl
    _ = A * (t ^ 2 * susceptibility d p) := by unfold A; ring
    _ ≤ A * (B * t) := mul_le_mul_of_nonneg_left hscaled hA.le
    _ ≤ max (A * B) δ⁻¹ * t := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le

end PercolationIR.TiltUpper
