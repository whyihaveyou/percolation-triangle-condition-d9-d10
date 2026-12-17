import PercolationIR.LatticeSharp
import PercolationIR.Consequences

/-! # Density near criticality from a volume-tail comparison

At fixed parameters the volume tails decrease to the infinite-cluster
probability. Comparing the two parameters equidistant from criticality
then gives an upper bound linear in their distance from criticality. -/

noncomputable section
open Filter Topology MeasureTheory
namespace PercolationIR.TiltDensity
open BernoulliCluster LatticeApplication

variable {d : ℕ} {p q : unitInterval}

/-- The limit includes the entire mass of infinite clusters. -/
theorem volumeTail_tendsto (d : ℕ) (p : unitInterval) :
    Tendsto (volumeTail d p) atTop (𝓝 (theta d p)) := by
  let E : ℕ → Set (Ω d) := fun k => {ω | ↑k ≤ (cluster d ω 0).encard}
  have hm : Antitone E := fun _ _ h _ hω => (ENat.natCast_le_natCast.mpr h).trans hω
  have he : (⋂ k, E k) = {ω | (cluster d ω 0).Infinite} := by
    ext ω
    simp only [Set.mem_iInter, E, Set.mem_ofPred_eq, ← Set.encard_eq_top_iff,
      ENat.eq_top_iff_forall_ge]
  have ht := tendsto_measure_iInter_atTop (μ := μ d p) (s := E)
    (fun k => (measurable_tail d k).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- Below criticality the root cluster is almost surely finite. -/
theorem volumeTail_tendsto_zero (hp : (p : ℝ) < (critical d : ℝ)) :
    Tendsto (volumeTail d p) atTop (𝓝 0) := by
  have hz := StartSharp.theta_eq_zero_of_le_of_summable le_rfl (LatticeSharp.summable hp)
  rw [← hz]
  exact volumeTail_tendsto d p

/-- A uniform additive error in the tail comparison bounds the density at `q`. -/
theorem theta_le_of_volumeTail (hp : (p : ℝ) < (critical d : ℝ)) {C : ℝ}
    (h : ∀ k, volumeTail d q k ≤ 2 * volumeTail d p k + C) : theta d q ≤ C := by
  have ht := le_of_tendsto_of_tendsto' (volumeTail_tendsto d q)
    (((volumeTail_tendsto_zero hp).const_mul 2).add_const C) h
  simpa only [mul_zero, zero_add] using ht

/-- In dimension zero the site set is finite, so summability at one forces `pc = 1`. -/
private theorem dim_pos (hc : (critical d : ℝ) < 1) : 0 < d := by
  cases d with
  | zero =>
    exact (hc.not_ge (StartSharp.le_critical_of_summable (d := 0) (p := 1)
      (hasSum_fintype _).summable)).elim
  | succ n => exact Nat.succ_pos n

/-- For the symmetric choice of parameters, the quadratic cost times a
susceptibility of order `1 / t` is at most a fixed multiple of `t`. -/
private theorem symmetric_cost_le {c t D b χ : ℝ} (hc : 0 < c) (hc' : c < 1)
    (ht : 0 < t) (ht' : t < (1 - c) / 2) (hD : 0 ≤ D) (hb : 0 < b)
    (hχ : χ ≤ b * (1 / t)) :
    2 * (((c + t) - (c - t)) ^ 2 / ((c + t) * (1 - (c + t)))) * D * χ ≤
      8 * D * b / (c * ((1 - c) / 2)) * t := by
  have hgap := half_pos (sub_pos.mpr hc')
  have hden : c * ((1 - c) / 2) ≤ (c + t) * (1 - (c + t)) :=
    mul_le_mul (le_add_of_nonneg_right ht.le) (by linarith only [ht']) hgap.le (add_pos hc ht).le
  have hpos := (mul_pos hc hgap).trans_le hden
  calc
    _ ≤ 2 * (((c + t) - (c - t)) ^ 2 / ((c + t) * (1 - (c + t)))) * D * (b * (1 / t)) :=
      mul_le_mul_of_nonneg_left hχ (by positivity)
    _ ≤ 2 * (((c + t) - (c - t)) ^ 2 / (c * ((1 - c) / 2))) * D * (b * (1 / t)) := by
      gcongr 2 * ?_ * D * (b * (1 / t))
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hc hgap) hden
    _ = _ := by
      rw [show b * (1 / t) = b / t by ring]
      field_simp
      ring

/-- Sharpness gives the lower bound. The upper bound uses the tail comparison
only at a strictly positive subcritical parameter `pc - t`. -/
theorem density
    (hT : ∀ p q : unitInterval, 0 < (p : ℝ) → (p : ℝ) < (critical d : ℝ) →
      0 < (q : ℝ) → (q : ℝ) < 1 → ∀ k : ℕ, volumeTail d q k ≤ 2 * volumeTail d p k +
        2 * (((q : ℝ) - (p : ℝ)) ^ 2 / ((q : ℝ) * (1 - (q : ℝ)))) *
          ((2 * d : ℕ) : ℝ) * susceptibility d p)
    (hc0 : 0 < (critical d : ℝ)) (hc1 : (critical d : ℝ) < 1)
    (hχ : TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => susceptibility d ((critical d : ℝ) - t))
      (fun t => 1 / t)) :
    TwoSidedAt (𝓝[>] (0 : ℝ)) (fun t => thetaReal d ((critical d : ℝ) + t)) (fun t => t) := by
  obtain ⟨_, b, _, hb, hbound⟩ := hχ
  have hd := dim_pos hc1
  have hgap := half_pos (sub_pos.mpr hc1)
  refine ⟨1, 8 * ((2 * d : ℕ) : ℝ) * b / ((critical d : ℝ) * ((1 - (critical d : ℝ)) / 2)),
    one_pos, div_pos (by positivity) (mul_pos hc0 hgap), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hc0, Ioo_mem_nhdsGT hgap, hbound] with t ht hs hχt
  have ht0 : 0 < t := ht.1
  have hp0 := sub_pos.mpr ht.2
  have hpc := sub_lt_self (critical d : ℝ) ht0
  have hq0 := add_pos hc0 ht0
  have hq1 : (critical d : ℝ) + t < 1 := by linarith only [hc1, hs.2]
  let p : unitInterval := ⟨_, hp0.le, (hpc.trans hc1).le⟩
  let q : unitInterval := ⟨_, hq0.le, hq1.le⟩
  change 1 * t ≤ thetaReal d (q : ℝ) ∧ thetaReal d (q : ℝ) ≤ _
  rw [thetaReal_coe, one_mul]
  constructor
  · have hcq : critical d < q := show (critical d : ℝ) < (critical d : ℝ) + t from
      lt_add_of_pos_right _ ht0
    refine le_trans ?_ (LatticeSharp.supercritical ⟨0, hd⟩ hcq hq1)
    rw [le_div_iff₀ (mul_pos hq0 (sub_pos.mpr hc1))]
    have hden : (q : ℝ) * (1 - (critical d : ℝ)) ≤ 1 :=
      (mul_le_of_le_one_right hq0.le (sub_le_self 1 hc0.le)).trans hq1.le
    simpa [q] using mul_le_mul_of_nonneg_left hden ht0.le
  · have hu := theta_le_of_volumeTail (d := d) (p := p) (q := q) hpc
      (hT p q hp0 hpc hq0 hq1)
    exact hu.trans (symmetric_cost_le hc0 hc1 ht0 hs.2 (Nat.cast_nonneg _) hb hχt.2)

end PercolationIR.TiltDensity
