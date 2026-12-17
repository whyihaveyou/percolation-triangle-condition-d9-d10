import PercolationIR.SeedMaximum

/-! # Decay and the off-origin maximum of a lattice Green function -/

open Filter Topology
namespace PercolationIR.SeedGreenDecay
open BoxExhaustion SeedMaximum

/-- Square summability gives decay outside finite sets, without a sign assumption. -/
theorem green_decay {d : ℕ} {G : Site d → ℝ} (hG : Summable (fun z => G z ^ 2)) :
    Tendsto G cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    hG.tendsto_cofinite_zero.sqrt

/-- Away from the pole the Green function is bounded by its common value
on the neighbours of the origin. -/
theorem offzero {d : ℕ} {G : Site d → ℝ} {J : ℝ} (i : Fin d) (hJ : 1 ≤ J)
    (hG : Summable (fun z => G z ^ 2)) (he : ∀ e ∈ directions d, G e = J - 1)
    (hwalk : ∀ z, ∑ e ∈ directions d, G (z-e) = (2*d : ℝ)*(G z - if z = 0 then 1 else 0))
    (z : Site d) (hz : z ≠ 0) : G z ≤ J - 1 := by
  by_contra! hbad
  -- Mask the pole for the choice of a maximizer only.
  let f : Site d → ℝ := fun y => if y = 0 then 0 else G y
  have hf (y : Site d) (hy : y ≠ 0) : f y = G y := ite_eq_right hy
  have hlim : Tendsto f cofinite (𝓝 0) := by
    apply (green_decay hG).congr'
    exact (eventually_cofinite_ne 0).mono fun y hy => (hf y hy).symm
  have hpos : 0 < f z := by
    rw [hf z hz]
    exact (sub_nonneg.mpr hJ).trans_lt hbad
  obtain ⟨x, hx, hmax, htop⟩ := exists_positive_max (fun y => y i) hlim hpos
  have hx0 : x ≠ 0 := by
    intro h
    simp [f, h] at hx
  have hlarge : J - 1 < G x := by
    have h := hmax z
    rw [hf z hz, hf x hx0] at h
    exact hbad.trans_le h
  -- Every neighbour of this maximizer avoids the pole.
  have hoff (e : Site d) (h : e ∈ directions d) : x - e ≠ 0 := by
    intro hzero
    exact hlarge.ne' ((congrArg G (sub_eq_zero.mp hzero)).trans (he e h))
  have hle (e : Site d) (h : e ∈ directions d) : G (x - e) ≤ G x := by
    simpa only [hf (x - e) (hoff e h), hf x hx0] using hmax (x - e)
  have hsum : (∑ e ∈ directions d, G (x - e)) = ∑ _e ∈ directions d, G x := by
    rw [hwalk, ite_eq_right hx0, sub_zero, Finset.sum_const, nsmul_eq_mul, card_directions,
      Nat.cast_mul, Nat.cast_ofNat]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  -- The direction `-axis i` advances the i-th coordinate in the walk formula.
  have hi : -axis i ∈ directions d := (mem_directions _).mpr (.inr ⟨i, rfl⟩)
  have heq : f (x - -axis i) = f x := by
    rw [hf _ (hoff _ hi), hf x hx0, hall _ hi]
  have htop' := htop _ heq
  simp [sub_neg_eq_add, axis] at htop'

end PercolationIR.SeedGreenDecay
