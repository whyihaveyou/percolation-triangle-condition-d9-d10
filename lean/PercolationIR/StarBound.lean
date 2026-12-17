import PercolationIR.FirstEdgeKernel

/-! Conditioning on all the edges outside the star improves the coefficient
in the first-edge bound. The scalar lemma below applies also at p=0 and p=1.
The last two results isolate the precise probability input needed at each p. -/
open Filter Topology MeasureTheory Set
noncomputable section
namespace PercolationIR

/-- With k+1 available neighbours the first costs p, each subsequent one
costs at most p(1-p). -/
theorem star_union_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    1-(1-p)^(k+1) ≤ ((k:ℝ)+1)*p - (k:ℝ)*p^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1-p)^k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self (1:ℝ) hp)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.mpr hp') hp)
    rw [pow_succ (1-p) (k+1), pow_succ (1-p) k, Nat.cast_succ]
    rw [pow_succ] at ih
    linarith only [h2, ih]

/-- Star comparison for the conditional probability given k available
neighbours out of n. This includes k=0. -/
theorem star_scalar {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : ℕ) :
    (1+((n:ℝ)-1)*p^2)*(1-(1-p)^k) ≤
    p*((k:ℝ)+p*((n:ℝ)-(k:ℝ))*(1-(1-p)^k)) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.cast_succ]
    have h0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg p))
      (pow_nonneg (sub_nonneg.mpr hp') (k+1))
    linarith only [h0, star_union_bound hp hp' k]

def starCoeff (n p : ℝ) := n * p / (1+(n-1)*p^2)

theorem star_coeff_mono {n p r : ℝ} (hn : 1 ≤ n) (hp : 0 ≤ p) (hr : p ≤ r)
    (hsmall : (n-1)*r^2 ≤ 1) : starCoeff n p ≤ starCoeff n r := by
  have h := sub_nonneg.mpr hn
  have h0 := hp.trans hr
  have h1 : 0 < 1+(n-1)*p^2 := by positivity
  have h2 : 0 < 1+(n-1)*r^2 := by positivity
  have h3 : (n-1)*(p*r) ≤ 1 := by
    rw [sq] at hsmall
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr h0) h).trans hsmall
  unfold starCoeff
  apply (div_le_div_iff₀ h1 h2).mpr
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr hr))
    (sub_nonneg.mpr h3)]

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D : Finset G}
  {χ E : ℝ → ℝ} {pc s P n u₀ m u cap bound : ℝ} {τ : ℝ → G → ℝ} {τc : G → ℝ}

/-- The strengthened first-edge comparison. It suffices to have this for
subcritical parameters after the bootstrap has reached s. -/
def StarInput (τ : ℝ → G → ℝ) (D : Finset G) (pc s n : ℝ) : Prop :=
  ∀ p, s ≤ p → p < pc → ∀ x, x ≠ 0 →
    (1+(n-1)*p^2)*τ p (-x) ≤ p * ∑ e ∈ D, τ p (e-x)

theorem critical_triangle_of_star (w : PrefixWindow χ E τ τc D pc s P n m u)
    (r : Result χ pc s P n u₀ cap) (star : StarInput τ D pc s n)
    (hs : 0 ≤ s) (hn : 1 ≤ n) (hstart : starCoeff n s = 1)
    (hend : (n-1)*cap^2 ≤ 1) (ht : starCoeff n cap * (u/3) ≤ 1)
    (hb : 0 ≤ u + (1-s)*m - s^2)
    (hr : 1 + starCoeff n cap * (u + (1-s)*m - s^2) ≤ bound) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ bound := by
  have near : ∀ᶠ p in 𝓝[<] pc, s ≤ p ∧ p ≤ cap ∧ ∃ v, p ≤ v ∧
      FirstEdgeKernel (τ p) D (p/(1+(n-1)*p^2)) v m u := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds w.subcritical).filter_mono nhdsWithin_le_nhds] with p hpc hsp
    have hc : p < pc := hpc
    have hp : p ∈ Icc s P := ⟨hsp.le, (hc.trans r.2.1).le⟩
    have good := propagate hsp.le (w.continuous p hp hc) w.start
      (fun q hq => w.improve q ⟨hq.1, hq.2.trans hp.2⟩ (hq.2.trans_lt hc))
    obtain ⟨v,hv,h⟩ := w.kernel p hp hc good.le
    refine ⟨hp.1, (hc.trans r.1).le, v, hv, { h with first := ?_ }⟩
    intro x hx
    have h1 := sub_nonneg.mpr hn
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' (by positivity : 0 < 1+(n-1)*p^2)).mpr (star p hp.1 hc x hx)
  refine critical_triangle ?_ w.leftLimit ?_
  · filter_upwards [near] with p hp
    obtain ⟨_,_,_,_,h⟩ := hp
    exact h.nonneg
  · filter_upwards [near] with p hp F
    obtain ⟨hl,hh,v,hv,h⟩ := hp
    have hp0 := hs.trans hl
    have h1 := sub_nonneg.mpr hn
    have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hh 2) h1).trans hend
    have heq : (D.card:ℝ)*(p/(1+(n-1)*p^2)) = starCoeff n p := by
      rw [w.degree, starCoeff, mul_div_assoc]
    have hlo : 1 ≤ (D.card:ℝ)*(p/(1+(n-1)*p^2)) := by
      rw [heq, ← hstart]
      exact star_coeff_mono hn hs hl h2
    have hhi := heq.le.trans (star_coeff_mono hn hp0 hh hend)
    simpa only [one_mul] using
      (first_edge_kernel_sum h (by positivity) hs (hl.trans hv) (by norm_num) hlo hhi ht
        (by simpa only [one_mul] using hb) F).trans (by simpa only [one_mul] using hr : _ ≤ bound)

variable {Ω : Type*} [MeasurableSpace Ω] [Countable G] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → G → Set G} {θ : ℝ → ℝ} {F : ℕ → ℝ}

theorem nine_mean_field_from_star
    (w : PrefixWindow χ E τ τc D pc (1/17) (3/50) 18 0.02838761 0.365189)
    (star : StarInput τ D pc (1/17) 18)
    (cav : CavityInput (χ (1/17)) 18 (1/17) 1.067746086381 1.067746086382 1.239873031021)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    ApplicationResult χ θ F μ K τc pc (1/17) (3/50) 18 0.36520 0.0599852 1.39525 := by
  have r := nine (window_input_of_prefix w (by norm_num)) cav
  have tri := critical_triangle_of_star (bound := 1.39525) w r star (by norm_num)
    (by norm_num) (by norm_num [starCoeff]) (by norm_num) (by norm_num [starCoeff])
    (by norm_num) (by norm_num [starCoeff])
  exact ⟨r, tri, triangle_to_magnetic_mean_field tri.1 pub law hmeas⟩

theorem ten_mean_field_from_star
    (w : PrefixWindow χ E τ τc D pc (1/19) 0.053978375397 20 0.02092135 0.283037)
    (star : StarInput τ D pc (1/19) 20)
    (cav : CavityInput (χ (1/19)) 20 (1/19) 1.05954374 1.05954375 1.20560749)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    ApplicationResult χ θ F μ K τc pc (1/19) 0.053978375397 20 0.285 0.053325 1.30364 := by
  have r := ten (window_input_of_prefix w (by norm_num)) cav
  have tri := critical_triangle_of_star (bound := 1.30364) w r star (by norm_num)
    (by norm_num) (by norm_num [starCoeff]) (by norm_num) (by norm_num [starCoeff])
    (by norm_num) (by norm_num [starCoeff])
  exact ⟨r, tri, triangle_to_magnetic_mean_field tri.1 pub law hmeas⟩

end PercolationIR
