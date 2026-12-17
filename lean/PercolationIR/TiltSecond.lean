import PercolationIR.SeedGraphTree
import PercolationIR.SeedSymmetry
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Second moments of finite observations of the full lattice cluster

Only the set of vertices counted is truncated. All connections and the volume
threshold use the full lattice in a single Bernoulli configuration.
-/
noncomputable section
open MeasureTheory
open scoped Classical
namespace PercolationIR.TiltSecond
open BoxExhaustion BernoulliCluster KernelLimit LatticeApplication SeedGraphTree SeedSymmetry

variable {d : ℕ}

/-- Sum the three-terminal inequality over a rectangle of observed sites. -/
theorem sum_joint_le (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (hs : Summable (realKernel d p)) (S T : Finset (Site d)) :
    ∑ x ∈ S, ∑ y ∈ T, (μ d p).real {ω | x ∈ cluster d ω 0 ∧ y ∈ cluster d ω 0} ≤
      susceptibility d p ^ 3 := by
  let τ := fullTau (lattice d) p
  let χ := susceptibility d p
  have hr (z : Site d) : Summable (τ z) := (full_sum p hs z).1
  have he (z : Site d) : ∑' x, τ z x = χ := (full_sum p hs z).2
  have hn (x z : Site d) : 0 ≤ τ x z := measureReal_nonneg
  have hχ : 0 ≤ χ := (tsum_nonneg (hn 0)).trans_eq (he 0)
  let f (x z : Site d) := τ 0 z * τ x z
  have hf (x : Site d) (_ : x ∈ S) : Summable (f x) :=
    summable_pair (lattice d) p 0 x (hr 0)
  have hcol (z : Site d) : ∑ x ∈ S, τ x z ≤ χ := by
    have hc : ∑ x ∈ S, τ x z = ∑ x ∈ S, τ z x :=
      Finset.sum_congr rfl fun x _ => fullTau_comm _ _ _ _
    rw [hc]
    exact ((hr z).sum_le_tsum S (fun x _ => hn z x)).trans_eq (he z)
  have hpair : (∑ x ∈ S, ∑' z, f x z) ≤ χ * χ := by
    rw [← Summable.tsum_finsetSum hf]
    calc
      _ ≤ ∑' z, τ 0 z * χ := by
        refine (summable_sum hf).tsum_le_tsum ?_ ((hr 0).mul_right χ)
        intro z
        simp only [f, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcol z) (hn 0 z)
      _ = χ * χ := by rw [tsum_mul_right, he]
  calc
    _ ≤ ∑ x ∈ S, χ * ∑' z, f x z := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h := tsum_joint_le (lattice d) p hp hr (fun z => (he z).le) 0 x
      refine le_trans ?_ h
      have hj := summable_joint (lattice d) p 0 x (hr 0)
      refine le_trans ?_ (hj.sum_le_tsum T (fun _ _ => measureReal_nonneg))
      refine Finset.sum_le_sum fun y _ => ?_
      rw [joint_eq_rooted]
      exact le_rfl
    _ = χ * (∑ x ∈ S, ∑' z, f x z) := (Finset.mul_sum _ _ _).symm
    _ ≤ χ * (χ * χ) := mul_le_mul_of_nonneg_left hpair hχ
    _ = susceptibility d p ^ 3 := by change χ * (χ * χ) = χ ^ 3; ring

/-- The square truncation, including diagonal pairs. -/
theorem sum_joint_square_le (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (hs : Summable (realKernel d p)) (S : Finset (Site d)) :
    ∑ x ∈ S, ∑ y ∈ S, (μ d p).real {ω | x ∈ cluster d ω 0 ∧ y ∈ cluster d ω 0} ≤
      susceptibility d p ^ 3 := sum_joint_le p hp hs S S

/-- Real-valued count of the sites in `S` hit by the root cluster. -/
def N (S : Finset (Site d)) (ω : Ω d) : ℝ :=
  ∑ x ∈ S, {η | x ∈ cluster d η 0}.indicator (1 : Ω d → ℝ) ω

theorem N_eq_card (S : Finset (Site d)) (ω : Ω d) :
    N S ω = ((S.filter fun x => x ∈ cluster d ω 0).card : ℝ) := by
  simp [N, Set.indicator]

theorem integrable_N (p : unitInterval) (S : Finset (Site d)) :
    Integrable (N S) (μ d p) := by
  unfold N
  exact integrable_finsetSum S fun x _ =>
    (integrable_const (1 : ℝ)).indicator (measurable_mem d 0 x)

private def pairInd (x y : Site d) : Ω d → ℝ :=
  {η | x ∈ cluster d η 0 ∧ y ∈ cluster d η 0}.indicator 1

private theorem integrable_pairInd (p : unitInterval) (x y : Site d) :
    Integrable (pairInd x y) (μ d p) :=
  (integrable_const (1 : ℝ)).indicator ((measurable_mem d 0 x).inter (measurable_mem d 0 y))

private theorem N_sq (S : Finset (Site d)) :
    (fun ω => N S ω ^ 2) = (fun ω => ∑ x ∈ S, ∑ y ∈ S, pairInd x y ω) := by
  funext ω
  rw [sq, N, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ cluster d ω 0 <;> simp [pairInd, Set.indicator, hx]

theorem integrable_N_sq (p : unitInterval) (S : Finset (Site d)) :
    Integrable (fun ω => N S ω ^ 2) (μ d p) := by
  rw [N_sq]
  exact integrable_finsetSum S fun x _ =>
    integrable_finsetSum S fun y _ => integrable_pairInd p x y

theorem integral_N_sq_eq (p : unitInterval) (S : Finset (Site d)) :
    (∫ ω, N S ω ^ 2 ∂μ d p) =
      ∑ x ∈ S, ∑ y ∈ S, (μ d p).real {ω | x ∈ cluster d ω 0 ∧ y ∈ cluster d ω 0} := by
  rw [N_sq, integral_finsetSum S (fun x _ =>
    integrable_finsetSum S fun y _ => integrable_pairInd p x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum S (fun y _ => integrable_pairInd p x y)]
  exact Finset.sum_congr rfl fun y _ =>
    integral_indicator_one ((measurable_mem d 0 x).inter (measurable_mem d 0 y))

theorem integral_N_sq_le (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (hs : Summable (realKernel d p)) (S : Finset (Site d)) :
    (∫ ω, N S ω ^ 2 ∂μ d p) ≤ susceptibility d p ^ 3 :=
  (integral_N_sq_eq p S).trans_le (sum_joint_square_le p hp hs S)

/-- Cauchy–Schwarz against an event. Integrate a nonnegative quadratic in
`t` and use its discriminant. This works for null events without division. -/
theorem integral_indicator_sq_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun ω => f ω ^ 2) ν) {A : Set X} (hA : MeasurableSet A) :
    (∫ ω, A.indicator f ω ∂ν) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂ν) * ν.real A := by
  have hq (t : ℝ) : 0 ≤ ν.real A * (t*t) + (-2 * ∫ ω, A.indicator f ω ∂ν) * t +
      ∫ ω, f ω ^ 2 ∂ν := by
    have h1 : Integrable (A.indicator (1 : X → ℝ)) ν := (integrable_const _).indicator hA
    have hnon : 0 ≤ ∫ ω, ((t*t) * A.indicator (1 : X → ℝ) ω +
        (-2*t) * A.indicator f ω + f ω ^ 2) ∂ν := by
      apply integral_nonneg
      intro ω
      simp only [Pi.zero_apply]
      by_cases hw : ω ∈ A
      · simp only [Set.indicator_of_mem hw, Pi.one_apply]
        nlinarith only [sq_nonneg (t - f ω)]
      · simpa only [Set.indicator_of_notMem hw, mul_zero, zero_add] using sq_nonneg (f ω)
    have hi := h1.const_mul (t*t)
    have hj := (hf.indicator hA).const_mul (-2*t)
    have hij : Integrable (fun ω => (t*t) * A.indicator (1 : X → ℝ) ω +
        (-2*t) * A.indicator f ω) ν := hi.add hj
    rw [integral_add hij hf2, integral_add hi hj, integral_const_mul,
      integral_const_mul, integral_indicator_one hA] at hnon
    linarith only [hnon]
  have h := discrim_le_zero hq
  unfold discrim at h
  linarith only [h]

/-- Uniform in the observation set and valid for any measurable event. -/
theorem integral_N_indicator_le (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (hs : Summable (realKernel d p)) (S : Finset (Site d)) {A : Set (Ω d)}
    (hA : MeasurableSet A) :
    (∫ ω, A.indicator (N S) ω ∂μ d p) ≤
      Real.sqrt (susceptibility d p ^ 3 * (μ d p).real A) := by
  apply Real.le_sqrt_of_sq_le
  exact (integral_indicator_sq_le (integrable_N p S) (integrable_N_sq p S) hA).trans
    (mul_le_mul_of_nonneg_right (integral_N_sq_le p hp hs S) measureReal_nonneg)

/-- The threshold uses the extended volume of the full cluster at zero. -/
theorem integral_N_tail_le (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (hs : Summable (realKernel d p)) (S : Finset (Site d)) (k : ℕ) :
    (∫ ω, N S ω * {η | ↑k ≤ (cluster d η 0).encard}.indicator (1 : Ω d → ℝ) ω ∂μ d p) ≤
      Real.sqrt (susceptibility d p ^ 3 * volumeTail d p k) := by
  refine le_trans ?_ (integral_N_indicator_le p hp hs S (measurable_tail d k))
  apply le_of_eq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    by_cases hw : ↑k ≤ (cluster d ω 0).encard <;> simp [Set.indicator, hw]

theorem setIntegral_N_tail_le (p : unitInterval) (hp : (p : ℝ) ≤ 1/2)
    (hs : Summable (realKernel d p)) (S : Finset (Site d)) (k : ℕ) :
    (∫ ω in {η | ↑k ≤ (cluster d η 0).encard}, N S ω ∂μ d p) ≤
      Real.sqrt (susceptibility d p ^ 3 * volumeTail d p k) := by
  rw [← integral_indicator (measurable_tail d k)]
  exact integral_N_indicator_le p hp hs S (measurable_tail d k)

end PercolationIR.TiltSecond
