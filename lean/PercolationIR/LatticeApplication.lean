import PercolationIR.TiltConsequences
import PercolationIR.LatticeSharp
import PercolationIR.StartStrict
import PercolationIR.WalkCertified

/-! Conditional applications of the quantitative criterion. The infinite
Russo calculation, resampling and deletion loss follow from the product law
and the sharpness theorem for the actual lattice law. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical ENNReal
namespace PercolationIR.LatticeApplication
open BoxExhaustion BernoulliCluster KernelLimit SeedHarmonic
variable {d : ℕ} {E : ℝ → ℝ} {s P n m u : ℝ}

/-- Diagram bounds are only required on the closed bootstrap set. -/
structure AnalyticWindow (d : ℕ) (E : ℝ → ℝ) (s P m u : ℝ) : Prop where
  start : E s ≤ 0
  continuous : ∀ q ∈ Icc s P, q < (critical d : ℝ) → ContinuousOn E (Icc s q)
  improve : ∀ p ∈ Icc s P, p < (critical d : ℝ) → E p ≤ 0 → E p < 0
  pair : ∀ p ∈ Icc s P, p < (critical d : ℝ) → E p ≤ 0 →
    ∀ e ∈ directions d, ∀ S : Finset (Site d), 0 ∉ S → e ∉ S →
      ∑ x ∈ S, realKernel d p x * realKernel d p (e-x) ≤ m
  shifted : ∀ p ∈ Icc s P, p < (critical d : ℝ) → E p ≤ 0 →
    ∀ e ∈ directions d, ∀ F : Finset (Site d × Site d),
      ∑ xy ∈ F, shiftedTriangleTerm (realKernel d p) e xy ≤ u

/-- Sharpness at the two walk radii, independent of the analytic window. -/
theorem nine_sharp : Sharpness 9 (1/17) :=
  LatticeSharp.sharp 0 (by norm_num) (by norm_num) StartStrict.summable_nine

theorem ten_sharp : Sharpness 10 (1/19) :=
  LatticeSharp.sharp 0 (by norm_num) (by norm_num) StartStrict.summable_ten

/-- A strictly higher subcritical parameter supplies uniform domination.
This is a theorem, so there is no deletion field in `AnalyticWindow`. -/
theorem window_deletion (h : Sharpness d s) (i : Fin d) (hs : 0 < s)
    (hP : P ≤ 1/2) (hn : 2*(d:ℝ) = n) (p : ℝ) (hp : p ∈ Icc s P) (hc : p < (critical d : ℝ)) :
    ∃ a loss : ℝ, ∃ e ∈ directions d, HasDerivAt (susceptibility d) a p ∧
    0 ≤ loss ∧ loss ≤ n * susceptibility d p ^ 2 * (∑' xy, shiftedTriangleTerm (realKernel d p) e xy) ∧
    (1-p) * a = n * susceptibility d p ^ 2 - loss := by
  obtain ⟨q,hpq,hq⟩ := exists_between hc
  have hp0 := hs.trans_le hp.1
  have hq1 := hq.trans_le (critical d).property.2
  let r : unitInterval := ⟨p,hp0.le,(hpq.trans hq1).le⟩
  let t : unitInterval := ⟨q,(hp0.trans hpq).le,hq1.le⟩
  rw [← hn]
  exact InfiniteRusso.deletion (p := r) (q := t) i hp0 (hp.2.trans hP) hpq hq1
    (h.finite q ⟨hp.1.trans hpq.le,hq⟩)

theorem prefix_of_lattice (w : AnalyticWindow d E s P m u) (i : Fin d)
    (hs0 : 0 < s) (sh : Sharpness d s) (hP : P ≤ 1/2) (hn : 2*(d:ℝ) = n) : PrefixWindow (susceptibility d) E (realKernel d)
      (realKernel d (critical d)) (directions d) (critical d) s P n m u := by
  have hs := hs0.le
  have hc := hs.trans_lt sh.subcritical
  refine ⟨by simpa only [card_directions,Nat.cast_mul,Nat.cast_ofNat] using hn,
    sh.subcritical, divergence sh hs, w.start, w.continuous, w.improve,
    leftLimit hc (critical d).property.2, ?_, ?_⟩
  · intro p hp hpc hg
    let r : unitInterval := ⟨p, hs.trans hp.1, hpc.le.trans (critical d).property.2⟩
    have hr : realKernel d p = kernel (lattice d) r := realKernel_eq d r
    rw [hr]
    refine ⟨_, neighbour_lower r i, lattice_firstEdgeKernel r i ?_ ?_⟩
    · rw [← hr]
      exact w.pair p hp hpc hg
    · rw [← hr]
      exact w.shifted p hp hpc hg
  · intro p hp hpc
    let r : unitInterval := ⟨p, hs.trans hp.1, hpc.le.trans (critical d).property.2⟩
    refine ⟨?_, window_deletion sh i hs0 hP hn p hp hpc⟩
    have h1 : realKernel d p 0 = 1 := by
      rw [show realKernel d p = kernel (lattice d) r from realKernel_eq d r]
      exact fullTau_self _ _ _
    have hnz : 0 < realKernel d p 0 := by rw [h1]; norm_num
    exact hnz.trans_le ((sh.finite p ⟨hp.1,hpc⟩).le_tsum 0 (fun x _ => realKernel_nonneg d p x))

def Conclusion (d : ℕ) (s P n u cap bound : ℝ) : Prop :=
  ApplicationResult (susceptibility d) (thetaReal d) (volumeTail d (critical d))
    (μ d (critical d)) (cluster d) (realKernel d (critical d)) (critical d) s P n u cap bound

/-- The deleted-root and bypass estimates are derived, not parameters. -/
theorem nine_cavity :
    CavityInput (susceptibility 9 (1/17)) 18 (1/17) 1.067746086381 1.067746086382 1.239873031021 := by
  let r : unitInterval := ⟨1/17, by norm_num, by norm_num⟩
  have hc := SeedHarmonic.cavity (p := r) (a := 0.0590816) 0 (by norm_num [r])
    (by norm_num [r]) (by norm_num [r]) StartStrict.summable_nine (WalkReturn.green 0 WalkCertified.nine)
    (fun _ hl hr => by rw [show 2 * ((9:ℕ):ℝ) = 18 by norm_num]; exact SeedBudget.nine hl hr)
  rw [show 2 * ((9:ℕ):ℝ) = 18 by norm_num] at hc
  exact hc

theorem ten_cavity :
    CavityInput (susceptibility 10 (1/19)) 20 (1/19) 1.05954374 1.05954375 1.20560749 := by
  let r : unitInterval := ⟨1/19, by norm_num, by norm_num⟩
  have hc := SeedHarmonic.cavity (p := r) (a := 0.0528105) 0 (by norm_num [r])
    (by norm_num [r]) (by norm_num [r]) StartStrict.summable_ten (WalkReturn.green 0 WalkCertified.ten)
    (fun _ hl hr => by rw [show 2 * ((10:ℕ):ℝ) = 20 by norm_num]; exact SeedBudget.ten hl hr)
  rw [show 2 * ((10:ℕ):ℝ) = 20 by norm_num] at hc
  exact hc

/-- Numerical starting bounds for the actual infinite lattice. -/
theorem nine_seed : 70.90959 ≤ susceptibility 9 (1/17) := seed_nine nine_cavity

theorem ten_seed : 95.63 ≤ susceptibility 10 (1/19) := seed_ten ten_cavity

/-- The analytic window alone gives the ICM exponent and the
critical triangle bound. No comparison theorem on the tail is needed here. -/
theorem nine_triangle
    (w : AnalyticWindow 9 E (1/17) (3/50) 0.02838761 0.365189) :
    Result (susceptibility 9) (critical 9) (1/17) (3/50) 18 0.36520 0.0599852 ∧
    Summable (triangleTerm (realKernel 9 (critical 9))) ∧
    ∑' xy, triangleTerm (realKernel 9 (critical 9)) xy ≤ 1.39525 := by
  have h := prefix_of_lattice (n := 18) w 0 (by norm_num) nine_sharp (by norm_num) (by norm_num)
  have r := nine (window_input_of_prefix h (by norm_num)) nine_cavity
  have star := star_input_of_kernel lattice_adj h.degree (by norm_num : (0:ℝ) ≤ 1/17)
    (critical 9).property.2 (realKernel_eq 9)
  exact ⟨r, critical_triangle_of_star h r star (by norm_num) (by norm_num)
    (by norm_num [starCoeff]) (by norm_num) (by norm_num [starCoeff]) (by norm_num)
    (by norm_num [starCoeff])⟩

theorem ten_triangle
    (w : AnalyticWindow 10 E (1/19) 0.053978375397 0.02092135 0.283037) :
    Result (susceptibility 10) (critical 10) (1/19) 0.053978375397 20 0.285 0.053325 ∧
    Summable (triangleTerm (realKernel 10 (critical 10))) ∧
    ∑' xy, triangleTerm (realKernel 10 (critical 10)) xy ≤ 1.30364 := by
  have h := prefix_of_lattice (n := 20) w 0 (by norm_num) ten_sharp (by norm_num) (by norm_num)
  have r := ten (window_input_of_prefix h (by norm_num)) ten_cavity
  have star := star_input_of_kernel lattice_adj h.degree (by norm_num : (0:ℝ) ≤ 1/19)
    (critical 10).property.2 (realKernel_eq 10)
  exact ⟨r, critical_triangle_of_star h r star (by norm_num) (by norm_num)
    (by norm_num [starCoeff]) (by norm_num) (by norm_num [starCoeff]) (by norm_num)
    (by norm_num [starCoeff])⟩

/-- Specialize the parameter comparison and the finite-target second moment to
any quantitative window for the true lattice. Only the triangle bound and
the susceptibility conclusion of the window are used. -/
theorem conclusion_of_result {cap bound : ℝ} (hs0 : 0 < s) (hs : s < (critical d : ℝ))
    (hP : P ≤ 1/2) (hn : 0 < n) (hu : u < 1)
    (h : Result (susceptibility d) (critical d) s P n u cap ∧
      Summable (triangleTerm (realKernel d (critical d))) ∧
      ∑' xy, triangleTerm (realKernel d (critical d)) xy ≤ bound) :
    Conclusion d s P n u cap bound := by
  obtain ⟨r, tri⟩ := h
  have hχ := window_susceptibility r hs (hP.trans_lt (by norm_num)) hn hu
  have hθF := TiltConsequences.volume_density (hs0.trans hs) (r.2.1.le.trans hP) hχ
  exact ⟨r, tri, triangle_to_magnetic_mean_field tri.1 ⟨fun _ => hχ, fun _ => hθF⟩
    (criticalClusterLaw_real d (critical d)) (measurable_tail d)⟩

/-- All critical exponents and the quantitative triangle bound on the actual
lattice follow from the five analytic window estimates alone. -/
theorem nine_lattice
    (w : AnalyticWindow 9 E (1/17) (3/50) 0.02838761 0.365189) :
    Conclusion 9 (1/17) (3/50) 18 0.36520 0.0599852 1.39525 :=
  conclusion_of_result (by norm_num) nine_sharp.subcritical (by norm_num) (by norm_num)
    (by norm_num) (nine_triangle w)

theorem ten_lattice
    (w : AnalyticWindow 10 E (1/19) 0.053978375397 0.02092135 0.283037) :
    Conclusion 10 (1/19) 0.053978375397 20 0.285 0.053325 1.30364 :=
  conclusion_of_result (by norm_num) ten_sharp.subcritical (by norm_num) (by norm_num)
    (by norm_num) (ten_triangle w)

end PercolationIR.LatticeApplication
