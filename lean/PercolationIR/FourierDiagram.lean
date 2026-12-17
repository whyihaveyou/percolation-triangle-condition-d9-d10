import PercolationIR.KernelFourier
import PercolationIR.FourierContinuity
import PercolationIR.Triangle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Real Fourier inversion for the shifted lattice diagrams

Use the unit-volume frequency cube `(-1/2,1/2]^d` with angular frequency
`2πu`. All spatial sums are on the full lattice. The convolution identities
allow signed even kernels. Finite subsums require spatial nonnegativity.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical Real
namespace PercolationIR.FourierDiagram
open BoxExhaustion KernelLimit LatticeApplication
open KernelFourier (phase phase_sub)

variable {d : ℕ} {t : Site d → ℝ}

/-- Fundamental domain in cycles per lattice step, with ordinary Lebesgue measure. -/
def zone (d : ℕ) : Set (Fin d → ℝ) := {u | ∀ i, u i ∈ Set.Ioc (-(1:ℝ)/2) (1/2)}

/-- The argument of the project's Fourier symbol is in radians. -/
def freq (u : Fin d → ℝ) : Fin d → ℝ := fun i => 2 * π * u i

def wave (e : Site d) (u : Fin d → ℝ) : ℝ := Real.cos (phase (freq u) e)

def symbol (t : Site d → ℝ) (k : Fin d → ℝ) : ℝ :=
  ∑' x, t x * Real.cos (phase k x)

def coeff (t : Site d → ℝ) (n : ℕ) (e : Site d) : ℝ :=
  ∫ u in zone d, symbol t (freq u) ^ n * wave e u

theorem integrable_zone {E : Type*} [NormedAddCommGroup E]
    {g : (Fin d → ℝ) → E} (hg : Continuous g) : IntegrableOn g (zone d) := by
  apply (hg.integrableOn_Icc (a := fun _ => -(1:ℝ)/2) (b := fun _ => 1/2)).mono_set
  exact fun _ hu => ⟨fun i => (hu i).1.le, fun i => (hu i).2⟩

theorem continuous_freq : Continuous (freq (d := d)) := by
  unfold freq
  fun_prop

theorem continuous_phase (e : Site d) : Continuous (fun k => phase k e) := by
  unfold phase
  fun_prop

theorem continuous_wave (e : Site d) : Continuous (wave e) :=
  Real.continuous_cos.comp ((continuous_phase e).comp continuous_freq)

private theorem monomial (e : Site d) (u : Fin d → ℝ) :
    UnitAddTorus.mFourier e (fun i => (u i : UnitAddCircle)) =
      Complex.exp ((phase (freq u) e : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one, phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [freq, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  congr 1
  ring

/-- Orthogonality on the actual real frequency cube, including the zero mode. -/
theorem integral_wave (e : Site d) :
    (∫ u in zone d, wave e u) = if e = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) (0 : Site d) e
  simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
    map_one, mul_one] at h
  rw [UnitAddTorus.integral_preimage _ (fun _ => -(1:ℝ)/2)] at h
  have hz : -(1:ℝ)/2 + 1 = 1/2 := by norm_num
  simp only [hz, monomial] at h
  have hc : Continuous (fun u => Complex.exp ((phase (freq u) e : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_phase e).comp continuous_freq)).mul continuous_const)
  have hr := integral_re (integrable_zone hc)
  change (∫ u in zone d, (Complex.exp ((phase (freq u) e : ℂ) * Complex.I)).re) =
    (∫ u in zone d, Complex.exp ((phase (freq u) e : ℂ) * Complex.I)).re at hr
  simp only [Complex.exp_ofReal_mul_I_re] at hr
  unfold wave
  rw [hr]
  unfold zone
  rw [h]
  by_cases he : e = 0
  · simp [he]
  · simp [he, Ne.symm he]

private theorem norm_cos (x y : ℝ) : ‖x * Real.cos y‖ ≤ |x| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem continuous_symbol (ht : Summable t) : Continuous (symbol t) := by
  exact continuous_tsum (f := fun x k => t x * Real.cos (phase k x))
    (fun x => continuous_const.mul (Real.continuous_cos.comp (continuous_phase x)))
    ht.abs (fun _ _ => norm_cos _ _)

theorem phase_neg (k : Fin d → ℝ) (x : Site d) : phase k (-x) = -phase k x := by
  simp only [phase, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

/-- Evenness removes the sine contribution to a translated cosine. -/
theorem hasSum_shift (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (k : Fin d → ℝ) (e : Site d) :
    HasSum (fun x => t x * Real.cos (phase k (e-x))) (symbol t k * Real.cos (phase k e)) := by
  have hc : Summable (fun x => t x * Real.cos (phase k x)) :=
    ht.abs.of_norm_bounded (fun x => norm_cos _ _)
  let g (x : Site d) := t x * Real.sin (phase k x)
  have hs : Summable g := by
    refine ht.abs.of_norm_bounded fun x => ?_
    unfold g
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hzero : (∑' x, g x) = 0 := by
    have h := (Equiv.neg (Site d)).tsum_eq g
    have hg (x : Site d) : g (-x) = -g x := by
      simp only [g, hev, phase_neg, Real.sin_neg, mul_neg]
    simp only [Equiv.neg_apply, hg, tsum_neg] at h
    linarith only [h]
  have h := (hc.hasSum.mul_right (Real.cos (phase k e))).add
    (hs.hasSum.mul_right (Real.sin (phase k e)))
  rw [hzero, zero_mul, add_zero] at h
  refine h.congr_fun fun x => ?_
  rw [phase_sub, Real.cos_sub]
  unfold g
  ring

/-- Multiplication by one copy of the symbol convolves its coefficients with
`t`. The majorant sums to `‖t‖₁` times a continuous function on a bounded cube. -/
theorem hasSum_coeff_succ (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (n : ℕ) (e : Site d) :
    HasSum (fun x => t x * coeff t n (e-x)) (coeff t (n+1) e) := by
  let A (u : Fin d → ℝ) := symbol t (freq u) ^ n
  have hA : Continuous A := ((continuous_symbol ht).comp continuous_freq).pow n
  let F (x : Site d) (u : Fin d → ℝ) := t x * (A u * wave (e-x) u)
  have hh : HasSum (fun x => ∫ u in zone d, F x u) (coeff t (n+1) e) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (f := fun u => symbol t (freq u) ^ (n+1) * wave e u)
      (fun x u => |t x| * ‖A u‖) ?_ ?_ ?_ ?_ ?_
    · intro x
      exact (continuous_const.mul (hA.mul (continuous_wave (e-x)))).aestronglyMeasurable
    · intro x
      refine Eventually.of_forall fun u => ?_
      unfold F wave
      rw [norm_mul, Real.norm_eq_abs (t x)]
      exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs (A u)]; exact norm_cos _ _)
        (abs_nonneg _)
    · exact Eventually.of_forall fun u => ht.abs.mul_right ‖A u‖
    · simp_rw [tsum_mul_right]
      exact integrable_zone (continuous_const.mul hA.norm)
    · refine Eventually.of_forall fun u => ?_
      have h := (hasSum_shift ht hev (freq u) e).mul_left (A u)
      rw [pow_succ, mul_assoc]
      refine h.congr_fun fun x => ?_
      unfold F wave
      ring
  simpa only [F, integral_const_mul, A, coeff] using hh

theorem coeff_zero (t : Site d → ℝ) (e : Site d) :
    coeff t 0 e = if e = 0 then 1 else 0 := by
  simp only [coeff, pow_zero, one_mul, integral_wave]

theorem coeff_one (ht : Summable t) (hev : ∀ x, t (-x) = t x) (e : Site d) :
    coeff t 1 e = t e := by
  rw [← (hasSum_coeff_succ ht hev 0 e).tsum_eq]
  simp only [coeff_zero, sub_eq_zero, mul_ite, mul_one, mul_zero, tsum_ite_eq']

theorem hasSum_pair (ht : Summable t) (hev : ∀ x, t (-x) = t x) (e : Site d) :
    HasSum (fun x => t x * t (e-x)) (coeff t 2 e) := by
  simpa only [coeff_one ht hev] using hasSum_coeff_succ ht hev 1 e

theorem pair_inversion (ht : Summable t) (hev : ∀ x, t (-x) = t x) (e : Site d) :
    (∑' x, t x * t (e-x)) = ∫ u in zone d, symbol t (freq u) ^ 2 * wave e u :=
  (hasSum_pair ht hev e).tsum_eq

/-- Absolute convergence in *both* spatial indices. The change of variables
`(x,y) ↦ (x,y-x)` is injective and the third factor is bounded by `‖t‖₁`. -/
theorem summable_shifted (ht : Summable t) (e : Site d) :
    Summable (shiftedTriangleTerm t e) := by
  let b (xy : Site d × Site d) := (xy.1, xy.2-xy.1)
  have hi : Function.Injective b := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact Prod.ext rfl (sub_left_inj.mp h')
  have h := (ht.norm.mul_norm ht.norm).comp_injective hi
  refine (h.mul_right (∑' z, ‖t z‖)).of_norm_bounded fun xy => ?_
  unfold shiftedTriangleTerm
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ht.norm.le_tsum _ (fun _ _ => norm_nonneg _))
    (norm_nonneg _)

/-- The actual order of the two spatial vertices is the one in `Triangle`. -/
theorem cubic_inversion (ht : Summable t) (hev : ∀ x, t (-x) = t x) (e : Site d) :
    (∑' xy, shiftedTriangleTerm t e xy) =
      ∫ u in zone d, symbol t (freq u) ^ 3 * wave e u := by
  change _ = coeff t 3 e
  have hs := summable_shifted ht e
  have hc := (hasSum_coeff_succ ht hev 2 e).tsum_eq
  rw [← hc, ← (Equiv.subLeft e).tsum_eq (fun x => t x * coeff t 2 (e-x))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [hs.tsum_prod, ← Summable.tsum_comm (f := fun x y => shiftedTriangleTerm t e (x,y)) hs]
  refine tsum_congr fun y => ?_
  rw [← (hasSum_pair ht hev y).tsum_eq, mul_comm, ← tsum_mul_right]
  rfl

theorem hasSum_shifted (ht : Summable t) (hev : ∀ x, t (-x) = t x) (e : Site d) :
    HasSum (shiftedTriangleTerm t e) (coeff t 3 e) := by
  have h : (∑' xy, shiftedTriangleTerm t e xy) = coeff t 3 e := cubic_inversion ht hev e
  rw [← h]
  exact (summable_shifted ht e).hasSum

/-- A finite set may have any shape and need not be closed under symmetries. -/
theorem finite_shifted_le (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (hn : ∀ x, 0 ≤ t x) (e : Site d) (F : Finset (Site d × Site d)) :
    ∑ xy ∈ F, shiftedTriangleTerm t e xy ≤
      ∫ u in zone d, symbol t (freq u) ^ 3 * wave e u := by
  rw [← cubic_inversion ht hev]
  exact (summable_shifted ht e).sum_le_tsum F fun _ _ =>
    mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)

/-- Strict comparison against the shifted coefficient needs a missing positive term. -/
theorem finite_shifted_lt (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (hn : ∀ x, 0 ≤ t x) (e : Site d) (F : Finset (Site d × Site d))
    {xy : Site d × Site d} (hxy : xy ∉ F) (hpos : 0 < shiftedTriangleTerm t e xy) :
    ∑ z ∈ F, shiftedTriangleTerm t e z <
      ∫ u in zone d, symbol t (freq u) ^ 3 * wave e u := by
  have h := finite_shifted_le ht hev hn e (insert xy F)
  rw [Finset.sum_insert hxy] at h
  exact (lt_add_of_pos_left _ hpos).trans_le h

/-- The two terms omitted in the first-edge pair diagram. -/
theorem finite_pair_le (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (hn : ∀ x, 0 ≤ t x) {e : Site d} (he : e ≠ 0) (S : Finset (Site d))
    (h0 : 0 ∉ S) (heS : e ∉ S) :
    ∑ x ∈ S, t x * t (e-x) ≤
      (∫ u in zone d, symbol t (freq u) ^ 2 * wave e u) - 2 * t 0 * t e := by
  have h := (hasSum_pair ht hev e).summable.sum_le_tsum (insert e (insert 0 S))
    (fun _ _ => mul_nonneg (hn _) (hn _))
  rw [Finset.sum_insert (by simp [he, heS]), Finset.sum_insert h0, sub_self, sub_zero,
    pair_inversion ht hev] at h
  linarith only [h]

private theorem ray_injective {e : Site d} (he : e ≠ 0) :
    Function.Injective (fun n : ℕ => n • e) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  change e i ≠ 0 at hi
  intro a b h
  have h' := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at h'
  exact_mod_cast (mul_right_cancel₀ hi h')

private theorem wave_ray {e : Site d} {u : Fin d → ℝ} (h : wave e u = 1) (n : ℕ) :
    wave (n • e) u = 1 := by
  have hp : phase (freq u) (n • e) = (n : ℝ) * phase (freq u) e := by
    simp only [phase, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp h
  unfold wave
  rw [hp, ← hm, ← mul_assoc, ← Int.cast_natCast, ← Int.cast_mul, Real.cos_int_mul_two_pi]

/-- With a nonnegative symbol the cubic integral strictly decreases from
zero displacement to any nonzero one. Equality would force `t (n • e) = t 0`
for every `n`, contradicting summability along this ray. -/
theorem cubic_lt_zero_mode (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (hs : ∀ k, 0 ≤ symbol t k) (h0 : t 0 ≠ 0) {e : Site d} (he : e ≠ 0) :
    (∫ u in zone d, symbol t (freq u) ^ 3 * wave e u) <
      ∫ u in zone d, symbol t (freq u) ^ 3 := by
  let A (u : Fin d → ℝ) := symbol t (freq u) ^ 3
  have hA : Continuous A := ((continuous_symbol ht).comp continuous_freq).pow 3
  have ha := integrable_zone hA
  have hb : IntegrableOn (fun u => A u * wave e u) (zone d) :=
    integrable_zone (hA.mul (continuous_wave e))
  have hn (u : Fin d → ℝ) : A u * wave e u ≤ A u :=
    mul_le_of_le_one_right (pow_nonneg (hs _) 3) (Real.cos_le_one _)
  refine lt_of_le_of_ne (integral_mono hb ha hn) fun h => ?_
  have hzero : ∀ᵐ u ∂volume.restrict (zone d), A u - A u * wave e u = 0 := by
    have hn' : 0 ≤ (fun u => A u - A u * wave e u) := fun u => sub_nonneg.mpr (hn u)
    apply (integral_eq_zero_iff_of_nonneg hn' (ha.sub hb)).mp
    rw [integral_sub ha hb]
    exact sub_eq_zero.mpr h.symm
  have hc (n : ℕ) : t (n • e) = t 0 := by
    rw [← coeff_one ht hev (n • e), ← coeff_one ht hev 0]
    unfold coeff
    refine integral_congr_ae ?_
    filter_upwards [hzero] with u hu
    have hw : wave (0 : Site d) u = 1 := by simp [wave, phase]
    rw [hw, pow_one, mul_one]
    have hz : A u * (1 - wave e u) = 0 := by rwa [mul_sub, mul_one]
    rcases mul_eq_zero.mp hz with hA0 | hw1
    · have hf : symbol t (freq u) = 0 := eq_zero_of_pow_eq_zero (show _ ^ 3 = 0 from hA0)
      rw [hf, zero_mul]
    · rw [wave_ray (sub_eq_zero.mp hw1).symm n, mul_one]
  have hlim := ht.tendsto_cofinite_zero.comp (ray_injective he).tendsto_cofinite
  have hcst : Tendsto (fun n : ℕ => t (n • e)) cofinite (𝓝 (t 0)) :=
    tendsto_const_nhds.congr (fun n => (hc n).symm)
  exact h0 (tendsto_nhds_unique hcst hlim)

/-- This strict bound applies even to finitely supported kernels. -/
theorem finite_shifted_lt_zero_mode (ht : Summable t) (hev : ∀ x, t (-x) = t x)
    (hn : ∀ x, 0 ≤ t x) (hs : ∀ k, 0 ≤ symbol t k) (h0 : t 0 ≠ 0)
    {e : Site d} (he : e ≠ 0) (F : Finset (Site d × Site d)) :
    ∑ xy ∈ F, shiftedTriangleTerm t e xy < ∫ u in zone d, symbol t (freq u) ^ 3 :=
  (finite_shifted_le ht hev hn e F).trans_lt (cubic_lt_zero_mode ht hev hs h0 he)

section Lattice
open FirstEdgeFinite SimpleGraph

/-- Compatibility with both Fourier definitions used by the lattice modules. -/
theorem symbol_realKernel (d : ℕ) (p : ℝ) :
    symbol (realKernel d p) = FourierContinuity.f d p := rfl

theorem fourier_eq_f (d : ℕ) (p : ℝ) :
    KernelFourier.fourier d p = FourierContinuity.f d p := rfl

theorem realKernel_even (d : ℕ) (p : ℝ) (x : Site d) :
    realKernel d p (-x) = realKernel d p x := by
  by_cases hp : p ∈ Set.Icc (0:ℝ) 1
  · have hf := fullTau_eq_kernel lattice_adj (⟨p,hp⟩ : unitInterval) 0 x
    rw [zero_sub] at hf
    simp only [realKernel, dite_eq_left hp]
    exact hf.symm
  · simp [realKernel, hp]

/-- A finite open walk at the all-open configuration gives strictly positive
connection probability at every positive parameter. -/
private theorem positive_of_open {p : unitInterval} (hp : 0 < (p:ℝ)) {x : Site d}
    (hx : (fun _ => true) ∈ event (lattice d) 0 x) : 0 < realKernel d p x := by
  rw [← iUnion_boxEvent (lattice d) (cubes d)] at hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  let S := cubes d n
  let := Fintype.ofFinite S
  obtain ⟨h0,hx,_⟩ := (show (fun _ => true) ∈ boxEvent (lattice d) S 0 x from hn)
  let a : S := ⟨0,h0⟩
  let b : S := ⟨x,hx⟩
  let G := (lattice d).induce S
  let ω : Config (Sym2 S) := fun _ => true
  have hc : conn G a b ω := by
    change (fun _ => true) ∈ boxEvent (lattice d) S 0 x at hn
    rw [boxEvent_eq_preimage (lattice d) S a b] at hn
    exact hn
  have hm : 0 < mass p ω := Finset.prod_pos fun _ _ => hp
  have hprob : 0 < tau G p a b := by
    unfold tau prob
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := ω) ?_ (Finset.mem_univ ω))
    · rwa [ite_eq_left hc]
    · intro η _
      split
      · exact mass_nonneg p.property.1 p.property.2 _
      · exact le_rfl
  rw [realKernel_eq]
  rw [tau_induce_eq (lattice d) p S a b] at hprob
  exact hprob.trans_le (measureReal_mono (boxEvent_subset (lattice d) S 0 x))

theorem ray_pos {p : unitInterval} (hp : 0 < (p:ℝ)) {e : Site d}
    (he : e ∈ directions d) (n : ℕ) : 0 < realKernel d p (n • e) := by
  apply positive_of_open hp
  change (openGraph (lattice d) (fun _ => true)).Reachable 0 (n • e)
  induction n with
  | zero => rw [zero_smul]
  | succ n ih =>
    refine ih.trans (Adj.reachable ?_)
    refine ⟨?_, rfl⟩
    rwa [lattice_adj, succ_nsmul, add_sub_cancel_left]

variable {p : ℝ}

/-- Cubic inversion directly for the actual kernel and the continuous symbol. -/
theorem kernel_cubic (ht : Summable (realKernel d p)) (e : Site d) :
    (∑' xy, shiftedTriangleTerm (realKernel d p) e xy) =
      ∫ u in zone d, FourierContinuity.f d p (freq u) ^ 3 * wave e u :=
  cubic_inversion ht (realKernel_even d p) e

theorem kernel_shifted_le (ht : Summable (realKernel d p)) (e : Site d)
    (F : Finset (Site d × Site d)) :
    ∑ xy ∈ F, shiftedTriangleTerm (realKernel d p) e xy ≤
      ∫ u in zone d, FourierContinuity.f d p (freq u) ^ 3 * wave e u :=
  finite_shifted_le ht (realKernel_even d p) (realKernel_nonneg d p) e F

/-- At positive `p`, every finite set omits a strictly positive contribution
`(n • e, 0)` along the ray generated by a nearest-neighbour displacement. -/
theorem kernel_shifted_lt {q : unitInterval} (hq : 0 < (q:ℝ))
    (ht : Summable (realKernel d q)) {e : Site d} (he : e ∈ directions d)
    (F : Finset (Site d × Site d)) :
    ∑ xy ∈ F, shiftedTriangleTerm (realKernel d q) e xy <
      ∫ u in zone d, FourierContinuity.f d q (freq u) ^ 3 * wave e u := by
  have hadj : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  have hi := ray_injective hadj.ne.symm
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finset
    (F.image Prod.fst)
  have hmiss : (n • e, (0 : Site d)) ∉ F := fun h => hn (Finset.mem_image_of_mem Prod.fst h)
  refine finite_shifted_lt ht (realKernel_even d q) (realKernel_nonneg d q) e F hmiss ?_
  simp only [shiftedTriangleTerm, zero_sub, sub_zero, realKernel_even]
  have hne := ray_pos hq he n
  have hepos := ray_pos hq he 1
  rw [one_smul] at hepos
  exact mul_pos (mul_pos hne hne) hepos

theorem kernel_cubic_lt_zero_mode {q : unitInterval} (ht : Summable (realKernel d q))
    {e : Site d} (he : e ≠ 0) :
    (∫ u in zone d, FourierContinuity.f d q (freq u) ^ 3 * wave e u) <
      ∫ u in zone d, FourierContinuity.f d q (freq u) ^ 3 := by
  have h0 : realKernel d q 0 = 1 := by
    rw [realKernel_eq, kernel, fullTau_self]
  exact cubic_lt_zero_mode ht (realKernel_even d q) (KernelFourier.fourier_nonneg ht)
    (h0.trans_ne one_ne_zero) he

theorem kernel_pair_le {q : unitInterval} (ht : Summable (realKernel d q))
    {e : Site d} (he : e ≠ 0) (S : Finset (Site d)) (h0 : 0 ∉ S) (heS : e ∉ S) :
    ∑ x ∈ S, realKernel d q x * realKernel d q (e-x) ≤
      (∫ u in zone d, FourierContinuity.f d q (freq u) ^ 2 * wave e u) - 2 * realKernel d q e := by
  have hr : realKernel d q 0 = 1 := by rw [realKernel_eq, kernel, fullTau_self]
  have h := finite_pair_le ht (realKernel_even d q) (realKernel_nonneg d q) he S h0 heS
  rw [hr, mul_one] at h
  exact h

/-- Strict pair comparison after removing the origin and the target. -/
theorem kernel_pair_lt {q : unitInterval} (hq : 0 < (q:ℝ))
    (ht : Summable (realKernel d q)) {e : Site d} (he : e ∈ directions d)
    (S : Finset (Site d)) (h0 : 0 ∉ S) (heS : e ∉ S) :
    ∑ x ∈ S, realKernel d q x * realKernel d q (e-x) <
      (∫ u in zone d, FourierContinuity.f d q (freq u) ^ 2 * wave e u) - 2 * realKernel d q e := by
  have ha : (lattice d).Adj 0 e := by rwa [lattice_adj, sub_zero]
  have hi := ray_injective ha.ne.symm
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finset
    (insert 0 (insert e S))
  simp only [Finset.mem_insert, not_or] at hn
  have h := kernel_pair_le ht ha.ne.symm (insert (n • e) S)
    (fun hx => (Finset.mem_insert.mp hx).elim (Ne.symm hn.1) h0)
    (fun hx => (Finset.mem_insert.mp hx).elim (Ne.symm hn.2.1) heS)
  rw [Finset.sum_insert hn.2.2] at h
  have hy : 0 < realKernel d q (e - n • e) := by
    cases n with
    | zero =>
      have hpos := ray_pos hq he 1
      simpa only [zero_smul, sub_zero, one_smul] using hpos
    | succ m =>
      rw [succ_nsmul, show e - (m • e + e) = -(m • e) by abel, realKernel_even]
      exact ray_pos hq he m
  exact (lt_add_of_pos_left _ (mul_pos (ray_pos hq he n) hy)).trans_le h

end Lattice
end PercolationIR.FourierDiagram
