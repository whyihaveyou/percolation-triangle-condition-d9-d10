import PercolationIR.LatticeCore
import PercolationIR.ExitBox
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Pi.Interval

/-! # Fourier positivity of the full-lattice Bernoulli kernel

On any finite set of vertices the open components give a sum of squares.
Taking expectations yields positivity for the full-space two-point function.
In a lattice cube the normalized pair count at each fixed displacement tends
to one. Absolute summability then gives the cosine transform as a limit of
nonnegative quadratic forms. The graph itself is never truncated here.
-/

noncomputable section
open Filter Topology MeasureTheory SimpleGraph
open scoped Classical
namespace PercolationIR.KernelFourier
open FirstEdgeFinite BoxExhaustion KernelLimit LatticeApplication ExitBox

section Positivity
variable {V : Type*}

/-- The contribution of a component is the square of the sum of its weights. -/
theorem component_sum (G : SimpleGraph V) (S : Finset V) (a : V → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, if G.Reachable x y then a x * a y else 0) =
      ∑ C ∈ S.image G.connectedComponentMk,
        (∑ x ∈ S with G.connectedComponentMk x = C, a x) ^ 2 := by
  have hm : ∀ x ∈ S, G.connectedComponentMk x ∈ S.image G.connectedComponentMk :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : G.connectedComponentMk x = C := (Finset.mem_filter.mp hx).2
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← he, ← ConnectedComponent.eq]
  simp only [eq_comm]

/-- Positive semidefiniteness on every finite subset of a countable graph. -/
theorem fullTau_posDef [Countable V] (G : SimpleGraph V) (p : unitInterval)
    (S : Finset V) (a : V → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, fullTau G p x y * (a x * a y) := by
  let m := law (Sym2 V) p
  let u (x y : V) := (event G x y).indicator (fun _ => a x * a y)
  have hi (x y : V) : Integrable (u x y) m :=
    (integrable_const _).indicator (measurable_event G x y)
  have h (x y : V) : (∫ ω, u x y ω ∂m) = fullTau G p x y * (a x * a y) := by
    unfold u
    rw [integral_indicator_const _ (measurable_event G x y), smul_eq_mul]
    rfl
  have hnon : 0 ≤ ∫ ω, ∑ x ∈ S, ∑ y ∈ S, u x y ω ∂m := by
    refine integral_nonneg fun ω => ?_
    change 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (event G x y).indicator (fun _ => a x * a y) ω
    have hp (x y : V) : (event G x y).indicator (fun _ => a x * a y) ω =
        if (openGraph G ω).Reachable x y then a x * a y else 0 := by
      by_cases he : (openGraph G ω).Reachable x y
      · rw [ite_eq_left he, Set.indicator_of_mem (show ω ∈ event G x y from he)]
      · rw [ite_eq_right he, Set.indicator_of_notMem (show ω ∉ event G x y from he)]
    simp_rw [hp]
    rw [component_sum (openGraph G ω) S a]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [integral_finsetSum S (f := fun x ω => ∑ y ∈ S, u x y ω)
    (fun x _ => integrable_finsetSum S (fun y _ => hi x y))] at hnon
  simpa only [integral_finsetSum S (f := u _) (fun y _ => hi _ y), h] using hnon

end Positivity

variable {d : ℕ} {p : ℝ}

/-- The actual kernel, extended by zero outside the parameter interval. -/
theorem realKernel_posDef (p : ℝ) (S : Finset (Site d)) (a : Site d → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, realKernel d p (x-y) * (a x * a y) := by
  by_cases hp : p ∈ Set.Icc (0 : ℝ) 1
  · let q : unitInterval := ⟨p,hp⟩
    simpa only [fullTau_eq_kernel lattice_adj, ← realKernel_eq] using
      fullTau_posDef (lattice d) q S a
  · simp [realKernel, hp]

/-- The phase in radians, with no normalization of frequency. -/
def phase (k : Fin d → ℝ) (x : Site d) : ℝ := ∑ i, k i * (x i : ℝ)

theorem phase_sub (k : Fin d → ℝ) (x y : Site d) :
    phase k (x-y) = phase k x - phase k y := by
  simp only [phase, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

/-- The finite cosine sum is the sum of the cosine and sine quadratic forms. -/
theorem finite_cos_nonneg (p : ℝ) (S : Finset (Site d)) (k : Fin d → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, realKernel d p (x-y) * Real.cos (phase k (x-y)) := by
  simp only [phase_sub, Real.cos_sub, mul_add, Finset.sum_add_distrib]
  exact add_nonneg (realKernel_posDef p S (fun x => Real.cos (phase k x)))
    (realKernel_posDef p S (fun x => Real.sin (phase k x)))

/-- Normalized number of ordered pairs in `S` at displacement `z`. -/
def overlap (S : Finset (Site d)) (z : Site d) : ℝ :=
  ((S.filter fun x => x-z ∈ S).card : ℝ) / S.card

theorem overlap_nonneg (S : Finset (Site d)) (z : Site d) : 0 ≤ overlap S z := by
  unfold overlap
  positivity

theorem overlap_le_one (S : Finset (Site d)) (z : Site d) : overlap S z ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_filter_le S (fun x => x-z ∈ S)

/-- Regroup the finite pair sum by displacement. No summability is needed. -/
theorem average_eq (S : Finset (Site d)) (g : Site d → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, g (x-y)) / (S.card : ℝ) = ∑' z, overlap S z * g z := by
  let h (x z : Site d) := if x-z ∈ S then g z else 0
  have hs (x : Site d) (_ : x ∈ S) : Summable (h x) := by
    refine summable_of_ne_finset_zero (s := S.image (fun y => x-y)) fun z hz => ?_
    exact ite_eq_right (fun hm => hz (Finset.mem_image.mpr ⟨x-z, hm, sub_sub_cancel x z⟩))
  have he (x : Site d) : (∑' z, h x z) = ∑ y ∈ S, g (x-y) := by
    rw [← (Equiv.subLeft x).tsum_eq (h x)]
    simp only [h, Equiv.subLeft_apply, sub_sub_cancel]
    rw [tsum_eq_sum (s := S) (fun _ hy => ite_eq_right hy)]
    exact Finset.sum_congr rfl fun _ hy => ite_eq_left hy
  simp_rw [← he]
  rw [← Summable.tsum_finsetSum hs, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, overlap, div_mul_eq_mul_div]

/-- The cubes used in the project's exhaustion have the exact lattice cardinality. -/
theorem cube_card (d n : ℕ) : (cube d n).card = (2*n+1)^d := by
  have he : cube d n = Finset.Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ)) := by
    ext x
    rw [← Finset.mem_coe, coe_cube, Finset.mem_Icc]
    change (∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ)) ↔
      (∀ i, -(n : ℤ) ≤ x i) ∧ (∀ i, x i ≤ (n : ℤ))
    exact forall_and
  rw [he, Pi.card_Icc]
  simp only [Int.card_Icc, show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2*n+1 by omega,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem ratio_limit (d m : ℕ) :
    Tendsto (fun n : ℕ => ((cube d n).card : ℝ) / (cube d (n+m)).card) atTop (𝓝 1) := by
  have hb : Tendsto (fun n : ℕ => 2*((n:ℝ)+m)+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub (hb.const_div_atTop (2*m))).pow d
  rw [sub_zero, one_pow] at ht
  refine ht.congr fun n => ?_
  simp only [cube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ← div_pow]
  congr 1
  field_simp
  ring

/-- Følner property at each fixed displacement, for all dimensions. -/
theorem tendsto_overlap (z : Site d) :
    Tendsto (fun n => overlap (cube d n) z) atTop (𝓝 1) := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ((cubes d).iUnion_eq.symm ▸ Set.mem_univ z :
    z ∈ ⋃ n, cubes d n)
  apply (tendsto_add_atTop_iff_nat m).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ratio_limit d m) tendsto_const_nhds
    (fun n => ?_) (fun n => overlap_le_one _ _)
  have hs : cube d n ⊆ (cube d (n+m)).filter (fun x => x-z ∈ cube d (n+m)) := by
    intro x hx
    rw [← Finset.mem_coe, coe_cube] at hx
    rw [Finset.mem_filter]
    constructor
    · rw [← Finset.mem_coe, coe_cube]
      exact (cubes d).mono (Nat.le_add_right n m) hx
    · rw [← Finset.mem_coe, coe_cube]
      intro i
      have hxi := Set.mem_Icc.mp (hx i)
      have hzi := Set.mem_Icc.mp (hm i)
      rw [Set.mem_Icc, Pi.sub_apply]
      omega
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) (Nat.cast_nonneg _)

/-- The normalized full-space pair sums converge for any summable function. -/
theorem tendsto_average {g : Site d → ℝ} (hg : Summable g) :
    Tendsto (fun n => (∑ x ∈ cube d n, ∑ y ∈ cube d n, g (x-y)) / ((cube d n).card : ℝ))
      atTop (𝓝 (∑' z, g z)) := by
  simp_rw [average_eq]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n z => overlap (cube d n) z * g z) hg.norm (fun z => ?_) ?_
  · simpa only [one_mul] using (tendsto_overlap z).mul_const (g z)
  · refine Eventually.of_forall fun n z => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (overlap_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (overlap_le_one _ _)

/-- The unnormalized cosine transform of the two-point function. -/
def fourier (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ :=
  ∑' x, realKernel d p x * Real.cos (phase k x)

theorem summable_cos (ht : Summable (realKernel d p)) (k : Fin d → ℝ) :
    Summable (fun x => realKernel d p x * Real.cos (phase k x)) := by
  refine ht.of_norm_bounded fun x => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (realKernel_nonneg d p x)]
  exact mul_le_of_le_one_right (realKernel_nonneg d p x) (Real.abs_cos_le_one _)

theorem tendsto_fourier (ht : Summable (realKernel d p)) (k : Fin d → ℝ) :
    Tendsto (fun n => (∑ x ∈ cube d n, ∑ y ∈ cube d n,
      realKernel d p (x-y) * Real.cos (phase k (x-y))) / ((cube d n).card : ℝ))
      atTop (𝓝 (fourier d p k)) := by
  unfold fourier
  exact tendsto_average (g := fun x => realKernel d p x * Real.cos (phase k x))
    (summable_cos ht k)

/-- Nonnegativity at every frequency, assuming only summability of the kernel. -/
theorem fourier_nonneg (ht : Summable (realKernel d p)) (k : Fin d → ℝ) :
    0 ≤ fourier d p k := by
  exact ge_of_tendsto (tendsto_fourier ht k) (Eventually.of_forall fun n =>
    div_nonneg (finite_cos_nonneg p (cube d n) k) (Nat.cast_nonneg _))

theorem tsum_cos_nonneg (ht : Summable (realKernel d p)) (k : Fin d → ℝ) :
    0 ≤ ∑' x, realKernel d p x * Real.cos (∑ i, k i * (x i : ℝ)) :=
  fourier_nonneg ht k

end PercolationIR.KernelFourier
