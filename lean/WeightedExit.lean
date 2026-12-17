import PercolationIR.FourierContinuity

/-! # A weighted exit estimate

For a sufficiently large cube, the exit weight is less than a quarter.
Adding a constant to the squared Euclidean norm makes a single exit step
cost at most a factor three in the weight. Truncating the weight allows
the finite-sum exit criterion to be used before any moment is known. -/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace PercolationIR.WeightedExit
open BoxExhaustion ExitBox KernelLimit LatticeApplication

variable {d : ℕ}

def rad (x : Site d) : ℝ := ∑ i, (x i : ℝ)^2

theorem rad_nonneg (x : Site d) : 0 ≤ rad x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rad_sub (x b : Site d) : rad x ≤ 2 * rad (x-b) + 2 * rad b := by
  simp only [rad, Pi.sub_apply, Int.cast_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg ((x i : ℝ) - 2*(b i : ℝ))]

variable {G ι : Type*} [AddCommGroup G] {t W : G → ℝ} {S : Finset G}
  {E : Finset ι} {w : ι → ℝ} {b : ι → G}

/-- A finite-shift estimate for a nonnegative weight. All constants are
independent of the truncation. -/
theorem moment (ht : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hq : ∑ e ∈ E, w e < 1/4)
    (hexit : ∀ x ∉ S, t x ≤ ∑ e ∈ E, w e * t (x - b e))
    (hW : ∀ x, 0 ≤ W x) (hstep : ∀ x, ∀ e ∈ E, W x ≤ 3 * W (x - b e)) :
    Summable (fun x => W x * t x) := by
  have h3 : ∑ e ∈ E, 3 * w e < 1 := by rw [← Finset.mul_sum]; linarith only [hq]
  refine summable_of_sum_le (fun x => mul_nonneg (hW x) (ht x))
    (c := (∑ x ∈ S, W x * t x) / (1 - ∑ e ∈ E, 3 * w e)) ?_
  intro F
  obtain ⟨C,hC⟩ := ((F ∪ S).finite_toSet.image W).bddAbove
  let M := max 1 C
  have hm : 0 < M := one_pos.trans_le (le_max_left _ _)
  let v (x : G) := min (W x) M
  let r (x : G) := v x * t x / M
  have hv (x : G) : 0 ≤ v x := le_min (hW x) hm.le
  have hr (x : G) : 0 ≤ r x := div_nonneg (mul_nonneg (hv x) (ht x)) hm.le
  have hr1 (x : G) : r x ≤ 1 := by
    rw [show r x = _ from rfl, div_le_iff₀ hm, one_mul]
    exact (mul_le_of_le_one_right (hv x) (ht1 x)).trans (min_le_right _ _)
  have hshift (x : G) (e : ι) (he : e ∈ E) : v x ≤ 3 * v (x - b e) := by
    unfold v
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    exact le_min ((min_le_left _ _).trans (hstep x e he))
      ((min_le_right _ _).trans (by linarith only [hm]))
  have hsrc (x : G) (hx : x ∉ S) : r x ≤ ∑ e ∈ E, 3 * w e * r (x - b e) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hexit x hx) (hv x)) hm.le).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun e he => ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hshift x e he)
      (mul_nonneg (hw e he) (ht _))) hm.le).trans_eq ?_
    unfold r
    ring
  have h := ExitCriterion.sum_le hr hr1 (fun e he => mul_nonneg (by norm_num) (hw e he)) h3 hsrc F
  have ht' (A : Finset G) (hA : A ⊆ F ∪ S) :
      ∑ x ∈ A, r x = (∑ x ∈ A, W x * t x) / M := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : W x ≤ M := (hC ⟨x,hA hx,rfl⟩).trans (le_max_right _ _)
    simp only [r,v,min_eq_left hle]
  rw [ht' F Finset.subset_union_left, ht' S Finset.subset_union_right, div_right_comm] at h
  exact (div_le_div_iff_of_pos_right hm).mp h

/-- The actual subcritical lattice has finite second spatial moment. -/
theorem summable_unit {p : unitInterval} (hs : Summable (realKernel d p)) :
    Summable (fun x => rad x * realKernel d p x) := by
  obtain ⟨n,hn⟩ := ((cube_limit p hs).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).exists
  let S := cube d n
  let b : Site d × Site d → Site d := fun e => e.1 + e.2
  obtain ⟨C,hC⟩ := ((exits S).finite_toSet.image (fun e => rad (b e))).bddAbove
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  have h := moment (b := b) (S := S) (E := exits S) (w := exitWeight S p)
    (W := fun x => rad x + B) (realKernel_nonneg d p)
    (fun x => by rw [realKernel_eq]; exact MeasureTheory.measureReal_le_one)
    (fun e _ => exitWeight_nonneg S p e) hn (ExitSharp.pointwise (zero_mem_cube d n) p)
    (fun x => add_nonneg (rad_nonneg _) hB) (by
      intro x e he
      have hb : rad (b e) ≤ B := (hC ⟨e,he,rfl⟩).trans (le_max_right _ _)
      linarith only [rad_sub x (b e), hb, rad_nonneg (x - b e)])
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (rad_nonneg _) (realKernel_nonneg d p x))
    (fun x => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (realKernel_nonneg d p x)) h

theorem summable {p : ℝ} (hp : 0 ≤ p) (hpc : p < (critical d : ℝ)) :
    Summable (fun x => rad x * realKernel d p x) :=
  summable_unit (p := ⟨p,hp,hpc.le.trans (critical d).property.2⟩)
    (LatticeSharp.real_summable hp hpc)

end PercolationIR.WeightedExit
