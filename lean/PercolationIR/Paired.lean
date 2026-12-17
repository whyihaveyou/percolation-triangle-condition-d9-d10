import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.NormNum

/-!
# Paired moment bounds

The inputs and candidate bounds are the exact decimals of `triangle-paper/paired.py`.
The order on products compares all coordinates separately. The first triple is the
positive group and the second is the negative group. All tests work over `ℚ` and
also over any linearly ordered field. The model estimates giving the inputs and
the recurrence for actual moments are separate hypotheses.
-/

namespace PercolationIR

abbrev MomentTriple (K : Type*) := K × K × K
abbrev PairedMoments (K : Type*) := MomentTriple K × MomentTriple K

structure PairedData (K : Type*) where
  n : K
  P : K
  ordinary : PairedMoments K
  directional : PairedMoments K
  X : PairedMoments K

section Recurrence
variable {K : Type*} [Field K]

/-- Ordinary mass, first moment and second moment, without factorial scaling. -/
def momentMul (x y : MomentTriple K) : MomentTriple K :=
  let (a, b, c) := x
  let (u, v, w) := y
  (a*u, a*v + b*u, a*w + 2*b*v + c*u)

/-- One branch keeps the sign and the other swaps it. -/
def PairedData.Y (d : PairedData K) : PairedMoments K :=
  let p := (d.P, d.P, d.P)
  let a := d.directional
  (1 / (1 - d.P^2)) • (momentMul p a.1 + a.2, momentMul p a.2 + a.1)

/-- The signed convolution in the recurrence groups like signs together. -/
def PairedData.step (d : PairedData K) (x : PairedMoments K) : PairedMoments K :=
  let y := d.Y
  d.ordinary + (d.n * d.P) • y + ((d.n - 1) * d.P) •
    (momentMul x.1 y.1 + momentMul x.2 y.2, momentMul x.2 y.1 + momentMul x.1 y.2)

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The two squared comparisons in `lift`, including nonnegativity before squaring. -/
def FirstMomentLift (x : MomentTriple K) : Prop :=
  0 ≤ x ∧ 0 ≤ x.2.1 - 0.000001 ∧
  (x.2.1 - 0.000001)^2 ≤ x.1 * x.2.2 ∧ x.1 * x.2.2 ≤ x.2.1^2

def PairedLift (x : PairedMoments K) : Prop := FirstMomentLift x.1 ∧ FirstMomentLift x.2

/-- A nonnegative first moment satisfying the Cauchy bound fits the rounded triple. -/
theorem paired_first_le {x : MomentTriple K} (hx : FirstMomentLift x) {v : K}
    (hv : 0 ≤ v) (hsq : v^2 ≤ x.1 * x.2.2) : v ≤ x.2.1 :=
  (sq_le_sq₀ hv hx.1.2.1).mp (hsq.trans hx.2.2.2)

private theorem momentMul_mono {x x' y : MomentTriple K} (hx : x ≤ x') (hy : 0 ≤ y) :
    momentMul x y ≤ momentMul x' y := by
  refine ⟨mul_le_mul_of_nonneg_right hx.1 hy.1, ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_right hx.1 hy.2.1)
      (mul_le_mul_of_nonneg_right hx.2.1 hy.1)
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hx.1 hy.2.2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.1 zero_le_two) hy.2.1))
      (mul_le_mul_of_nonneg_right hx.2.2 hy.1)

theorem paired_step_mono {d : PairedData K} (hr : 0 ≤ (d.n - 1) * d.P) (hy : 0 ≤ d.Y) :
    Monotone d.step := by
  intro x x' hx
  apply add_le_add le_rfl
  apply smul_le_smul_of_nonneg_left _ hr
  exact ⟨add_le_add (momentMul_mono hx.1 hy.1) (momentMul_mono hx.2 hy.2),
    add_le_add (momentMul_mono hx.2 hy.1) (momentMul_mono hx.1 hy.2)⟩

/-- The initial and successive moment estimates can both be inequalities. -/
theorem paired_iterate_le {d : PairedData K} (hr : 0 ≤ (d.n - 1) * d.P) (hy : 0 ≤ d.Y)
    (hb : d.ordinary ≤ d.X) (hX : d.step d.X ≤ d.X) {B : ℕ → PairedMoments K}
    (h0 : B 0 ≤ d.ordinary) (hs : ∀ j, B (j + 1) ≤ d.step (B j)) (j : ℕ) : B j ≤ d.X := by
  induction j with
  | zero => exact h0.trans hb
  | succ j ih => exact (hs j).trans ((paired_step_mono hr hy ih).trans hX)

end Recurrence

section Certificates
variable (K : Type*) [Field K]

def pairedNine : PairedData K where
  n := 18
  P := 0.06
  ordinary := ((0.025168, 0.065597, 0.170966), (0.043876, 0.094006, 0.201409))
  directional := ((0.006327, 0.012743, 0.025662), (0.003652, 0.011483, 0.036104))
  X := ((0.03002, 0.08148, 0.22438), (0.05140, 0.11091, 0.24396))

def pairedTen : PairedData K where
  n := 20
  P := 0.053978375397
  ordinary := ((0.017988, 0.053382, 0.158413), (0.037819, 0.074474, 0.146652))
  directional := ((0.004746, 0.008091, 0.013792), (0.002759, 0.007501, 0.020392))
  X := ((0.02155, 0.06346, 0.18775), (0.04338, 0.08499, 0.16921))

/-- One unit in the last decimal place of every coordinate of `X`. -/
def pairedGap : PairedMoments K :=
  let g : K := 0.00001
  ((g, g, g), (g, g, g))

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem paired_lift_nine :
    PairedLift (pairedNine K).ordinary ∧ PairedLift (pairedNine K).directional := by
  norm_num [pairedNine, PairedLift, FirstMomentLift, Prod.le_def]

theorem paired_lift_ten :
    PairedLift (pairedTen K).ordinary ∧ PairedLift (pairedTen K).directional := by
  norm_num [pairedTen, PairedLift, FirstMomentLift, Prod.le_def]

/-- Exact values of all six coordinates, before any iteration. -/
theorem paired_y_nine : (pairedNine K).Y =
    ((201581/49820000, 3946/311375, 15821/398560),
     (163653/24910000, 136511/9964000, 735633/24910000)) := by
  norm_num [PairedData.Y, momentMul, pairedNine, Prod.ext_iff, smul_eq_mul]

theorem paired_y_ten : (pairedTen K).Y =
    (1 / 997086334989500545092391 : K) •
      ((3015181369634162000000, 8193920404971289000000, 22266129193783840000000),
       (4894926337720323000000, 8644818131573220000000, 15851436956521741000000)) := by
  norm_num [PairedData.Y, momentMul, pairedTen, Prod.ext_iff, smul_eq_mul]

/-- Nonnegativity and the mass row-sum test from `paired.py`. -/
theorem paired_y_bounds_nine : 0 ≤ (pairedNine K).Y ∧
    17 * (pairedNine K).P * ((pairedNine K).Y.1.1 + (pairedNine K).Y.2.1) < 1 := by
  rw [paired_y_nine]
  norm_num [pairedNine, Prod.le_def]

theorem paired_y_bounds_ten : 0 ≤ (pairedTen K).Y ∧
    19 * (pairedTen K).P * ((pairedTen K).Y.1.1 + (pairedTen K).Y.2.1) < 1 := by
  rw [paired_y_ten]
  norm_num [pairedTen, Prod.le_def, smul_eq_mul]

set_option maxHeartbeats 800000 in
theorem paired_step_gap_nine :
    (pairedNine K).step (pairedNine K).X + pairedGap K ≤ (pairedNine K).X := by
  rw [PairedData.step, paired_y_nine]
  norm_num [pairedNine, pairedGap, momentMul, Prod.le_def, smul_eq_mul]

set_option maxHeartbeats 800000 in
theorem paired_step_gap_ten :
    (pairedTen K).step (pairedTen K).X + pairedGap K ≤ (pairedTen K).X := by
  rw [PairedData.step, paired_y_ten]
  norm_num [pairedTen, pairedGap, momentMul, Prod.le_def, smul_eq_mul]

private theorem pairedGap_nonneg : 0 ≤ pairedGap K := by
  norm_num [pairedGap, Prod.le_def]

theorem paired_step_nine : (pairedNine K).step (pairedNine K).X ≤ (pairedNine K).X :=
  (le_add_of_nonneg_right (pairedGap_nonneg K)).trans (paired_step_gap_nine K)

theorem paired_step_ten : (pairedTen K).step (pairedTen K).X ≤ (pairedTen K).X :=
  (le_add_of_nonneg_right (pairedGap_nonneg K)).trans (paired_step_gap_ten K)

theorem paired_iterate_nine {B : ℕ → PairedMoments K} (h0 : B 0 ≤ (pairedNine K).ordinary)
    (hs : ∀ j, B (j + 1) ≤ (pairedNine K).step (B j)) (j : ℕ) : B j ≤ (pairedNine K).X :=
  paired_iterate_le (by norm_num [pairedNine]) (paired_y_bounds_nine K).1
    (by norm_num [pairedNine, Prod.le_def]) (paired_step_nine K) h0 hs j

theorem paired_iterate_ten {B : ℕ → PairedMoments K} (h0 : B 0 ≤ (pairedTen K).ordinary)
    (hs : ∀ j, B (j + 1) ≤ (pairedTen K).step (B j)) (j : ℕ) : B j ≤ (pairedTen K).X :=
  paired_iterate_le (by norm_num [pairedTen]) (paired_y_bounds_ten K).1
    (by norm_num [pairedTen, Prod.le_def]) (paired_step_ten K) h0 hs j

end Certificates
end PercolationIR
