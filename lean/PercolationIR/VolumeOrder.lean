import PercolationIR.Triangle
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordering three kernels by volume

Finite form of (4) in `proofs/three-cluster-overlap-2026-12-17.md`.
Volumes are the actual integers `1, …, N`. Entries outside this interval are
irrelevant. `triple` counts ordered triples with sum zero and `energy` uses
counting measure. No symmetry or normalization of the kernels is required.

* `triple_le_minimum` proves the minimum-volume cover with multiplicity three.
* `triangle_le_volume_tails` takes external weights with a one-sided mass bound.
* `triangle_le_kernel_tails` needs only nonnegativity, by recovering the weights
  from the kernel. `triangle_le_of_tail_bound` allows any larger scalar tails.
-/

noncomputable section
open Finset
namespace PercolationIR.VolumeOrder

variable {G : Type*} {N : ℕ} {s : ℕ → G → ℝ}

/-- The tail kernel `rⱼ` from the exact-volume kernels `sₘ`. -/
def tail (N : ℕ) (s : ℕ → G → ℝ) (j : ℕ) (x : G) : ℝ :=
  ∑ m ∈ Icc j N, s m x

/-- The full kernel `u`. -/
def total (N : ℕ) (s : ℕ → G → ℝ) : G → ℝ := tail N s 1

/-- The scalar tail `Fⱼ` of the weights `qₘ`. -/
def volumeTail (N : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ := ∑ m ∈ Icc j N, q m

theorem tail_split {m : ℕ} (hm : m ≤ N) (x : G) :
    tail N s m x = s m x + tail N s (m + 1) x := by
  simpa only [Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc, tail] using
    sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hm) (fun i => s i x)

theorem tail_nonneg (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) {j : ℕ} (hj : 1 ≤ j) (x : G) :
    0 ≤ tail N s j x :=
  sum_nonneg fun m hm => hs m (Icc_subset_Icc_left hj hm) x

theorem tail_anti (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) {j m : ℕ} (hj : 1 ≤ j)
    (hjm : j ≤ m) (x : G) : tail N s m x ≤ tail N s j x :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hjm)
    fun i hi _ => hs i (Icc_subset_Icc_left hj hi) x

variable [Fintype G]

/-- Squared `ℓ²` norm, with no factor of `1 / |G|`. -/
def energy (r : G → ℝ) : ℝ := ∑ x, (r x) ^ 2

theorem energy_nonneg (r : G → ℝ) : 0 ≤ energy r := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_tail_anti (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) {j m : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) : energy (tail N s m) ≤ energy (tail N s j) :=
  sum_le_sum fun x _ => pow_le_pow_left₀ (tail_nonneg hs (hj.trans hjm) x)
    (tail_anti hs hj hjm x) 2

section Spatial
variable [AddCommGroup G]

/-- The trilinear sum `(a * b * c)(0)` written in the three increments. -/
def triple (a b c : G → ℝ) : ℝ := ∑ x, ∑ y, a x * b y * c (-x - y)

/-- Translation converts the project's two intermediate vertices to increments. -/
theorem triangle_eq_triple (u : G → ℝ) :
    (∑ xy : G × G, triangleTerm u xy) = triple u u u := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
  simp only [triangleTerm, Equiv.subRight_apply]
  rw [show -x - (y - x) = -y by abel]

theorem triple_swap_left (a b c : G → ℝ) : triple a b c = triple b a c := by
  unfold triple
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [show -x - y = -y - x by abel, mul_comm (a x) (b y)]

theorem triple_swap_right (a b c : G → ℝ) : triple a b c = triple a c b := by
  unfold triple
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft (-x)) _ _ fun y => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_right_comm]

/-- AM–GM and the reflection `y ↦ z - y`. This step allows signed `r`. -/
theorem convolution_le_energy (r : G → ℝ) (z : G) :
    ∑ y, r y * r (z - y) ≤ energy r := by
  have hreflect : (∑ y, (r (z - y)) ^ 2) = energy r :=
    (Equiv.subLeft z).sum_comp (fun y => (r y) ^ 2)
  have h : ∑ y, 2 * (r y * r (z - y)) ≤ ∑ y, ((r y) ^ 2 + (r (z - y)) ^ 2) := by
    exact sum_le_sum fun y _ => by nlinarith only [sq_nonneg (r y - r (z - y))]
  rw [← mul_sum, sum_add_distrib, hreflect] at h
  unfold energy at *
  linarith only [h]

theorem triple_le_mass_energy {a : G → ℝ} (ha : ∀ x, 0 ≤ a x) (r : G → ℝ) :
    triple a r r ≤ (∑ x, a x) * energy r := by
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (convolution_le_energy r (-x)) (ha x)

/-- At the minimum label, the first occurrence in the order `x, y, z` gives
three disjoint terms. Relaxing earlier strict tails `b` to inclusive tails `c`
allows ties to be counted more than once. Here `a` is the current layer. -/
private theorem layer_cover {α : Type*} {a b c : α → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hc : ∀ t, c t = a t + b t) (x y z : α) :
    c x * c y * c z - b x * b y * b z ≤
      a x * c y * c z + c x * a y * c z + c x * c y * a z := by
  have hbc (t : α) : b t ≤ c t := by rw [hc t]; exact le_add_of_nonneg_left (ha t)
  have h0 (t : α) : 0 ≤ c t := (hb t).trans (hbc t)
  calc
    _ = a x * c y * c z + b x * a y * c z + b x * b y * a z := by
      rw [hc x, hc y, hc z]
      ring
    _ ≤ _ := add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbc x) (ha y)) (h0 z)))
      (mul_le_mul_of_nonneg_right (mul_le_mul (hbc x) (hbc y) (hb y) (h0 x)) (ha z))

/-- The loss of the trilinear sum when the layer `m` is removed. The factor
three follows from permutations of the increments, even for asymmetric `s`. -/
theorem triple_min_layer (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) {m : ℕ} (hm : m ∈ Icc 1 N) :
    triple (tail N s m) (tail N s m) (tail N s m) -
      triple (tail N s (m + 1)) (tail N s (m + 1)) (tail N s (m + 1)) ≤
      3 * triple (s m) (tail N s m) (tail N s m) := by
  let r := tail N s m
  obtain ⟨hm₁, hmN⟩ := mem_Icc.mp hm
  calc
    _ ≤ triple (s m) r r + triple r (s m) r + triple r r (s m) := by
      simp only [triple, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      exact layer_cover (hs m hm) (tail_nonneg hs (hm₁.trans (Nat.le_succ m)))
        (tail_split hmN) x y (-x - y)
    _ = 3 * triple (s m) r r := by
      rw [triple_swap_right r r (s m), triple_swap_left r (s m) r]
      ring

/-- First inequality of (4), by telescoping the minimum label. This includes
`N = 0`, when all sums vanish. -/
theorem triple_le_minimum (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) :
    triple (total N s) (total N s) (total N s) ≤
      3 * ∑ m ∈ Icc 1 N, triple (s m) (tail N s m) (tail N s m) := by
  let T := fun j => triple (tail N s j) (tail N s j) (tail N s j)
  have hsum : (∑ m ∈ Icc 1 N, (T m - T (m + 1))) = T 1 - T (N + 1) := by
    simpa only [Ico_add_one_right_eq_Icc, neg_sub_neg] using
      sum_Ico_sub (fun m => -T m) (show 1 ≤ N + 1 from Nat.succ_le_succ (Nat.zero_le N))
  have hend : T (N + 1) = 0 := by simp [T, triple, tail]
  rw [hend, sub_zero] at hsum
  change T 1 ≤ _
  rw [← hsum, mul_sum]
  exact sum_le_sum fun _ hm => triple_min_layer hs hm

/-- The spatial estimate still uses only the nonnegative exact-volume kernels. -/
theorem triple_le_mass_sum (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) :
    triple (total N s) (total N s) (total N s) ≤
      3 * ∑ m ∈ Icc 1 N, (∑ x, s m x) * energy (tail N s m) := by
  refine (triple_le_minimum hs).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum fun m hm => triple_le_mass_energy (hs m hm) _

end Spatial

/-- Write `m` as a sum of `m` ones and exchange `1 ≤ j ≤ m ≤ N`. -/
theorem volume_sum_le_tails {q : ℕ → ℝ} (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x)
    (hq : ∀ m ∈ Icc 1 N, 0 ≤ q m) :
    (∑ m ∈ Icc 1 N, (m : ℝ) * q m * energy (tail N s m)) ≤
      ∑ j ∈ Icc 1 N, volumeTail N q j * energy (tail N s j) := by
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ∑ j ∈ Icc 1 m, q m * energy (tail N s j) := by
      refine sum_le_sum fun m hm => ?_
      calc
        _ = ∑ _j ∈ Icc 1 m, q m * energy (tail N s m) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
        _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (energy_tail_anti hs (mem_Icc.mp hj).1 (mem_Icc.mp hj).2) (hq m hm)
    _ = ∑ j ∈ Icc 1 N, ∑ m ∈ Icc j N, q m * energy (tail N s j) := by
      simpa only [Ico_add_one_right_eq_Icc] using
        (sum_Ico_Ico_comm 1 (N + 1) (fun j m => q m * energy (tail N s j))).symm
    _ = _ := by simp only [volumeTail, sum_mul]

/-- Recover the exact-volume weight by counting each vertex with weight `1/m`.
Only positive `m` occur in the statements below. -/
def kernelWeight (s : ℕ → G → ℝ) (m : ℕ) : ℝ := (∑ x, s m x) / (m : ℝ)

theorem kernelWeight_mass {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * kernelWeight s m = ∑ x, s m x :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'

variable [AddCommGroup G]

/-- Second inequality of (4). An upper bound on the mass of each layer suffices. -/
theorem minimum_le_volume_sum {q : ℕ → ℝ} (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x)
    (hmass : ∀ m ∈ Icc 1 N, (∑ x, s m x) ≤ (m : ℝ) * q m) :
    (∑ m ∈ Icc 1 N, triple (s m) (tail N s m) (tail N s m)) ≤
      ∑ m ∈ Icc 1 N, (m : ℝ) * q m * energy (tail N s m) := by
  refine sum_le_sum fun m hm => (triple_le_mass_energy (hs m hm) _).trans ?_
  exact mul_le_mul_of_nonneg_right (hmass m hm) (energy_nonneg _)

/-- Formula (4) with an external sequence `q`. Neither positivity nor
normalization of `q` has to be supplied. Positivity on `1, …, N` follows
from the mass bound and nonnegativity of `s`. -/
theorem triple_le_volume_tails {q : ℕ → ℝ} (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x)
    (hmass : ∀ m ∈ Icc 1 N, (∑ x, s m x) ≤ (m : ℝ) * q m) :
    triple (total N s) (total N s) (total N s) ≤
      3 * ∑ j ∈ Icc 1 N, volumeTail N q j * energy (tail N s j) := by
  have hq (m : ℕ) (hm : m ∈ Icc 1 N) : 0 ≤ q m :=
    nonneg_of_mul_nonneg_right ((sum_nonneg fun x _ => hs m hm x).trans (hmass m hm))
      (Nat.cast_pos.mpr (mem_Icc.mp hm).1)
  exact (triple_le_minimum hs).trans (mul_le_mul_of_nonneg_left
    ((minimum_le_volume_sum hs hmass).trans (volume_sum_le_tails hs hq)) (by norm_num))

/-- Formula (4) in the coordinates of `PercolationIR.triangleTerm`. -/
theorem triangle_le_volume_tails {q : ℕ → ℝ} (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x)
    (hmass : ∀ m ∈ Icc 1 N, (∑ x, s m x) ≤ (m : ℝ) * q m) :
    (∑ xy : G × G, triangleTerm (total N s) xy) ≤
      3 * ∑ j ∈ Icc 1 N, volumeTail N q j * energy (tail N s j) := by
  rw [triangle_eq_triple]
  exact triple_le_volume_tails hs hmass

/-- Kernel-only version of (4). The sole data hypothesis is `sₘ(x) ≥ 0` on
the labels in the sum. Each `Fⱼ` is computed as `∑ m ≥ j, (∑ x, sₘ(x)) / m`. -/
theorem triangle_le_kernel_tails (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x) :
    (∑ xy : G × G, triangleTerm (total N s) xy) ≤
      3 * ∑ j ∈ Icc 1 N, volumeTail N (kernelWeight s) j * energy (tail N s j) :=
  triangle_le_volume_tails hs fun _ hm => (kernelWeight_mass (mem_Icc.mp hm).1).symm.le

/-- For external `F`, it suffices to dominate the *tails* of the recovered
weights. No pointwise control on the differences `F j - F (j+1)` is needed. -/
theorem triangle_le_of_tail_bound {F : ℕ → ℝ} (hs : ∀ m ∈ Icc 1 N, ∀ x, 0 ≤ s m x)
    (hF : ∀ j ∈ Icc 1 N, volumeTail N (kernelWeight s) j ≤ F j) :
    (∑ xy : G × G, triangleTerm (total N s) xy) ≤
      3 * ∑ j ∈ Icc 1 N, F j * energy (tail N s j) := by
  refine (triangle_le_kernel_tails hs).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hF j hj) (energy_nonneg _)

end PercolationIR.VolumeOrder
