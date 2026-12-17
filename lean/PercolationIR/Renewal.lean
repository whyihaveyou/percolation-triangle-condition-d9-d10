import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Abel

/-!
# Signed renewal expansions

See `proofs/renewal-audit-2026-12-16.md`, (S), (D), (T). The state equation
`P = Y - T P` and the directional decomposition (D) are inputs. `A` evaluates
at the first branch's state `a`, and `D` includes the fixed edge's factor `p`.
The finite identities need only linearity. The final section uses exit-mass
bounds at fixed `p`, with `C = p * χ` in the application.
-/

open Filter Topology
noncomputable section
namespace PercolationIR.Renewal

variable {𝕜 : Type*} [Ring 𝕜]

section Expansion

variable {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The truncation includes order `m`. -/
def partialSum (T : Module.End 𝕜 E) (Y : E) (m : ℕ) : E :=
  ∑ r ∈ Finset.range (m + 1), (-1 : 𝕜) ^ r • (T ^ r) Y

/-- Signed remainder in (S), beginning at order `m + 1`. -/
def remainder (T : Module.End 𝕜 E) (P : E) (m : ℕ) : E :=
  (-1 : 𝕜) ^ (m + 1) • (T ^ (m + 1)) P

/-- (S) follows by telescoping the signed iterates of the state equation. -/
theorem alternating_expansion {T : Module.End 𝕜 E} {P Y : E} (hP : P = Y - T P) (m : ℕ) :
    P = partialSum T Y m + remainder T P m := by
  let f (r : ℕ) := (-1 : 𝕜) ^ r • (T ^ r) P
  have hY : Y = P + T P := (eq_sub_iff_add_eq.mp hP).symm
  have step (r : ℕ) : (-1 : 𝕜) ^ r • (T ^ r) Y = f r - f (r + 1) := by
    simp only [f, hY, map_add, smul_add, pow_succ, Module.End.mul_apply,
      mul_neg_one, neg_smul, sub_neg_eq_add]
  unfold partialSum
  simp_rw [step]
  rw [Finset.sum_range_sub']
  simp [f, remainder]

/-- At total order `r + 1`, the fixed-edge branch has just `r` internal steps. -/
def directionSum (T : Module.End 𝕜 E) (A D : E →ₗ[𝕜] F) (Y : E) (m : ℕ) : F :=
  A Y + ∑ r ∈ Finset.range m, (-1 : 𝕜) ^ (r + 1) •
    (A ((T ^ (r + 1)) Y) + D ((T ^ r) Y))

/-- Shifting the second branch by one makes both coefficients carry the same sign. -/
theorem directionSum_eq_sub (T : Module.End 𝕜 E) (A D : E →ₗ[𝕜] F) (Y : E)
    {m : ℕ} (hm : 1 ≤ m) :
    directionSum T A D Y m = A (partialSum T Y m) - D (partialSum T Y (m - 1)) := by
  unfold directionSum partialSum
  rw [Nat.sub_add_cancel hm, Finset.sum_range_succ' _ m]
  simp only [map_add, map_sum, map_smul, pow_zero, one_smul, Module.End.one_apply]
  simp only [smul_add, Finset.sum_add_distrib, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib]
  abel

/-- (D) with (S) at orders `m` and `m - 1` gives exactly the subtraction in (T). -/
theorem direction_expansion {T : Module.End 𝕜 E} {A D : E →ₗ[𝕜] F} {P Y : E}
    {t te t0 : F} {μ : 𝕜} (hP : P = Y - T P) (hD : t - te = A P + μ • t0 - D P)
    {m : ℕ} (hm : 1 ≤ m) :
    t - te = directionSum T A D Y m + μ • t0 +
      (A (remainder T P m) - D (remainder T P (m - 1))) := by
  rw [hD, directionSum_eq_sub T A D Y hm, congrArg A (alternating_expansion hP m),
    congrArg D (alternating_expansion hP (m - 1)), map_add, map_add]
  abel

end Expansion

section ExitBounds

variable {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]
variable {T : Module.End 𝕜 E} {A D : E →ₗ[𝕜] F} {P Y : E} {C : ℝ}

/-- The sign disappears after taking the norm of either observed branch. -/
theorem norm_map_remainder (T : Module.End 𝕜 E) (A : E →ₗ[𝕜] F) (P : E) (m : ℕ) :
    ‖A (remainder T P m)‖ = ‖A ((T ^ (m + 1)) P)‖ := by
  rw [remainder, map_smul]
  rcases neg_one_pow_eq_or 𝕜 (m + 1) with h | h <;> simp [h]

/-- Triangle bound for (T) in terms of the two last exit masses at the given order. -/
theorem norm_direction_remainder_le {m : ℕ} (hm : 1 ≤ m) {a d : ℝ}
    (ha : ‖A ((T ^ (m + 1)) P)‖ ≤ C * a) (hd : ‖D ((T ^ m) P)‖ ≤ C * d) :
    ‖A (remainder T P m) - D (remainder T P (m - 1))‖ ≤ C * (a + d) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_map_remainder, norm_map_remainder, Nat.sub_add_cancel hm, mul_add]
  exact add_le_add ha hd

/-- Summability of the last exit masses suffices even without continuity of `A` or `T`. -/
theorem map_remainder_tendsto_zero {a : ℕ → ℝ} (ha : Summable a)
    (bound : ∀ m, ‖A ((T ^ (m + 1)) P)‖ ≤ C * a m) :
    Tendsto (fun m => A (remainder T P m)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun m => C * a m)
  · intro m
    rw [norm_map_remainder]
    exact bound m
  · simpa only [mul_zero] using ha.tendsto_atTop_zero.const_mul C

/-- Vanishing of (T). Each exit mass is indexed by its own internal truncation order. -/
theorem direction_remainder_tendsto_zero {a d : ℕ → ℝ} (ha : Summable a) (hd : Summable d)
    (boundA : ∀ m, ‖A ((T ^ (m + 1)) P)‖ ≤ C * a m)
    (boundD : ∀ m, ‖D ((T ^ (m + 1)) P)‖ ≤ C * d m) :
    Tendsto (fun m => A (remainder T P m) - D (remainder T P (m - 1))) atTop (𝓝 0) := by
  have hA := map_remainder_tendsto_zero ha boundA
  have hD := (map_remainder_tendsto_zero hd boundD).comp (tendsto_sub_atTop_nat 1)
  simpa only [Function.comp_def, sub_zero] using hA.sub hD

/-- Passing to the limit in the finite directional expansion only uses `m ≥ 1` eventually. -/
theorem directionSum_tendsto {t te t0 : F} {μ : 𝕜} (hP : P = Y - T P)
    (hD : t - te = A P + μ • t0 - D P)
    (hR : Tendsto (fun m => A (remainder T P m) - D (remainder T P (m - 1))) atTop (𝓝 0)) :
    Tendsto (fun m => directionSum T A D Y m + μ • t0) atTop (𝓝 (t - te)) := by
  have h := (tendsto_const_nhds (x := t - te)).sub hR
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact sub_eq_iff_eq_add.mpr (direction_expansion hP hD hm)

end ExitBounds

section StateLimit

variable {E : Type*} [SeminormedAddCommGroup E] [Module 𝕜 E]
variable {T : Module.End 𝕜 E} {P Y : E}

/-- Vanishing of (S) under the unprojected last exit bound. -/
theorem remainder_tendsto_zero {a : ℕ → ℝ} {C : ℝ} (ha : Summable a)
    (bound : ∀ m, ‖(T ^ (m + 1)) P‖ ≤ C * a m) :
    Tendsto (remainder T P) atTop (𝓝 0) :=
  map_remainder_tendsto_zero (T := T) (P := P) (A := LinearMap.id) ha bound

/-- The alternating partial sums in (S) converge to the given solution. -/
theorem partialSum_tendsto (hP : P = Y - T P) (hR : Tendsto (remainder T P) atTop (𝓝 0)) :
    Tendsto (partialSum T Y) atTop (𝓝 P) := by
  have h := (tendsto_const_nhds (x := P)).sub hR
  rw [sub_zero] at h
  exact h.congr fun m => sub_eq_iff_eq_add.mpr (alternating_expansion hP m)

end StateLimit
end PercolationIR.Renewal
