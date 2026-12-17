import PercolationIR.Renewal
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Cut chains at a fixed parameter

Section 4 of `work/icm-goal-2026-12-16/referee-model4.md`. The path comparison
(8), the one-step exit count and the contact moment are inputs. The two kernels
act on different discrete spaces. Only the majorant `L` needs a row bound below
one. The endpoint space `E` can be ℝ or the Banach space of ℓ¹ endpoint rows.
-/
noncomputable section
open Filter Topology BoundedContinuousFunction
namespace PercolationIR.CutContraction

structure Kernel (S : Type*) (B : ℝ) where
  w : S → S → ℝ
  pos : ∀ s t, 0 ≤ w s t
  rows : ∀ s, Summable (w s)
  bound : ∀ s, ∑' t, w s t ≤ B

variable {S I : Type*} [TopologicalSpace S] {B ρ n p χ H : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem row (M : Kernel S B) (f : S →ᵇ E) (s : S) :
    Summable (fun t => M.w s t • f t) ∧ ‖∑' t, M.w s t • f t‖ ≤ B * ‖f‖ := by
  have h (t : S) : ‖M.w s t • f t‖ ≤ M.w s t * ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (M.pos s t)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (M.pos s t)
  have hs := (M.rows s).hasSum.mul_right ‖f‖
  exact ⟨hs.summable.of_norm_bounded h,
    (tsum_of_norm_bounded hs h).trans (mul_le_mul_of_nonneg_right (M.bound s) (norm_nonneg _))⟩

variable [DiscreteTopology S] [TopologicalSpace I] [DiscreteTopology I]

/-- Kernel action on bounded state functions with the supremum norm. -/
def Kernel.op (M : Kernel S B) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] : Module.End ℝ (S →ᵇ F) where
  toFun f := ofNormedAddCommGroupDiscrete (fun s => ∑' t, M.w s t • f t) (B * ‖f‖)
    (fun s => (row M f s).2)
  map_add' f g := by
    apply BoundedContinuousFunction.ext
    intro s
    change (∑' t, M.w s t • (f t + g t)) = (∑' t, M.w s t • f t) + ∑' t, M.w s t • g t
    simp only [smul_add, (row M f s).1.tsum_add (row M g s).1]
  map_smul' a f := by
    apply BoundedContinuousFunction.ext
    intro s
    change (∑' t, M.w s t • a • f t) = a • ∑' t, M.w s t • f t
    exact (((row M f s).1.hasSum.const_smul a).congr_fun
      fun t => smul_comm (M.w s t) a (f t)).tsum_eq

theorem Kernel.hasSum (M : Kernel S B) (f : S →ᵇ E) (s : S) :
    HasSum (fun t => M.w s t • f t) (M.op E f s) := (row M f s).1.hasSum

theorem Kernel.geometric (M : Kernel S ρ) (hρ : 0 ≤ ρ) {f : S →ᵇ E} (hf : ‖f‖ ≤ H)
    (r : ℕ) : ‖(M.op E ^ r) f‖ ≤ H * ρ ^ r := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ, ← mul_assoc]
    apply (BoundedContinuousFunction.norm_le (mul_nonneg ((norm_nonneg _).trans ih) hρ)).mpr
    intro s
    exact (row M _ s).2.trans (by rw [mul_comm ρ]; exact mul_le_mul_of_nonneg_right ih hρ)

/-- Total mass of all length-`m` cut chains. -/
def Kernel.W (T : Kernel S B) (m : ℕ) : S →ᵇ ℝ := (T.op ℝ ^ m) 1

/-- (10) with the exit indices summed into `U` before iteration. -/
theorem Kernel.W_exit (T : Kernel S B) {U : S →ᵇ ℝ} (hu : T.op ℝ 1 = p • U) (m : ℕ) :
    T.W (m+1) = p • ((T.op ℝ ^ m) U) := by
  rw [Kernel.W, pow_succ, Module.End.mul_apply, hu, map_smul]

/-- The same mass controls vector-valued endpoints without a factor per step. -/
theorem Kernel.norm_pow_le_W (T : Kernel S B) (f : S →ᵇ E) (m : ℕ) (s : S) :
    ‖((T.op E ^ m) f) s‖ ≤ T.W m s * ‖f‖ := by
  induction m generalizing s with
  | zero => simpa [Kernel.W] using f.norm_coe_le_norm s
  | succ m ih =>
    rw [Kernel.W, pow_succ', pow_succ' (T.op ℝ), Module.End.mul_apply, Module.End.mul_apply]
    refine (T.hasSum ((T.op E ^ m) f) s).norm_le_of_bounded
      ((T.hasSum (T.W m) s).mul_right ‖f‖) fun t => ?_
    rw [norm_smul, Real.norm_of_nonneg (T.pos s t), smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih t) (T.pos s t)

theorem Kernel.W_nonneg (T : Kernel S B) (m : ℕ) (s : S) : 0 ≤ T.W m s := by
  induction m generalizing s with
  | zero => exact zero_le_one
  | succ m ih =>
    rw [Kernel.W, pow_succ', Module.End.mul_apply]
    exact hasSum_le (fun t => mul_nonneg (T.pos s t) (ih t)) hasSum_zero (T.hasSum (T.W m) s)

/-- The signed last term at a single state, before taking the supremum. -/
theorem Kernel.remainder_bound (T : Kernel S B) {P : S →ᵇ E} (hP : ‖P‖ ≤ χ) (m : ℕ) (s : S) :
    ‖Renewal.remainder (T.op E) P m s‖ ≤ χ * T.W (m+1) s := by
  rw [Renewal.remainder, BoundedContinuousFunction.smul_apply, norm_smul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, mul_comm χ]
  exact (T.norm_pow_le_W P _ s).trans (mul_le_mul_of_nonneg_left hP (T.W_nonneg _ s))

/-- `U`, `Z`, `K` are row totals. `A` lists the contact indices `(a,z)`.
The exit inequality applies only at internal states. In particular it need
not hold at the ordinary initial state with its zero-length atom. -/
structure Control (T : Kernel S B) (L : Kernel I ρ) (n p χ H : ℝ) where
  hn : 1 ≤ n
  hp : 0 ≤ p
  hχ : 0 ≤ χ
  hρ : 0 ≤ ρ
  lt : ρ < 1
  K : I →ᵇ ℝ
  terminal : ‖K‖ ≤ H
  U : S →ᵇ ℝ
  Z : S →ᵇ ℝ
  exit : T.op ℝ 1 = p • U
  internal : S → Prop
  next : ∀ s t, T.w s t ≠ 0 → internal t
  count : ∀ s, internal s → U s ≤ (n-1) * Z s
  A : S → Finset I
  contact : ∀ r s, internal s → p * ((T.op ℝ ^ r) Z) s ≤ ∑ i ∈ A s, ((L.op ℝ ^ r) K) i
  moment : ∀ s, ∃ b ≤ n*p*χ^3, HasSum (fun t => T.w s t * (A t).card) b

variable {T : Kernel S B} {L : Kernel I ρ}

/-- Positivity propagates the aggregate exit count at every finite order. -/
theorem Control.exits (c : Control T L n p χ H) (r : ℕ) (s : S) (hs : c.internal s) :
    ((T.op ℝ ^ r) c.U) s ≤ (n-1) * ((T.op ℝ ^ r) c.Z) s := by
  induction r generalizing s with
  | zero => exact c.count s hs
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    refine hasSum_le (fun t => ?_) (T.hasSum _ s) ((T.hasSum _ s).mul_left (n-1))
    simp only [smul_eq_mul]
    rw [mul_left_comm (n-1)]
    by_cases h : T.w s t = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (ih t (c.next s t h)) (T.pos s t)

/-- (11) for an internal state with its own finite contact set. -/
theorem Control.W_internal (c : Control T L n p χ H) (r : ℕ) (s : S) (hs : c.internal s) :
    T.W (r+1) s ≤ (c.A s).card * ((n-1) * (H * ρ^r)) := by
  rw [T.W_exit c.exit, BoundedContinuousFunction.smul_apply, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (c.exits r s hs) c.hp).trans ?_
  rw [mul_left_comm p, mul_left_comm _ (n-1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr c.hn)
  refine (c.contact r s hs).trans ?_
  have h := L.geometric c.hρ c.terminal r
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := c.A s) fun i _ => (apply_le_norm _ i).trans h)

/-- A further cut charges the contact count to the one-step moment. This is
(2) on all states, without assuming a one-step contraction for `T`. -/
theorem Control.W_bound (c : Control T L n p χ H) (r : ℕ) (s : S) :
    T.W (r+2) s ≤ n*p*χ^3 * (n-1) * H * ρ^r := by
  obtain ⟨b, hb, hm⟩ := c.moment s
  have hd := mul_nonneg (sub_nonneg.mpr c.hn)
    (mul_nonneg ((norm_nonneg _).trans c.terminal) (pow_nonneg c.hρ r))
  rw [Kernel.W, pow_succ' _ (r+1), Module.End.mul_apply]
  refine le_trans (b := b * ((n-1) * (H * ρ^r))) ?_ ?_
  · refine hasSum_le (fun t => ?_) (T.hasSum (T.W (r+1)) s) (hm.mul_right _)
    rw [smul_eq_mul, mul_assoc]
    by_cases h : T.w s t = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (c.W_internal r t (c.next s t h)) (T.pos s t)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb hd

private theorem factor_nonneg (c : Control T L n p χ H) (r : ℕ) :
    0 ≤ n*p*χ^3 * (n-1) * H * ρ^r := by
  have h0 := mul_nonneg (mul_nonneg (zero_le_one.trans c.hn) c.hp) (pow_nonneg c.hχ 3)
  have h1 := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr c.hn)) ((norm_nonneg _).trans c.terminal)
  exact mul_nonneg h1 (pow_nonneg c.hρ r)

/-- The state supremum can be taken after the endpoint norm, e.g. ℓ¹. -/
theorem Control.power_bound (c : Control T L n p χ H) (f : S →ᵇ E) (r : ℕ) :
    ‖(T.op E ^ (r+2)) f‖ ≤ (n*p*χ^3 * (n-1) * H * ρ^r) * ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (factor_nonneg c r) (norm_nonneg f))).mpr
  exact fun s => (T.norm_pow_le_W f _ s).trans (mul_le_mul_of_nonneg_right
    (c.W_bound r s) (norm_nonneg _))

/-- Equation (2) in operator norm. -/
theorem Control.opNorm (c : Control T L n p χ H) (r : ℕ) :
    ‖(T.op E ^ (r+2)).mkContinuous _ (fun f => c.power_bound f r)‖ ≤
      n*p*χ^3 * (n-1) * H * ρ^r :=
  LinearMap.mkContinuous_norm_le _ (factor_nonneg c r) _

/-- Absolute summability for each bounded terminal or free-exit row. -/
theorem Control.summable (c : Control T L n p χ H) (f : S →ᵇ E) :
    Summable (fun m : ℕ => ‖(T.op E ^ m) f‖) := by
  rw [← summable_nat_add_iff 2]
  exact (((summable_geometric_of_lt_one c.hρ c.lt).mul_left _).mul_right ‖f‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (c.power_bound f)

theorem Control.summable_W (c : Control T L n p χ H) (s : S) :
    Summable (fun m => T.W m s) :=
  (c.summable (1 : S →ᵇ ℝ)).of_norm_bounded fun m => (T.W m).norm_coe_le_norm s

/-- (12) in the notation of `Renewal`, uniformly in the initial state. -/
theorem Control.remainder_zero (c : Control T L n p χ H) (P : S →ᵇ E) :
    Tendsto (Renewal.remainder (T.op E) P) atTop (𝓝 0) :=
  Renewal.remainder_tendsto_zero (C := 1) ((summable_nat_add_iff 1).mpr (c.summable P))
    (fun _ => by rw [one_mul])

/-- The fixed-edge branch starts one cut later. Writing its signed power
explicitly includes `m = 0`, where the subtracted term is `D P`. -/
theorem Kernel.direction_eq (T : Kernel S B) (P : S →ᵇ E) (a : S)
    (D : (S →ᵇ E) →L[ℝ] E) (m : ℕ) :
    Renewal.remainder (T.op E) P m a - D ((-1 : ℝ)^m • ((T.op E ^ m) P)) =
      (-1 : ℝ)^(m+1) • (((T.op E ^ (m+1)) P) a + D ((T.op E ^ m) P)) := by
  rw [Renewal.remainder, BoundedContinuousFunction.smul_apply, map_smul, smul_add,
    pow_succ (-1 : ℝ)]
  simp only [mul_neg_one, neg_smul, sub_eq_add_neg]

/-- Vanishing of (13) at any fixed direction. -/
theorem Control.direction_zero (c : Control T L n p χ H) (P : S →ᵇ E) (a : S)
    (D : (S →ᵇ E) →L[ℝ] E) :
    Tendsto (fun m : ℕ => (-1 : ℝ)^(m+1) •
      (((T.op E ^ (m+1)) P) a + D ((T.op E ^ m) P))) atTop (𝓝 0) := by
  have h := (c.summable P).of_norm.tendsto_atTop_zero
  have hA := ((evalCLM ℝ a : (S →ᵇ E) →L[ℝ] E).continuous.tendsto 0).comp
    (h.comp (tendsto_add_atTop_nat 1))
  have hD := (D.continuous.tendsto 0).comp h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  simpa [Function.comp_def] using (hA.add hD).norm

end PercolationIR.CutContraction
