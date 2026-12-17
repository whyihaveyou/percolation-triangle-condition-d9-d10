import PercolationIR.FiniteRusso
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite comparison of event probabilities by the mean log likelihood
of any positive normalized change of law. -/
noncomputable section
open scoped Classical
namespace PercolationIR.TiltScalar
open FirstEdgeFinite FiniteRusso

variable {p q : ℝ}

def cost (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1-p) * Real.log ((1-p) / (1-q))

theorem cost_le (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    cost p q ≤ (q-p)^2 / (q * (1-q)) := by
  have a := sub_pos.mpr hp'
  have b := sub_pos.mpr hq'
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le)
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos a b)) a.le))
  apply le_of_eq
  field_simp
  ring

theorem on_event {t : ℝ} (ht : 0 < t) : t ≤ 2 + 2*(t - 1 - Real.log t) := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : (0:ℝ) < 2))
  rw [Real.log_div ht.ne' (by norm_num)] at h
  linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem change (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Config E → ℝ)
    (hw : ∀ ω, 0 < w ω) (hn : ∑ ω, mass p ω * w ω = 1) (A : Config E → Prop) :
    (∑ ω, if A ω then mass p ω * w ω else 0) ≤
      2 * prob p A + 2 * expect p (fun ω => -Real.log (w ω)) := by
  have ht : ∑ ω : Config E, mass p ω = 1 := by simpa [prob] using prob_univ (E := E) p
  have hz : ∑ ω, mass p ω * (w ω - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hn, ht, sub_self]
  have hz2 := congrArg (fun x : ℝ => 2 * x) hz
  simp only [mul_zero] at hz2
  refine le_trans (b := 2 * prob p A + 2 * expect p (fun ω => -Real.log (w ω)) +
      2 * (∑ ω, mass p ω * (w ω - 1))) ?_ (by rw [hz2, add_zero])
  simp only [prob,expect,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hm := mass_nonneg hp hp' ω
  by_cases h : A ω
  · simp only [h,ite_true]
    linarith only [mul_le_mul_of_nonneg_left (on_event (hw ω)) hm]
  · simp only [ite_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hw ω)) hm]

/-- The entropy contribution of each observed bit is the same Bernoulli cost. -/
theorem bit (A : Config E → Prop) (e : E)
    (h : prob p (fun ω => ω e = true ∧ A ω) = p * prob p A) :
    expect p (fun ω => if A ω then Real.log (factor p (ω e) / factor q (ω e)) else 0) =
      prob p A * cost p q := by
  let l := Real.log ((1-p)/(1-q))
  let u := Real.log (p/q)
  calc
    _ = prob p (fun ω => ω e = true ∧ A ω) * (u-l) + prob p A * l := by
      simp only [expect, prob, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases ha : A ω <;> rcases Bool.eq_false_or_eq_true (ω e) with hω | hω <;>
        simp [hω, ha, factor, u, l]
      ring
    _ = _ := by rw [h]; unfold cost l u; ring

end PercolationIR.TiltScalar
