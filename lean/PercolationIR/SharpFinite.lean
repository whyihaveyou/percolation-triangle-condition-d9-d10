import PercolationIR.SharpResample
import PercolationIR.SharpEmbed

/-! The finite-set differential inequality for arbitrary finite graphs and
arbitrary target sets. All probabilities are computed by finite sums. -/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace PercolationIR.SharpFinite
open FirstEdgeFinite FiniteRusso SharpPivot SharpEmbed
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem differentiable_hit (G : SimpleGraph V) (a : V) (B : Set V) :
    Differentiable ℝ (fun r => prob r (hit G a B)) := by
  have e : (fun r => prob r (hit G a B)) =
      (fun r => expect r (fun ω => if hit G a B ω then 1 else 0)) :=
    funext fun r => (expect_indicator r (hit G a B)).symm
  rw [e]
  exact fun r => (hasDerivAt_expect r _).differentiableAt

/-- Summation over the admissible fibres counts every failure once. -/
theorem failure (G : SimpleGraph V) (a : V) (B : Set V) (p : ℝ) :
    1 - prob p (hit G a B) = ∑ S ∈ admissible a B, prob p (fun ω => safe G B ω = S) := by
  rw [sub_eq_iff_eq_add, ← prob_univ (E := Sym2 V) p]
  simp only [prob]
  rw [Finset.sum_comm (s := admissible a B), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h : safe G B ω ∈ admissible a B ↔ ¬ hit G a B ω := by
    rw [mem_admissible, and_iff_left (safe_disjoint G B ω)]
    rfl
  by_cases hx : hit G a B ω
  · have hz : ∀ S ∈ admissible a B, safe G B ω ≠ S := by
      rintro _ hs rfl
      exact (h.mp hs) hx
    simp [hx]
    exact Finset.sum_eq_zero fun S hs => ite_eq_right (hz S hs)
  · simp only [ite_true, ite_eq_right hx, add_zero]
    symm
    refine (Finset.sum_eq_single_of_mem (safe G B ω) (h.mpr hx) ?_).trans ?_
    · intro S _ hS
      exact ite_eq_right (Ne.symm hS)
    · simp

/-- Exact weighted Russo identity. Zero-probability fibres are harmless. -/
theorem weighted (G : SimpleGraph V) (a : V) (B : Set V) (p : ℝ) :
    p * (1 - p) * deriv (fun r => prob r (hit G a B)) p =
      ∑ S ∈ admissible a B, prob p (fun ω => safe G B ω = S) * phi G a S p := by
  rw [mul_assoc, russo_hit_admissible, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [SharpResample.prob_safe_inside, ← Finset.mul_sum]
  rw [mul_left_comm]
  rfl

/-- The finite-set lower bound in the Bernoulli parameter. -/
theorem differential (G : SimpleGraph V) (a : V) (B : Set V) (p : unitInterval)
    (h : ∀ S ∈ admissible a B, 1 ≤ phi G a S p) :
    1 - prob p (hit G a B) ≤ (p:ℝ) * (1-p) * deriv (fun r => prob r (hit G a B)) p := by
  rw [failure, weighted]
  exact Finset.sum_le_sum fun S hS => le_mul_of_one_le_right
    (prob_nonneg p.property.1 p.property.2 _) (h S hS)

end PercolationIR.SharpFinite
