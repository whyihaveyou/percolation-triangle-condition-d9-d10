import PercolationIR.Cavity

/-! Scalar budgets for the two walk-radius seeds. The chosen decimals for `a`
are exact rationals. The sixth constraint only requires an inequality. -/
namespace PercolationIR.SeedBudget

def fits (n p J a : ℝ) : Prop :=
  1 ≤ J ∧
  0 ≤ (1-p)/(1-p^2) ∧
  1 ≤ (1-p)/(1-p^2)*(J-p*(J-1)) ∧
  p*(J-1) ≤ J-1-p*J ∧
  1 ≤ (1-p)/(1-p^2)*(J-a*(J-1)) ∧
  n*a + p*(J-1-a*J) ≤ J-a*(J-1) ∧
  (1-p)/(1-p^2)*(J-1-a*J) ≤ PercolationIR.bypass p J

-- In both dimensions the sixth constraint uses the lower endpoint of J,
-- while the bypass comparison uses the upper endpoint.
theorem nine {J : ℝ} (hl : 1.067746086381 ≤ J) (hr : J ≤ 1.067746086382) :
    fits 18 (1/17) J 0.0590816 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hl]
  · norm_num
  · linarith only [hl]
  · linarith only [hl]
  · linarith only [hl]
  · linarith only [hl]
  · unfold PercolationIR.bypass
    linarith only [hr]

theorem ten {J : ℝ} (hl : 1.05954374 ≤ J) (hr : J ≤ 1.05954375) :
    fits 20 (1/19) J 0.0528105 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hl]
  · norm_num
  · linarith only [hl]
  · linarith only [hl]
  · linarith only [hl]
  · linarith only [hl]
  · unfold PercolationIR.bypass
    linarith only [hr]

end PercolationIR.SeedBudget
