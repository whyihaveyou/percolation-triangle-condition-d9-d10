import PercolationIR.Russo

/-! See `proofs/cavity-seed-2026-12-16.md`, equations (1)–(3).
The Green interval and the three inequalities are hypotheses, not oracle calls. -/
noncomputable section
namespace PercolationIR

def bypass (p J : ℝ) : ℝ :=
  (1-p)*(J-1) - 2*p*(1-p)/(1-p^2)*((1-p)*J+p) + p + p^2*((1-p)*(J-1)-p)

def pairs (n p J U : ℝ) : ℝ :=
  (1-p)^2/(1-p^2)^2 * (n*(n-1)*(1-p)^2*U + (-2*n^2+2*p*n*(n-1))*J +
    n^2 - n*(n-1)*((1-p)*J-1)^2)

def CavityInput (x n p L R Z : ℝ) : Prop :=
  0 < x ∧ ∃ J U ε ν S : ℝ, L ≤ J ∧ J ≤ R ∧ U ≤ Z ∧ ε ≤ bypass p J ∧
    0 ≤ ν ∧ ν = p + (1-p)*ε ∧ S ≤ pairs n p J U ∧
    x⁻¹ ≤ 1 - n*p/(1+ν) + p^2/2*S

/-- A common monotonicity argument for both seeds. -/
theorem cavity_bound {x n p ν S V T c : ℝ} (hx : 0 < x) (hn : 0 < n) (hp : 0 < p)
    (hv : 0 ≤ ν) (hv' : ν ≤ V) (hS : S ≤ T)
    (h : x⁻¹ ≤ 1 - n*p/(1+ν) + p^2/2*S)
    (hm : 1 - n*p/(1+V) + p^2/2*T < 1 / c) : c ≤ x := by
  have cmp := div_le_div_of_nonneg_left (mul_pos hn hp).le (by positivity : 0 < 1+ν)
    (add_le_add_right hv' 1)
  have sc := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ p^2/2)
  have hi : 1 / x ≤ 1 / c := by rw [one_div]; linarith only [cmp,sc,h,hm]
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr hx) hi

/-- Only the *direction* of the squared subtraction is delicate. -/
theorem pair_monotone {n p L J U Z : ℝ} (hn : 1 ≤ n) (hp : p < 1)
    (hc : -2*n^2+2*p*n*(n-1) ≤ 0) (hnn : 0 ≤ (1-p)*L-1) (hj : L ≤ J) (hu : U ≤ Z) :
    pairs n p J U ≤ pairs n p L Z := by
  have he : 0 ≤ n*(n-1) := mul_nonneg (by linarith) (sub_nonneg.mpr hn)
  have hq := sub_le_sub_right (mul_le_mul_of_nonneg_left hj (sub_pos.mpr hp).le) 1
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hq 2) he
  unfold pairs
  exact mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg he (sq_nonneg _)))
      (mul_le_mul_of_nonpos_left hj hc)) _) hs) (by positivity)

set_option maxHeartbeats 800000 in
theorem seed_nine {x : ℝ}
    (h : CavityInput x 18 (1/17) 1.067746086381 1.067746086382 1.239873031021) :
    70.90959 ≤ x := by
  obtain ⟨hx,J,U,ε,ν,S,hL,hR,hU,hε,hν,eq,hS,hx'⟩ := h
  have hv : ν ≤ 0.062970322331 := by
    unfold bypass at hε
    linarith only [hR,hε,eq]
  have ht : S ≤ 5.896367389 := by
    refine hS.trans ((pair_monotone (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hL hU).trans ?_)
    norm_num [pairs]
  exact cavity_bound hx (by norm_num) (by norm_num) hν hv ht hx' (by norm_num)

set_option maxHeartbeats 800000 in
theorem seed_ten {x : ℝ}
    (h : CavityInput x 20 (1/19) 1.05954374 1.05954375 1.20560749) : 95.63 ≤ x := by
  obtain ⟨hx,J,U,ε,ν,S,hL,hR,hU,hε,hν,eq,hS,hx'⟩ := h
  have hv : ν ≤ 0.055863 := by
    unfold bypass at hε
    linarith only [hR,hε,eq]
  have ht : S ≤ 5.340039 := by
    refine hS.trans ((pair_monotone (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hL hU).trans ?_)
    norm_num [pairs]
  exact cavity_bound hx (by norm_num) (by norm_num) hν hv ht hx' (by norm_num)

end PercolationIR
