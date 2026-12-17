import PercolationIR.Phase
import PercolationIR.Cavity

/-! Rational endpoint tests for the two rows of the paper and assembly of the seed bounds. -/
noncomputable section
namespace PercolationIR

def lowMargin (n c y m A D B N E S : ℝ) : ℝ :=
  y*B-N-A*c/D*E-(A*(n-1)*(1-m)+A^2*c)*S

def highMargin (y N R m r g : ℝ) : ℝ := y*(1-r*(1-g-m)-R)-g*N

/-- An affine lower bound is tested at the two endpoints. -/
theorem high_all {y N R m r h g b : ℝ} (hg : h ≤ g) (hg' : g ≤ 2)
    (left : b < highMargin y N R m r h) (right : b < highMargin y N R m r 2) :
    b < highMargin y N R m r g := by
  unfold highMargin at *
  rcases le_total N (y*r) with h'|h'
  · linarith only [left, mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h')]
  · linarith only [right, mul_nonneg (sub_nonneg.mpr hg') (sub_nonneg.mpr h')]

def Margins (n c y m A h P B Nb E S R N l b : ℝ) : Prop :=
  A*c ≤ 1-h-P ∧ 1/2 ≤ A*(n-1) ∧ 0 < 1-h-P ∧
  l < lowMargin n c y m A (1-h-P) B Nb E S ∧
  ∀ g : ℝ, h ≤ g → g ≤ 2 →
    b < highMargin y N R m (n*P/(1-P^2)) g ∧ b < highMargin y N R m (n*m) g

set_option maxHeartbeats 800000 in
theorem margins_nine : Margins 18 (18/8) 1.299 0.05850511 0.07822160 0.54 0.06
    1.06214065 1.03000547 0.03000547 0.24393950 0.08831590 1.08138916 0.027749 0.035027 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num [lowMargin],?_⟩
  intro g hg hg'
  constructor <;> apply high_all hg hg' <;> norm_num [highMargin]

set_option maxHeartbeats 800000 in
theorem margins_ten : Margins 20 (20/9) 1.29 0.05241 0.07013084 0.5 0.053978375397
    0.95295544 1.02708110 0.017988 0.14665105 0.07061358 1.06489928 0.009174 0.041304 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num [lowMargin],?_⟩
  intro g hg hg'
  constructor <;> apply high_all hg hg' <;> norm_num [highMargin]

/-- Apply the ratio comparison without evaluating any limiting critical Fourier series. -/
theorem infrared_of_margin {N F f y g : ℝ} (hN : 0 < N) (hf : 0 < f)
    (he : (1-F)*f = N) (hm : g*N ≤ y*(1-F)) : g*f ≤ y := by
  have hF := pos_of_mul_pos_left (he.symm ▸ hN : 0 < (1-F)*f) hf.le
  apply le_of_mul_le_mul_right _ hF
  rw [← he] at hm
  linarith only [hm]

theorem nine {χ E : ℝ → ℝ} {pc : ℝ}
    (h : WindowInput χ E pc (1/17) (3/50) 18 0.36520)
    (cav : CavityInput (χ (1/17)) 18 (1/17) 1.067746086381 1.067746086382 1.239873031021) :
    Result χ pc (1/17) (3/50) 18 0.36520 0.0599852 := nine_of_seed h (seed_nine cav)

theorem ten {χ E : ℝ → ℝ} {pc : ℝ}
    (h : WindowInput χ E pc (1/19) 0.053978375397 20 0.285)
    (cav : CavityInput (χ (1/19)) 20 (1/19) 1.05954374 1.05954375 1.20560749) :
    Result χ pc (1/19) 0.053978375397 20 0.285 0.053325 := by
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 95.63) (seed_ten cav)
  rw [one_div] at hi
  exact window h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi (by norm_num)
end PercolationIR
