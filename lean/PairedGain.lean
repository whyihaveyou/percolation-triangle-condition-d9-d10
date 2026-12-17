import PercolationIR.Paired
import PercolationIR.Certificates
import PercolationIR.SpatialWindow
import PercolationIR.KernelFourier

/-!
# Strict Fourier gain for the common paired test

`triangle-paper/paired.tex`, scalar part of the proof, and `frequencies.tex`.
The data below start at the signed orbit rows after paired inversion.  We
prove the estimates for their infinite sums. The matrix representation
and the construction of the orbit rows remain inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Topology
namespace PercolationIR.PairedGain

/-- The moment entries and the cutoff `P` come from the same paired row. -/
structure Test where
  data : PairedData ℝ
  c : ℝ
  y : ℝ
  m : ℝ
  h : ℝ
  lo : ℝ
  hi : ℝ

namespace Test
variable (b : Test)
def n := b.data.n
def P := b.data.P
def E := b.data.X.1.1
def M := b.data.X.2.1
def S := b.data.X.2.2.2
def x₀ := b.E + b.M
def A := b.y * (b.P / (1-b.P^2))
def R := (b.n-1)*b.P*b.x₀/(1-b.P)
def coeff := b.A*(b.n-1)*(1-b.m)+b.A^2*b.c
def δ := b.hi/2
def cap := b.y*(1+b.x₀)/(1+b.x₀+b.δ)

/-- `Margins` reuses the affine tests of `Certificates`, with the new
paired inputs, including the full negative second moment. -/
structure Checked : Prop where
  hn : 1 ≤ b.n
  hc : 0 ≤ b.c
  hm : 0 ≤ b.m
  hy : 0 < b.y
  hp : b.P < 1
  hh : b.h ≤ 1-b.m
  hx₀ : 0 ≤ b.x₀
  hx : b.x₀ < 1
  hz : (b.n-1)*b.P*b.x₀ < b.n*b.m
  hd : 0 < b.δ
  hdlo : b.δ ≤ b.lo
  margins : Margins b.n b.c b.y b.m b.A b.h b.P (1/(1-b.m)) (1+b.E)
    b.E b.S b.R (1+b.x₀) b.lo b.hi
end Test

def row9 : Test := ⟨pairedNine ℝ, 18/8, 1.299, 0.05850511, 0.54, 0.02770, 0.03496⟩
def row10 : Test := ⟨pairedTen ℝ, 20/9, 1.29, 0.05241, 0.5, 0.11771, 0.04157⟩

set_option maxHeartbeats 1200000 in
theorem checked_nine : row9.Checked := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [Test.n, Test.P, Test.x₀, Test.E, Test.M, Test.δ, row9, pairedNine]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Test.A, Test.P, row9, pairedNine]
  · norm_num [Test.A, Test.n, Test.P, row9, pairedNine]
  · norm_num [Test.P, row9, pairedNine]
  · norm_num [lowMargin, Test.A, Test.n, Test.P, Test.E, Test.S, row9, pairedNine]
  intro g hg hg'
  constructor <;> apply high_all hg hg' <;>
    norm_num [highMargin, Test.R, Test.n, Test.P, Test.x₀, Test.E, Test.M, row9, pairedNine]

set_option maxHeartbeats 1200000 in
theorem checked_ten : row10.Checked := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num [Test.n, Test.P, Test.x₀, Test.E, Test.M, Test.δ, row10, pairedTen]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Test.A, Test.P, row10, pairedTen]
  · norm_num [Test.A, Test.n, Test.P, row10, pairedTen]
  · norm_num [Test.P, row10, pairedTen]
  · norm_num [lowMargin, Test.A, Test.n, Test.P, Test.E, Test.S, row10, pairedTen]
  intro g hg hg'
  constructor <;> apply high_all hg hg' <;>
    norm_num [highMargin, Test.R, Test.n, Test.P, Test.x₀, Test.E, Test.M, row10, pairedTen]

theorem cap_nine : row9.cap < 1.278338 := by
  norm_num [Test.cap, Test.δ, Test.x₀, Test.E, Test.M, row9, pairedNine]

theorem cap_ten : row10.cap < 1.265305 := by
  norm_num [Test.cap, Test.δ, Test.x₀, Test.E, Test.M, row10, pairedTen]

variable {b : Test} {p μ g : ℝ} {ι κ : Type*}

/-- A signed group after splitting into nonnegative orbit masses. `T` is
an exit count, `C` the mean cosine, `Q` the real mean of `w Z_I` in the
notation of `frequencies.tex`, and `ρ` the squared displacement. -/
structure Row (ι : Type*) where
  w : ι → ℝ
  T : ι → ℝ
  C : ι → ℝ
  Q : ι → ℝ
  ρ : ι → ℝ

namespace Row
variable (u : Row ι)
def mass := ∑' i, u.w i
def num := ∑' i, u.w i * u.C i
def count := ∑' i, u.w i * u.T i
def exitSum := ∑' i, u.w i * u.Q i
def second := ∑' i, u.w i * u.ρ i

def cost (g μ a : ℝ) := g*u.num + a*(u.exitSum - (1-g-μ)*u.count)

/-- Raw modulus bounds before summation. No Fourier gain is assumed. -/
structure Valid (b : Test) (μ M : ℝ) : Prop where
  hw : ∀ i, 0 ≤ u.w i
  hs : Summable u.w
  hm : u.mass ≤ M
  ht : ∀ i, 0 ≤ u.T i
  ht' : ∀ i, u.T i ≤ b.n-1
  hc : ∀ i, |u.C i| ≤ 1
  hq : ∀ i, |u.Q i| ≤ (1+μ)*u.T i

/-- The centered orbit comparison is required only on the low branch. -/
def Low (b : Test) (g μ : ℝ) : Prop :=
  ∀ i, ∃ X H : ℝ, Phase b.n b.c g μ (u.T i) X H ∧ X ≤ u.ρ i ∧
    u.C i = 1-g*X ∧ u.Q i = (1-g-μ)*u.T i + g*H

variable {u : Row ι} {M : ℝ}
namespace Valid

theorem mass_nonneg (hu : u.Valid b μ M) : 0 ≤ u.mass := tsum_nonneg hu.hw

theorem count_sum (hu : u.Valid b μ M) : HasSum (fun i => u.w i * u.T i) u.count := by
  apply Summable.hasSum
  refine (hu.hs.mul_right (b.n-1)).of_norm_bounded fun i => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (hu.hw i) (hu.ht i))]
  exact mul_le_mul_of_nonneg_left (hu.ht' i) (hu.hw i)

theorem count_bounds (hu : u.Valid b μ M) (hn : 1 ≤ b.n) :
    0 ≤ u.count ∧ u.count ≤ (b.n-1)*M := by
  refine ⟨tsum_nonneg fun i => mul_nonneg (hu.hw i) (hu.ht i), ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu.hm (sub_nonneg.mpr hn))
  refine hasSum_le (fun i => ?_) hu.count_sum (hu.hs.hasSum.mul_left _)
  rw [mul_comm (b.n-1)]
  exact mul_le_mul_of_nonneg_left (hu.ht' i) (hu.hw i)

theorem num_sum (hu : u.Valid b μ M) : HasSum (fun i => u.w i * u.C i) u.num := by
  apply Summable.hasSum
  refine hu.hs.of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.hw i)]
  exact mul_le_of_le_one_right (hu.hw i) (hu.hc i)

theorem num_bound (hu : u.Valid b μ M) : |u.num| ≤ M := by
  refine le_trans ?_ hu.hm
  rw [← Real.norm_eq_abs, num]
  refine (norm_tsum_le_tsum_norm hu.num_sum.summable.norm).trans ?_
  refine hu.num_sum.summable.norm.tsum_le_tsum (fun i => ?_) hu.hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.hw i)]
  exact mul_le_of_le_one_right (hu.hw i) (hu.hc i)

theorem exit_sum (hu : u.Valid b μ M) : HasSum (fun i => u.w i * u.Q i) u.exitSum := by
  apply Summable.hasSum
  refine (hu.count_sum.summable.mul_left (1+μ)).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.hw i), mul_left_comm (1+μ)]
  exact mul_le_mul_of_nonneg_left (hu.hq i) (hu.hw i)

theorem exit_bound (hu : u.Valid b μ M) : |u.exitSum| ≤ (1+μ)*u.count := by
  rw [← Real.norm_eq_abs, exitSum]
  refine (norm_tsum_le_tsum_norm hu.exit_sum.summable.norm).trans ?_
  refine hasSum_le (fun i => ?_) hu.exit_sum.summable.norm.hasSum (hu.count_sum.mul_left _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.hw i), mul_left_comm (1+μ)]
  exact mul_le_mul_of_nonneg_left (hu.hq i) (hu.hw i)

theorem cost_sum (hu : u.Valid b μ M) (g a : ℝ) :
    HasSum (fun i => u.w i * (g*u.C i + a*(u.Q i - (1-g-μ)*u.T i))) (u.cost g μ a) := by
  refine ((hu.num_sum.mul_left g).add
    ((hu.exit_sum.sub (hu.count_sum.mul_left (1-g-μ))).mul_left a)).congr_fun ?_
  intro i
  ring

end Valid
end Row

/-- Parameter order in the fixed subcritical window. -/
structure Window (b : Test) (p μ : ℝ) : Prop extends b.Checked where
  hmμ : b.m ≤ μ
  hμp : μ ≤ p
  hpP : p ≤ b.P

namespace Window
variable (e : Window b p μ)
include e

theorem mu_nonneg : 0 ≤ μ := e.hm.trans e.hmμ
theorem p_nonneg : 0 ≤ p := e.mu_nonneg.trans e.hμp
theorem mu_le : μ ≤ b.P := e.hμp.trans e.hpP
theorem mu_lt : μ < 1 := e.mu_le.trans_lt e.hp
theorem m_lt : b.m < 1 := e.hmμ.trans_lt e.mu_lt

theorem den : 0 < 1-μ^2 := by
  nlinarith only [e.mu_nonneg, e.mu_lt, mul_pos (sub_pos.mpr e.mu_lt)
    (show 0 < 1+μ by linarith only [e.mu_nonneg])]

theorem fraction : p/(1-μ^2) ≤ b.P/(1-b.P^2) := by
  have hP := e.p_nonneg.trans e.hpP
  have hd : 0 < 1-b.P^2 := by
    nlinarith only [mul_pos (sub_pos.mpr e.hp) (show 0 < 1+b.P by linarith only [hP])]
  exact div_le_div₀ hP e.hpP hd (sub_le_sub_left (pow_le_pow_left₀ e.mu_nonneg e.mu_le 2) _)

theorem scale : 0 ≤ b.y*(p/(1-μ^2)) ∧ b.y*(p/(1-μ^2)) ≤ b.A :=
  ⟨mul_nonneg e.hy.le (div_nonneg e.p_nonneg e.den.le),
    mul_le_mul_of_nonneg_left e.fraction e.hy.le⟩

theorem coeff_nonneg : 0 ≤ b.coeff := by
  exact add_nonneg (mul_nonneg (mul_nonneg (e.scale.1.trans e.scale.2) (sub_nonneg.mpr e.hn))
    (sub_nonneg.mpr e.m_lt.le)) (mul_nonneg (sq_nonneg _) e.hc)

/-- The two endpoint coefficients bracket the actual coefficient. -/
theorem free_coeff : b.n*b.m ≤ b.n*μ/(1-μ^2) ∧ b.n*μ/(1-μ^2) ≤ b.n*b.P/(1-b.P^2) := by
  have hn : 0 ≤ b.n := zero_le_one.trans e.hn
  constructor
  · apply (le_div_iff₀ e.den).mpr
    exact (mul_le_of_le_one_right (mul_nonneg hn e.hm) (sub_le_self _ (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left e.hmμ hn)
  · rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ e.fraction) hn
    exact (div_le_div_iff_of_pos_right e.den).mpr e.hμp

/-- The switch at `g = 1-m` is included. The comparison is made after
increasing the bracket, so no sign is lost at intermediate frequencies. -/
theorem free_upper (g : ℝ) : b.n*μ/(1-μ^2)*(1-g-μ) ≤
    max (b.n*b.P/(1-b.P^2)*(1-g-b.m)) (b.n*b.m*(1-g-b.m)) := by
  have ha := (mul_nonneg (zero_le_one.trans e.hn) e.hm).trans e.free_coeff.1
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left e.hmμ (1-g)) ha).trans ?_
  rcases le_total 0 (1-g-b.m) with h | h
  · exact le_max_of_le_left (mul_le_mul_of_nonneg_right e.free_coeff.2 h)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_right e.free_coeff.1 h)

end Window

variable {u : Row ι} {v : Row κ}

/-- Low-frequency positive group. Centering the exit phases before taking
the infinite sum avoids any requirement on a series divided by `g`. -/
theorem positive_cost (e : Window b p μ) (hg : 0 ≤ g) (h : g ≤ b.h)
    (hu : u.Valid b μ b.E) (lu : u.Low b g μ) :
    u.cost g μ (b.y*(p/(1-μ^2))) ≤ g*(1+b.A*b.c/(1-b.h-b.P))*b.E := by
  have hd := e.margins.2.2.1
  have hd' : 1-b.h-b.P ≤ 1-g-μ := by linarith only [h, e.mu_le]
  have hA := e.scale.1.trans e.scale.2
  have hK := div_nonneg (mul_nonneg hA e.hc) hd.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu.hm (mul_nonneg hg (add_nonneg zero_le_one hK)))
  refine hasSum_le (fun i => ?_) (hu.cost_sum g _) (hu.hs.hasSum.mul_left _)
  obtain ⟨X,H,ph,_,hC,hQ⟩ := lu i
  have hH := even_exit ph e.hc hg hd hd'
  have hk : b.y*(p/(1-μ^2))*H ≤ b.A*b.c/(1-b.h-b.P) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hH e.scale.1).trans
      (mul_le_mul_of_nonneg_right e.scale.2 (div_nonneg e.hc hd.le))
  rw [mul_comm _ (u.w i)]
  apply mul_le_mul_of_nonneg_left _ (hu.hw i)
  rw [hC,hQ]
  linarith only [mul_le_mul_of_nonneg_left hk hg, mul_nonneg (sq_nonneg g) ph.2.2.1]

/-- For the negative group only its second moment is charged in the low
comparison. The mass of this group still enters the all-mode bounds. -/
theorem negative_cost (e : Window b p μ) (hg : 0 ≤ g) (h : g ≤ b.h)
    (hv : v.Valid b μ b.M) (lv : v.Low b g μ)
    (hs : Summable fun i => v.w i * v.ρ i) (hm : v.second ≤ b.S) :
    -v.cost g μ (b.y*(p/(1-μ^2))) ≤ g*b.coeff*b.S := by
  have hd' : 1-b.h-b.P ≤ 1-g-μ := by linarith only [h, e.mu_le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_nonneg hg e.coeff_nonneg))
  refine hasSum_le (fun i => ?_) (hv.cost_sum g _).neg (hs.hasSum.mul_left _)
  obtain ⟨X,H,ph,hX,hC,hQ⟩ := lv i
  have hk : -1+g*X-b.y*(p/(1-μ^2))*H ≤ b.coeff*v.ρ i :=
    (odd_exit ph e.hc hg e.hmμ e.scale.1 e.scale.2 (e.margins.1.trans hd')
      e.margins.2.1).trans (mul_le_mul_of_nonneg_left hX e.coeff_nonneg)
  rw [← mul_neg, mul_left_comm _ (v.w i)]
  apply mul_le_mul_of_nonneg_left _ (hv.hw i)
  rw [hC,hQ]
  linarith only [mul_le_mul_of_nonneg_left hk hg]

/-- `N`, the Fourier coefficient `F` multiplying `f`, and the value at
zero computed from the same counts and masses. -/
def numerator (u : Row ι) (v : Row κ) := 1 + u.num - v.num

def feedback (b : Test) (p μ g : ℝ) (u : Row ι) (v : Row κ) :=
  b.n*μ/(1-μ^2)*(1-g-μ) + p/(1-μ^2)*(u.exitSum-v.exitSum)

def atZero (b : Test) (p μ : ℝ) (u : Row ι) (v : Row κ) :=
  (b.n*μ + p*(u.count-v.count))/(1+μ)

/-- The same numerator bound works below and above the cutoff. -/
theorem numerator_bounds (hu : u.Valid b μ b.E) (hv : v.Valid b μ b.M) :
    1-b.x₀ ≤ numerator u v ∧ numerator u v ≤ 1+b.x₀ := by
  unfold numerator Test.x₀
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu.num_bound
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv.num_bound
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem positive_identity {F f N : ℝ} (hN : 0 < N) (hf : 0 ≤ f)
    (he : (1-F)*f = N) : 0 < f ∧ 0 < 1-F := by
  have h := pos_of_mul_pos_left (he.symm ▸ hN : 0 < (1-F)*f) hf
  exact ⟨pos_of_mul_pos_right (he.symm ▸ hN : 0 < (1-F)*f) h.le, h⟩

/-- Absolute exit-count budget at zero, before cancellation of the two groups. -/
theorem count_budget (e : Window b p μ) (hu : u.Valid b μ b.E) (hv : v.Valid b μ b.M) :
    p*(u.count+v.count) ≤ (b.n-1)*b.P*b.x₀ := by
  obtain ⟨ha,ha'⟩ := hu.count_bounds e.hn
  obtain ⟨hb,hb'⟩ := hv.count_bounds e.hn
  have hm : u.count+v.count ≤ (b.n-1)*b.x₀ := by
    rw [Test.x₀, mul_add]
    exact add_le_add ha' hb'
  calc
    _ ≤ b.P*((b.n-1)*b.x₀) := mul_le_mul e.hpP hm (add_nonneg ha hb) (e.p_nonneg.trans e.hpP)
    _ = _ := by ring

/-- The sign and strict upper bound at zero come from the count budget and
its scalar identity, with no lower bound on susceptibility as an input. -/
theorem zero_bounds {f₀ : ℝ} (e : Window b p μ) (hu : u.Valid b μ b.E) (hv : v.Valid b μ b.M)
    (hf₀ : 0 ≤ f₀) (he₀ : (1-atZero b p μ u v)*f₀ = 1+u.mass-v.mass) :
    0 < atZero b p μ u v ∧ atZero b p μ u v < 1 := by
  constructor
  · unfold atZero
    refine div_pos ?_ (by linarith only [e.mu_nonneg])
    have hn := mul_le_mul_of_nonneg_left e.hmμ (zero_le_one.trans e.hn)
    have hc := mul_nonneg e.p_nonneg (hu.count_bounds e.hn).1
    linarith only [count_budget e hu hv, e.hz, hn, hc]
  · have hx := e.hx
    unfold Test.x₀ at hx
    have hN : 0 < 1+u.mass-v.mass := by
      linarith only [hx, hu.mass_nonneg, hu.hm, hv.hm]
    exact sub_pos.mp (positive_identity hN hf₀ he₀).2

/-- The correction by `1-F(0)` must be retained when `g` is small. This
version has been multiplied by `g` and also holds at zero. -/
theorem zero_correction {m F₀ : ℝ} (hg : 0 ≤ g) (hgm : g ≤ 1-m)
    (hm : m ≤ μ) (hμ : μ < 1) (hF : 0 ≤ F₀) (hF' : F₀ ≤ 1) :
    g*(1/(1-m)) ≤ 1-F₀ + g*(F₀/(1-μ)) := by
  have ht := sub_pos.mpr (hm.trans_lt hμ)
  have h₁ : g*(1/(1-m)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one ht).mpr hgm
  have h₂ := one_div_le_one_div_of_le (sub_pos.mpr hμ) (sub_le_sub_left hm 1)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hF)
  rw [show F₀/(1-μ) = F₀*(1/(1-μ)) by ring]
  linarith only [h₃, mul_nonneg (sub_nonneg.mpr hF') (sub_nonneg.mpr h₁)]

/-- Cancellation of the zero-frequency exit counts in the *whole* scalar
expression. This identity precedes the separate estimates on the signs. -/
theorem centered_identity (e : Window b p μ) (g : ℝ) (u : Row ι) (v : Row κ) :
    b.y*(1-feedback b p μ g u v) - g*numerator u v =
    b.y*(1-atZero b p μ u v + g*(atZero b p μ u v/(1-μ))) - g -
      u.cost g μ (b.y*(p/(1-μ^2))) + v.cost g μ (b.y*(p/(1-μ^2))) := by
  have h₁ : 0 < 1+μ := by linarith only [e.mu_nonneg]
  have h₂ := sub_pos.mpr e.mu_lt
  unfold feedback numerator atZero Row.cost
  rw [show 1-μ^2 = (1-μ)*(1+μ) by ring]
  field_simp
  ring

/-- The signed excess on the entire low interval, in the normalization
that is continuous through `g = 0`. -/
theorem low_margin {f₀ : ℝ} (e : Window b p μ) (hg : 0 ≤ g) (h : g ≤ b.h)
    (hu : u.Valid b μ b.E) (hv : v.Valid b μ b.M)
    (hf₀ : 0 ≤ f₀) (he₀ : (1-atZero b p μ u v)*f₀ = 1+u.mass-v.mass)
    (lu : u.Low b g μ) (lv : v.Low b g μ)
    (hs : Summable fun i => v.w i * v.ρ i) (hm : v.second ≤ b.S) :
    g * lowMargin b.n b.c b.y b.m b.A (1-b.h-b.P) (1/(1-b.m)) (1+b.E) b.E b.S ≤
      b.y*(1-feedback b p μ g u v) - g*numerator u v := by
  obtain ⟨hz,hz'⟩ := zero_bounds e hu hv hf₀ he₀
  have hb := zero_correction hg (h.trans e.hh) e.hmμ e.mu_lt hz.le hz'.le
  have hp := positive_cost e hg h hu lu
  have hn := negative_cost e hg h hv lv hs hm
  rw [centered_identity e]
  unfold lowMargin
  unfold Test.coeff at hn
  linarith only [mul_le_mul_of_nonneg_left hb e.hy.le, hp, hn]

/-- High-frequency contribution of the nonconstant row, using the
uncancelled count bound. -/
theorem remainder_upper (e : Window b p μ) (hu : u.Valid b μ b.E) (hv : v.Valid b μ b.M) :
    p/(1-μ^2)*(u.exitSum-v.exitSum) ≤ b.R := by
  have h₁ : 0 < 1+μ := by linarith only [e.mu_nonneg]
  have h₂ := sub_pos.mpr e.mu_lt
  have hq : u.exitSum-v.exitSum ≤ (1+μ)*(u.count+v.count) := by
    linarith only [(abs_le.mp hu.exit_bound).2, (abs_le.mp hv.exit_bound).1]
  have hc := add_nonneg (hu.count_bounds e.hn).1 (hv.count_bounds e.hn).1
  have hB := count_budget e hu hv
  calc
    _ ≤ p/(1-μ^2)*((1+μ)*(u.count+v.count)) :=
      mul_le_mul_of_nonneg_left hq (div_nonneg e.p_nonneg e.den.le)
    _ = p*(u.count+v.count)/(1-μ) := by
      rw [show 1-μ^2 = (1-μ)*(1+μ) by ring]
      field_simp
    _ ≤ b.R := div_le_div₀ ((mul_nonneg e.p_nonneg hc).trans hB) hB (sub_pos.mpr e.hp)
      (sub_le_sub_left e.mu_le 1)

/-- Strict excess on the high interval. Both affine bounds hold on the
full interval, so there is no interpolation across a change of slope. -/
theorem high_margin (e : Window b p μ) (hg : 0 ≤ g) (h : b.h ≤ g) (hg' : g ≤ 2)
    (hu : u.Valid b μ b.E) (hv : v.Valid b μ b.M) :
    b.hi < b.y*(1-feedback b p μ g u v) - g*numerator u v := by
  obtain ⟨hl,hr⟩ := e.margins.2.2.2.2 g h hg'
  unfold highMargin at hl hr
  have hn := mul_le_mul_of_nonneg_left (numerator_bounds hu hv).2 hg
  have hk := mul_le_mul_of_nonneg_left (add_le_add (e.free_upper g) (remainder_upper e hu hv)) e.hy.le
  unfold feedback
  rcases le_total (b.n*b.P/(1-b.P^2)*(1-g-b.m)) (b.n*b.m*(1-g-b.m)) with ha | ha
  · rw [max_eq_right ha] at hk
    linarith only [hr,hn,hk]
  · rw [max_eq_left ha] at hk
    linarith only [hl,hn,hk]

/-- Data at a fixed positive mode. Only the small modes use the second
moment, the centered orbit covariance and the identity at frequency zero.
The sums in the definition of `feedback` are determined by the same rows
as the numerator. -/
structure Mode (b : Test) (p μ g f f₀ : ℝ) (u : Row ι) (v : Row κ) : Prop where
  plus : u.Valid b μ b.E
  minus : v.Valid b μ b.M
  identity : (1-feedback b p μ g u v)*f = numerator u v
  low : g ≤ b.h → (1-atZero b p μ u v)*f₀ = 1+u.mass-v.mass ∧
    u.Low b g μ ∧ v.Low b g μ ∧ (Summable fun i => v.w i * v.ρ i) ∧ v.second ≤ b.S

variable {f f₀ : ℝ}

/-- Half the outward high margin works simultaneously on both branches.
The boundary `g = h` can be handled by either lemma. -/
theorem excess (e : Window b p μ) (hg : 0 < g) (hg' : g ≤ 2) (hf₀ : 0 ≤ f₀)
    (a : Mode b p μ g f f₀ u v) :
    g*(numerator u v+b.δ) ≤ b.y*(1-feedback b p μ g u v) := by
  rcases le_total g b.h with h | h
  · obtain ⟨he,lu,lv,hs,hm⟩ := a.low h
    have hl := low_margin e hg.le h a.plus a.minus hf₀ he lu lv hs hm
    have hd := e.hdlo.trans e.margins.2.2.2.1.le
    linarith only [hl, mul_le_mul_of_nonneg_left hd hg.le]
  · have hh := high_margin e hg.le h hg' a.plus a.minus
    have hd : 2*b.δ = b.hi := by unfold Test.δ; ring
    linarith only [hh,hd,mul_le_mul_of_nonneg_right hg' e.hd.le]

/-- Ratio improvement with a common, mode-independent upper bound on N.
The scalar identity suffices even for arbitrarily small positive `g`. -/
theorem ratio {N F U y δ : ℝ} (hy : 0 ≤ y) (hδ : 0 < δ)
    (hN : 0 < N) (hU : N ≤ U) (hf : 0 ≤ f) (he : (1-F)*f = N)
    (hm : g*(N+δ) ≤ y*(1-F)) :
    g*f ≤ y*N/(N+δ) ∧ y*N/(N+δ) ≤ y*U/(U+δ) := by
  have hn := add_pos hN hδ
  have hu := add_pos (hN.trans_le hU) hδ
  constructor
  · apply (le_div_iff₀ hn).mpr
    rw [← he] at hm ⊢
    linarith only [mul_le_mul_of_nonneg_right hm hf]
  · apply (div_le_div_iff₀ hn hu).mpr
    linarith only [mul_le_mul_of_nonneg_left hU (mul_nonneg hy hδ.le)]

/-- Uniform estimate at a nonzero mode. -/
theorem mode_le (e : Window b p μ) (hg : 0 < g) (hg' : g ≤ 2)
    (hf : 0 ≤ f) (hf₀ : 0 ≤ f₀) (a : Mode b p μ g f f₀ u v) : g*f ≤ b.cap := by
  obtain ⟨hn,hu⟩ := numerator_bounds a.plus a.minus
  have hN := (sub_pos.mpr e.hx).trans_le hn
  obtain ⟨h₁,h₂⟩ := ratio e.hy.le e.hd hN hu hf a.identity (excess e hg hg' hf₀ a)
  exact h₁.trans h₂

open FourierContinuity SpatialWindow LatticeApplication SpatialContinuity BoxExhaustion

/-- Remaining model input at one parameter. The same `μ` works at all
frequencies. The orbit rows may depend on `k`. Only their scalar identities,
raw modulus bounds, phase data and paired moment budgets are needed. -/
def Representation (b : Test) (d : ℕ) (p : ℝ) : Prop :=
  ∃ μ : ℝ, b.m ≤ μ ∧ μ ≤ p ∧ ∀ k : Fin d → ℝ, 0 < 1-s k →
    ∃ (I J : Type) (u : Row I) (v : Row J),
      Mode b p μ (1-s k) (FourierContinuity.f d p k) (FourierContinuity.f d p 0) u v

variable {d : ℕ}

/-- All angular frequencies, including every representative of the zero
mode. Subcritical summability and Fourier positivity use the lattice law. -/
theorem kernel_gain (hb : b.Checked) (hp : p ≤ b.P) (hc : p < (critical d : ℝ))
    (hr : Representation b d p) : infrared d p b.cap := by
  obtain ⟨μ,hm,hpμ,hr⟩ := hr
  have e : Window b p μ := ⟨hb,hm,hpμ,hp⟩
  have hs := LatticeSharp.real_summable e.p_nonneg hc
  intro k
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_s_le_one k)
  rcases (sub_nonneg.mpr h₂).eq_or_lt with hz | hg
  · rw [← hz, zero_mul]
    have hU := add_pos_of_pos_of_nonneg zero_lt_one hb.hx₀
    exact div_nonneg (mul_nonneg hb.hy.le hU.le) (add_pos hU hb.hd).le
  · obtain ⟨I,J,u,v,ha⟩ := hr k hg
    exact mode_le e hg (by linarith only [h₁]) (KernelFourier.tsum_cos_nonneg hs k)
      (KernelFourier.tsum_cos_nonneg hs 0) ha

/-- Uniformity is obtained *before* taking the supremum. -/
theorem uniform_gain {L : ℝ} (hb : b.Checked) (hL : b.cap < L)
    (hp : p ≤ b.P) (hc : p < (critical d : ℝ)) (hr : Representation b d p) :
    infrared d p b.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f d p k) < L := by
  have h := kernel_gain hb hp hc hr
  exact ⟨h, lt_of_le_of_lt (ciSup_le (fun k => h k)) hL⟩

theorem nine (hp : p ≤ 3/50) (hc : p < (critical 9 : ℝ)) (hr : Representation row9 9 p) :
    infrared 9 p row9.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f 9 p k) < 1.278338 := by
  exact uniform_gain checked_nine cap_nine (hp.trans_eq (by norm_num [Test.P,row9,pairedNine])) hc hr

theorem ten (hp : p ≤ 0.053978375397) (hc : p < (critical 10 : ℝ))
    (hr : Representation row10 10 p) :
    infrared 10 p row10.cap ∧ (⨆ k, (1-s k)*FourierContinuity.f 10 p k) < 1.265305 :=
  uniform_gain checked_ten cap_ten hp hc hr

/-- The spatial estimate may give a different slack. Taking its minimum
with the frequency slack produces a single witness for `Estimates.gain`.
The start does not require a closed Fourier bound. -/
theorem window_gain {a : ℝ} {x : ι → Site d} {cap : ι → ℝ}
    (hb : b.Checked) (hL : b.cap < 1.30)
    (model : ∀ q ∈ Set.Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
      (q = a ∨ infrared d q 1.30) → Representation b d q)
    (space : ∀ q ∈ Set.Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
      (q = a ∨ infrared d q 1.30) → infrared d q b.cap →
      ∃ η : ℝ, 0 < η ∧ ∀ i, W d q (x i) ≤ cap i - η) :
    ∀ q ∈ Set.Icc a b.P, q < (critical d : ℝ) → (∀ i, W d q (x i) ≤ cap i) →
      (q = a ∨ infrared d q 1.30) → ∃ ε : ℝ, 0 < ε ∧ infrared d q (1.30 - ε) ∧
        ∀ i, W d q (x i) ≤ cap i - ε := by
  intro q hq hc hW hstart
  have hir := kernel_gain hb hq.2 hc (model q hq hc hW hstart)
  obtain ⟨η,hη,hs⟩ := space q hq hc hW hstart hir
  refine ⟨min (1.30-b.cap) η, lt_min (sub_pos.mpr hL) hη, ?_, ?_⟩
  · intro k
    exact (hir k).trans (by linarith only [min_le_left (1.30-b.cap) η])
  · exact fun i => (hs i).trans (sub_le_sub_left (min_le_right _ η) _)

end PercolationIR.PairedGain

#print axioms PercolationIR.PairedGain.low_margin
#print axioms PercolationIR.PairedGain.high_margin
#print axioms PercolationIR.PairedGain.nine
#print axioms PercolationIR.PairedGain.ten
#print axioms PercolationIR.PairedGain.window_gain
