import PercolationIR.Endpoint

/-! One endpoint and an arbitrary subset of allowed exits. The coefficient
bound below works for the entire real interval of exit counts. -/
noncomputable section
namespace PercolationIR

/-- Reduction of the orbit variance formula. `r` counts singly occupied axes,
`t` counts exits, `v` is the population variance of the cosines. -/
theorem variance_bound {d t r g v : ℝ} (hd : 1 < d)
    (hr : 0 ≤ r) (hrt : r ≤ t) (hrc : r ≤ 2*d-t)
    (hv : 0 ≤ v) (hv' : v ≤ g*(2-g)) :
    ((2*d*t-d*r-t^2)/(d-1))*v + r*(g*(2-g)-v) ≤
      g * (2*(2*d/(d-1))*min t (2*d-t)) := by
  have hd' := sub_pos.mpr hd
  have hm := le_min hrt hrc
  have ht := hr.trans hrt
  have ht' := hr.trans hrc
  have hq : t * (2*d-t) ≤ 2*d * min t (2*d-t) := by
    rcases le_total t (2*d-t) with h|h
    · rw [min_eq_left h]; linarith only [sq_nonneg t]
    · rw [min_eq_right h]; linarith only [sq_nonneg (2*d-t)]
  have h1 : (2*d*t-d*r-t^2)/(d-1) ≤ 2*d/(d-1)*min t (2*d-t) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hd').mpr (by linarith only [hq,mul_nonneg (by linarith : 0 ≤ d) hr])
  have h2 : r ≤ 2*d/(d-1)*min t (2*d-t) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd').mpr
    linarith only [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 2*d),
      mul_nonneg (by linarith : 0 ≤ d+1) hr]
  have h3 := mul_le_mul_of_nonneg_right h1 hv
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hv')
  have h5 := mul_nonneg (hr.trans h2) (sq_nonneg g)
  linarith only [h3,h4,h5]

/-- A polynomial form of the arithmetic-geometric mean inequality, including
cases in which the phase has zero variance. -/
theorem quadratic_amgm {x b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (h : x^2 ≤ b*w) :
    2*x ≤ b+w := by
  by_contra! bad
  have hh := mul_pos (sub_pos.mpr bad) (by linarith : 0 < 2*x+(b+w))
  linarith only [hh,h,sq_nonneg (b-w)]

/-- Squared orbit covariance inequality at a given exit subset.
`c = n/(d-1)`. This is an input about the averaged Fourier phases. -/
def Phase (n c g μ t X H : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ n-1 ∧ 0 ≤ X ∧ g*X ≤ 2 ∧
    (H+t*(1-g-μ)*X)^2 ≤ 2*c*min t (n-t)*X*(2-g*X)

theorem even_exit {n c g μ t X H D : ℝ} (ph : Phase n c g μ t X H)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hd : 0 < D) (hd' : D ≤ 1-g-μ) : H ≤ c/D := by
  obtain ⟨ht,_,hx,hw,hs⟩ := ph
  have he := mul_le_mul_of_nonneg_left (min_le_left t (n-t)) (mul_nonneg
    (mul_nonneg (by positivity : 0 ≤ 2*c) hx) (sub_nonneg.mpr hw))
  have hsq : (H+t*(1-g-μ)*X)^2 ≤ 4*c*t*X := by
    linarith only [hs,he,mul_nonneg (by positivity : 0 ≤ 2*c*t*X) (mul_nonneg hg hx)]
  have hb := mul_le_mul_of_nonneg_left hd' (mul_nonneg ht hx)
  have hprod := mul_le_mul_of_nonneg_left hsq (sq_nonneg D)
  apply (le_div_iff₀ hd).mpr
  by_contra! bad
  have hpos : 0 < D*(H+t*(1-g-μ)*X) - (c+D^2*t*X) := by
    linarith only [bad,mul_le_mul_of_nonneg_left hb hd.le]
  have hpos' := mul_pos hpos (show 0 < D*(H+t*(1-g-μ)*X) + (c+D^2*t*X) by
    linarith only [hpos,hc,show 0 ≤ D^2*t*X by positivity])
  linarith only [hpos',hprod,sq_nonneg (c-D^2*t*X)]

/-- The odd cost is maximal at `(t,g) = (n-1,0)` under the displayed
slope conditions. This covers non-integral `t` and does not enumerate exits. -/
theorem odd_exit {n c g μ m t X H a A : ℝ} (ph : Phase n c g μ t X H)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hm : m ≤ μ) (ha : 0 ≤ a) (ha' : a ≤ A)
    (hslope : A*c ≤ 1-g-μ) (hslope' : 1/2 ≤ A*(n-1)) :
    -1+g*X-a*H ≤ (A*(n-1)*(1-m)+A^2*c)*X := by
  obtain ⟨ht,ht',hx,hw,hs⟩ := ph
  have hnt : 0 ≤ n-t := by linarith only [ht']
  have hA := ha.trans ha'
  have hW := sub_nonneg.mpr hw
  have he := mul_le_mul_of_nonneg_left (min_le_right t (n-t))
    (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*c) hx) hW)
  have hsq : (-a*(H+t*(1-g-μ)*X))^2 ≤ (A^2*2*c*(n-t)*X)*(2-g*X) := by
    have h1 : (H+t*(1-g-μ)*X)^2 ≤ 2*c*(n-t)*X*(2-g*X) := by linarith only [hs,he]
    rw [mul_pow,neg_sq]
    exact (mul_le_mul (pow_le_pow_left₀ ha ha' 2) h1 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hroot := quadratic_amgm (by positivity) hW hsq
  have hcost := mul_le_mul_of_nonneg_right ha' (mul_nonneg
    (mul_nonneg ht ((mul_nonneg hA hc).trans hslope)) hx)
  have htinc := mul_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr ht'))
    (sub_nonneg.mpr hslope)) hx
  have hgdec := mul_nonneg (mul_nonneg (sub_nonneg.mpr hslope') hg) hx
  have hmin := mul_nonneg (mul_nonneg (show 0 ≤ A*(n-1) by linarith only [hslope'])
    (sub_nonneg.mpr hm)) hx
  linarith only [hroot,hcost,htinc,hgdec,hmin]

end PercolationIR
