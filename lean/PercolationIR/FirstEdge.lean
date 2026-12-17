import PercolationIR.Triangle
import PercolationIR.Certificates

/-! # First-edge refinement of the triangle constant
The two convolution estimates are model inputs. All elimination, rounding
and passage from subcritical finite sums to the critical sum are proved here.
-/
open Filter Topology
noncomputable section
namespace PercolationIR

/-- `q = 2*d*p`, `v` is the nearest-neighbour probability, `A = a*a(0)`,
`B = D*a*a(0)` and `U` is the shifted triangle. `T` can be a finite subsum. -/
structure FirstEdgeData (T q v A B U : ℝ) : Prop where
  nonneg : 0 ≤ B
  neighbour : 3 * v ≤ U
  bubble : A ≤ q * (v + B)
  triangle : T ≤ 1 + A + q * (U - v * (1 + A))

/-- Remove the zero displacement of the first-edge majorant before convolution. -/
theorem first_edge_estimate {T q v A B U s lo hi u m : ℝ}
    (h : FirstEdgeData T q v A B U) (hs : 0 ≤ s) (hv : s ≤ v)
    (hlo : 0 ≤ lo) (hql : lo ≤ q) (hqh : q ≤ hi) (hu : U ≤ u) (hb : B ≤ m)
    (hsmall : hi * (u / 3) ≤ 1) (hpos : 0 ≤ u + (1 - lo*s) * m - lo*s^2) :
    T ≤ 1 + hi * (u + (1 - lo*s) * m - lo*s^2) := by
  have hq := hlo.trans hql
  have hv0 := hs.trans hv
  have hqv : q*v ≤ 1 :=
    (mul_le_mul hqh (show v ≤ u/3 by linarith only [h.neighbour, hu]) hv0
      (hq.trans hqh)).trans hsmall
  have hlow := mul_le_mul hql hv hs hq
  have hquad := mul_le_mul hql (pow_le_pow_left₀ hs hv 2) (sq_nonneg s) hq
  calc
    T ≤ 1 + A + q * (U - v * (1 + A)) := h.triangle
    _ = 1 + q*(U-v) + (1-q*v)*A := by ring
    _ ≤ 1 + q*(U-v) + (1-q*v)*(q*(v+B)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.bubble (sub_nonneg.mpr hqv))
    _ = 1 + q*(U + (1-q*v)*B - q*v^2) := by ring
    _ ≤ 1 + q*(u + (1-lo*s)*m - lo*s^2) := by
      have hprod := mul_le_mul (sub_le_sub_left hlow 1) hb h.nonneg (sub_nonneg.mpr (hlow.trans hqv))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add hu hprod) hquad) hq)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hqh hpos)

variable {G : Type*} [AddCommGroup G] {τ : ℝ → G → ℝ} {τc : G → ℝ} {pc : ℝ}

/-- Use the first-edge inequalities at each finite set. The inputs refer to
subcritical quantities, without requiring a critical Fourier transform. -/
structure FirstEdgeWindow (τ : ℝ → G → ℝ) (τc : G → ℝ) (pc s n cap u m : ℝ) : Prop where
  positive : ∀ᶠ p in 𝓝[<] pc, ∀ z, 0 ≤ τ p z
  limit : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z))
  data : ∀ᶠ p in 𝓝[<] pc, s ≤ p ∧ p ≤ cap ∧ ∃ v A B U : ℝ, s ≤ v ∧ U ≤ u ∧ B ≤ m ∧
    ∀ S : Finset (G × G), FirstEdgeData (∑ xy ∈ S, triangleTerm (τ p) xy) (n*p) v A B U

theorem first_edge_critical {s n cap u m bound : ℝ}
    (w : FirstEdgeWindow τ τc pc s n cap u m) (hs : 0 ≤ s) (hn : 0 ≤ n)
    (hsmall : (n*cap)*(u/3) ≤ 1) (hpos : 0 ≤ u+(1-(n*s)*s)*m-(n*s)*s^2)
    (hr : 1+(n*cap)*(u+(1-(n*s)*s)*m-(n*s)*s^2) ≤ bound) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ bound := by
  apply critical_triangle w.positive w.limit
  filter_upwards [w.data] with p hp S
  obtain ⟨hp0, hp1, v, A, B, U, hv, hu, hb, hd⟩ := hp
  exact (first_edge_estimate (hd S) hs hv (mul_nonneg hn hs) (mul_le_mul_of_nonneg_left hp0 hn)
    (mul_le_mul_of_nonneg_left hp1 hn) hu hb hsmall hpos).trans hr

theorem first_edge_nine (w : FirstEdgeWindow τ τc pc (1/17) 18 0.0599852 0.365189 0.02838761) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ 1.4191 := by
  exact first_edge_critical w (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem first_edge_ten (w : FirstEdgeWindow τ τc pc (1/19) 20 0.053325 0.283037 0.02092135) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ 1.31983 := by
  exact first_edge_critical w (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end PercolationIR
