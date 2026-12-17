import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Critical triangle bounds from uniform bounds on finite sets of pairs. -/
open Filter Topology
noncomputable section
namespace PercolationIR

variable {G : Type*} [AddCommGroup G]

/-- The contribution of the path from `0` through `x, y` back to `0`. -/
def triangleTerm (t : G → ℝ) (xy : G × G) : ℝ :=
  t xy.1 * t (xy.2 - xy.1) * t (-xy.2)

/-- The same path with endpoint `e`. -/
def shiftedTriangleTerm (t : G → ℝ) (e : G) (xy : G × G) : ℝ :=
  t xy.1 * t (xy.2 - xy.1) * t (e - xy.2)

variable {τ : ℝ → G → ℝ} {τc : G → ℝ} {pc C s : ℝ} {e : G}

/-- Pass to the left limit on each finite set before summing over all pairs.
The limiting kernel `τc` may in particular be `τ pc`. -/
theorem critical_triangle
    (hn : ∀ᶠ p in 𝓝[<] pc, ∀ z, 0 ≤ τ p z)
    (hlim : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z)))
    (hbound : ∀ᶠ p in 𝓝[<] pc, ∀ F : Finset (G × G), ∑ xy ∈ F, triangleTerm (τ p) xy ≤ C) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ C := by
  have hnc (z : G) : 0 ≤ τc z := ge_of_tendsto (hlim z) (hn.mono fun _ hp => hp z)
  have hterm (xy : G × G) : Tendsto (fun p => triangleTerm (τ p) xy)
      (𝓝[<] pc) (𝓝 (triangleTerm τc xy)) :=
    ((hlim xy.1).mul (hlim (xy.2 - xy.1))).mul (hlim (-xy.2))
  have hfin (F : Finset (G × G)) : ∑ xy ∈ F, triangleTerm τc xy ≤ C :=
    le_of_tendsto (tendsto_finsetSum F fun xy _ => hterm xy) (hbound.mono fun _ hp => hp F)
  have hpos : 0 ≤ triangleTerm τc := fun xy =>
    mul_nonneg (mul_nonneg (hnc xy.1) (hnc (xy.2 - xy.1))) (hnc (-xy.2))
  have hsum := summable_of_sum_le hpos hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- A lower bound for one step on the last leg transfers the bound on the same finite set. -/
theorem triangle_sum_le_of_shifted {t : G → ℝ} {F : Finset (G × G)}
    (hn : ∀ z, 0 ≤ t z) (hs : 0 < s) (hstep : ∀ z, s * t z ≤ t (z + e))
    (hbound : ∑ xy ∈ F, shiftedTriangleTerm t e xy ≤ C) :
    ∑ xy ∈ F, triangleTerm t xy ≤ C / s := by
  apply (le_div_iff₀' hs).mpr
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun xy _ => ?_) hbound
  unfold triangleTerm shiftedTriangleTerm
  rw [mul_left_comm s, sub_eq_neg_add e]
  exact mul_le_mul_of_nonneg_left (hstep (-xy.2)) (mul_nonneg (hn xy.1) (hn (xy.2 - xy.1)))

/-- A uniform shifted bound near `pc` gives the ordinary critical triangle bound `C / s`. -/
theorem critical_triangle_of_shifted
    (hn : ∀ᶠ p in 𝓝[<] pc, ∀ z, 0 ≤ τ p z)
    (hlim : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z)))
    (hs : 0 < s) (hstep : ∀ᶠ p in 𝓝[<] pc, ∀ z, s * τ p z ≤ τ p (z + e))
    (hbound : ∀ᶠ p in 𝓝[<] pc, ∀ F : Finset (G × G), ∑ xy ∈ F, shiftedTriangleTerm (τ p) e xy ≤ C) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ C / s := by
  apply critical_triangle hn hlim
  filter_upwards [hn, hstep, hbound] with p hp hsp hbp F
  exact triangle_sum_le_of_shifted hp hs hsp (hbp F)

end PercolationIR
