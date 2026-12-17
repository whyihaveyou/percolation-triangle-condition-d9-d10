import PercolationIR.FirstEdge
import PercolationIR.WindowMeanField

/-! A finite-set proof of the first-edge convolution inequalities. The finite
set refers only to the summation indices, not to a restriction of the graph. -/
open Filter Topology MeasureTheory Set
noncomputable section
namespace PercolationIR
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {t : G → ℝ} {D : Finset G} {p v m u : ℝ}

/-- `D` is the set of possible first steps from the origin. `pair` and
`shifted` are the two prefix bounds, stated separately for each direction. -/
structure FirstEdgeKernel (t : G → ℝ) (D : Finset G) (p v m u : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ t x
  root : t 0 = 1
  directions : D.Nonempty
  neighbour : ∀ e ∈ D, e ≠ 0 ∧ t e = v
  first : ∀ x, x ≠ 0 → t (-x) ≤ p * ∑ e ∈ D, t (e - x)
  pair : ∀ e ∈ D, ∀ S : Finset G, 0 ∉ S → e ∉ S → ∑ x ∈ S, t x * t (e-x) ≤ m
  shifted : ∀ e ∈ D, ∀ F : Finset (G × G), ∑ xy ∈ F, shiftedTriangleTerm t e xy ≤ u

theorem first_edge_three (h : FirstEdgeKernel t D p v m u) : 3*v ≤ u := by
  obtain ⟨e, he⟩ := h.directions
  obtain ⟨hne, hv⟩ := h.neighbour e he
  have h3 := h.shifted e he {(0,0), (0,e), (e,e)}
  simp [shiftedTriangleTerm, Ne.symm hne, h.root, hv] at h3
  linarith only [h3]

private theorem weighted_first_edge (h : FirstEdgeKernel t D p v m u) (hp : 0 ≤ p)
    (S : Finset G) (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) {b : ℝ}
    (hb : ∀ e ∈ D, ∑ x ∈ S.erase 0, w x * t (e-x) ≤ b) :
    ∑ x ∈ S.erase 0, w x * t (-x) ≤ (D.card : ℝ) * p * b := by
  calc
    _ ≤ ∑ x ∈ S.erase 0, w x * (p * ∑ e ∈ D, t (e-x)) :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (h.first x (Finset.mem_erase.mp hx).1) (hw x)
    _ = p * ∑ e ∈ D, ∑ x ∈ S.erase 0, w x * t (e-x) := by
      rw [Finset.sum_comm (s := D), Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ p * ((D.card : ℝ) * b) := mul_le_mul_of_nonneg_left
      (by simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul D _ b hb) hp
    _ = _ := by ring

theorem first_edge_bubble_sum (h : FirstEdgeKernel t D p v m u) (hp : 0 ≤ p) (S : Finset G) :
    ∑ x ∈ S.erase 0, t x * t (-x) ≤ (D.card : ℝ) * p * (v + m) := by
  apply weighted_first_edge h hp S t h.nonneg
  intro e he
  have hpair := h.pair e he ((S.erase 0).erase e) (by simp) (by simp)
  have hv := (h.neighbour e he).2
  by_cases hx : e ∈ S.erase 0
  · rw [← Finset.add_sum_erase _ _ hx, sub_self, h.root, mul_one, hv]
    exact add_le_add le_rfl hpair
  · rw [Finset.erase_eq_of_notMem hx] at hpair
    exact hpair.trans (le_add_of_nonneg_left (hv ▸ h.nonneg e))

def edgePrefix (t : G → ℝ) (S : Finset G) (y : G) : ℝ := ∑ x ∈ S, t x * t (y - x)

omit [DecidableEq G] in
private theorem edgePrefix_sum (S : Finset G) (e : G) :
    ∑ xy ∈ S ×ˢ S, shiftedTriangleTerm t e xy = ∑ y ∈ S, edgePrefix t S y * t (e-y) := by
  rw [Finset.sum_product, Finset.sum_comm]
  simp only [edgePrefix, Finset.sum_mul, shiftedTriangleTerm]

theorem first_edge_square (h : FirstEdgeKernel t D p v m u) (hp : 0 ≤ p)
    (S : Finset G) (hs : 0 ∈ S) :
    FirstEdgeData (∑ xy ∈ S ×ˢ S, triangleTerm t xy) ((D.card : ℝ)*p) v
      (∑ x ∈ S.erase 0, t x * t (-x)) m u := by
  obtain ⟨e₀, he₀⟩ := h.directions
  refine ⟨by simpa using h.pair e₀ he₀ ∅ (by simp) (by simp), first_edge_three h,
    first_edge_bubble_sum h hp S, ?_⟩
  have hz : edgePrefix t S 0 = 1 + ∑ x ∈ S.erase 0, t x * t (-x) := by
    unfold edgePrefix
    rw [← Finset.add_sum_erase _ _ hs]
    simp only [zero_sub, neg_zero, h.root, mul_one]
  have hw (y : G) : 0 ≤ edgePrefix t S y :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h.nonneg x) (h.nonneg (y-x))
  have hid : ∑ xy ∈ S ×ˢ S, triangleTerm t xy = ∑ y ∈ S, edgePrefix t S y * t (-y) := by
    simpa only [shiftedTriangleTerm, triangleTerm, zero_sub] using edgePrefix_sum (t := t) S 0
  rw [hid, ← Finset.add_sum_erase _ _ hs, neg_zero, h.root, mul_one, hz]
  refine add_le_add le_rfl (weighted_first_edge h hp S _ hw ?_)
  intro e he
  have hshift := h.shifted e he (S ×ˢ S)
  rw [edgePrefix_sum, ← Finset.add_sum_erase _ _ hs, sub_zero,
    (h.neighbour e he).2, hz, mul_comm _ v] at hshift
  exact le_sub_iff_add_le'.mpr hshift

/-- Every finite subset of pairs fits in one square containing zero. The
auxiliary bubble may depend on that square; it is eliminated before the limit. -/
theorem first_edge_kernel_sum (h : FirstEdgeKernel t D p v m u)
    {s lo hi : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hv : s ≤ v) (hlo : 0 ≤ lo)
    (hql : lo ≤ (D.card : ℝ)*p) (hqh : (D.card : ℝ)*p ≤ hi)
    (hsmall : hi * (u / 3) ≤ 1) (hpos : 0 ≤ u + (1 - lo*s) * m - lo*s^2)
    (F : Finset (G × G)) :
    ∑ xy ∈ F, triangleTerm t xy ≤ 1 + hi * (u + (1 - lo*s) * m - lo*s^2) := by
  let S := insert (0 : G) (F.image Prod.fst ∪ F.image Prod.snd)
  have sub : F ⊆ S ×ˢ S := by
    intro xy hxy
    exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem Prod.fst hxy)), Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem Prod.snd hxy))⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub ?_).trans
    (first_edge_estimate (first_edge_square h hp S (by simp [S])) hs hv hlo hql hqh
      le_rfl le_rfl hsmall hpos)
  exact fun xy _ _ => mul_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _)) (h.nonneg _)

variable {χ E : ℝ → ℝ} {pc s P n u₀ cap bound : ℝ} {τ : ℝ → G → ℝ} {τc : G → ℝ}

/-- A closed bootstrap set and its prefix estimates. The deletion loss uses
the actual shifted sum in a direction from `D`. The same prefix estimate
therefore supplies the Russo rate and the refined critical diagram bound. -/
structure PrefixWindow (χ E : ℝ → ℝ) (τ : ℝ → G → ℝ) (τc : G → ℝ) (D : Finset G)
    (pc s P n m u : ℝ) : Prop where
  degree : (D.card : ℝ) = n
  subcritical : s < pc
  diverges : Tendsto χ (𝓝[<] pc) atTop
  start : E s ≤ 0
  continuous : ∀ q ∈ Icc s P, q < pc → ContinuousOn E (Icc s q)
  improve : ∀ p ∈ Icc s P, p < pc → E p ≤ 0 → E p < 0
  leftLimit : ∀ z, Tendsto (fun p => τ p z) (𝓝[<] pc) (𝓝 (τc z))
  kernel : ∀ p ∈ Icc s P, p < pc → E p ≤ 0 → ∃ v, p ≤ v ∧ FirstEdgeKernel (τ p) D p v m u
  deletion : ∀ p ∈ Icc s P, p < pc → 0 < χ p ∧ ∃ d loss : ℝ, ∃ e ∈ D,
    HasDerivAt χ d p ∧ 0 ≤ loss ∧ loss ≤ n * χ p ^ 2 * (∑' xy, shiftedTriangleTerm (τ p) e xy) ∧
    (1-p) * d = n * χ p ^ 2 - loss

omit [DecidableEq G] in
theorem window_input_of_prefix (w : PrefixWindow χ E τ τc D pc s P n m u) (hu : u ≤ u₀) :
    WindowInput χ E pc s P n u₀ := by
  refine ⟨w.subcritical, w.diverges, w.start, w.continuous, w.improve, ?_⟩
  intro p hp hc hg
  obtain ⟨v, _, h⟩ := w.kernel p hp hc hg
  obtain ⟨hχ, d, loss, e, he, hd, hl⟩ := w.deletion p hp hc
  have pos : 0 ≤ shiftedTriangleTerm (τ p) e :=
    fun xy => mul_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _)) (h.nonneg _)
  have hs := summable_of_sum_le pos (h.shifted e he)
  exact ⟨hχ, d, _, loss, hd, (hs.tsum_le_of_sum_le (h.shifted e he)).trans hu, hl⟩

theorem critical_triangle_of_prefix (w : PrefixWindow χ E τ τc D pc s P n m u)
    (r : Result χ pc s P n u₀ cap) (hs : 0 ≤ s) (hn : 0 ≤ n)
    (ht : n*cap * (u / 3) ≤ 1) (hb : 0 ≤ u + (1 - n*s*s) * m - n*s*s^2)
    (hr : 1 + n*cap * (u + (1 - n*s*s) * m - n*s*s^2) ≤ bound) :
    Summable (triangleTerm τc) ∧ ∑' xy, triangleTerm τc xy ≤ bound := by
  have near : ∀ᶠ p in 𝓝[<] pc, s ≤ p ∧ p ≤ cap ∧ ∃ v, p ≤ v ∧ FirstEdgeKernel (τ p) D p v m u := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds w.subcritical).filter_mono nhdsWithin_le_nhds] with p hpc hsp
    have hc : p < pc := hpc
    have hp : p ∈ Icc s P := ⟨hsp.le, (hc.trans r.2.1).le⟩
    have good := propagate hsp.le (w.continuous p hp hc) w.start
      (fun q hq => w.improve q ⟨hq.1, hq.2.trans hp.2⟩ (hq.2.trans_lt hc))
    exact ⟨hp.1, (hc.trans r.1).le, w.kernel p hp hc good.le⟩
  refine critical_triangle ?_ w.leftLimit ?_
  · filter_upwards [near] with p hp
    obtain ⟨_, _, _, _, h⟩ := hp
    exact h.nonneg
  · filter_upwards [near] with p hp F
    obtain ⟨hl, hh, v, hv, h⟩ := hp
    have lr : n*s ≤ (D.card : ℝ)*p := by rw [w.degree]; exact mul_le_mul_of_nonneg_left hl hn
    have ur : (D.card : ℝ)*p ≤ n*cap := by rw [w.degree]; exact mul_le_mul_of_nonneg_left hh hn
    exact (first_edge_kernel_sum h (hs.trans hl) hs (hl.trans hv) (mul_nonneg hn hs) lr ur ht hb F).trans hr

variable {Ω : Type*} [MeasurableSpace Ω] [Countable G] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → G → Set G} {θ : ℝ → ℝ} {F : ℕ → ℝ}

theorem nine_mean_field_from_prefix
    (w : PrefixWindow χ E τ τc D pc (1/17) (3/50) 18 0.02838761 0.365189)
    (cav : CavityInput (χ (1/17)) 18 (1/17) 1.067746086381 1.067746086382 1.239873031021)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    ApplicationResult χ θ F μ K τc pc (1/17) (3/50) 18 0.36520 0.0599852 1.4191 := by
  have r := nine (window_input_of_prefix w (by norm_num)) cav
  have tri := critical_triangle_of_prefix (bound := 1.4191) w r (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r, tri, triangle_to_magnetic_mean_field tri.1 pub law hmeas⟩

theorem ten_mean_field_from_prefix
    (w : PrefixWindow χ E τ τc D pc (1/19) 0.053978375397 20 0.02092135 0.283037)
    (cav : CavityInput (χ (1/19)) 20 (1/19) 1.05954374 1.05954375 1.20560749)
    (pub : TriangleEstimates τc χ θ F pc) (law : CriticalClusterLaw μ K (θ pc) F)
    (hmeas : ∀ k : ℕ, MeasurableSet {ω | ↑k ≤ (K ω 0).encard}) :
    ApplicationResult χ θ F μ K τc pc (1/19) 0.053978375397 20 0.285 0.053325 1.31983 := by
  have r := ten (window_input_of_prefix w (by norm_num)) cav
  have tri := critical_triangle_of_prefix (bound := 1.31983) w r (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨r, tri, triangle_to_magnetic_mean_field tri.1 pub law hmeas⟩

end PercolationIR
